/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.EllipticBoundarySystems.StokesPatch
public import PaperLib.Analysis.EllipticPDE.C11Sobolev

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Arbitrary-Dimension Helmholtz–Leray Projection and `C^{k,γ} → C^{1,1}` Domain Bridge

This module develops (under standard Lean axioms) higher-dimensional (`2 ≤ d` / `0 < d`)
Helmholtz–Leray decompositions,
the `W^{2,2}` Stokes pressure gradient operator, and the `C^{k,γ} → C^{1,1}` domain regularity
bridge:

1. **`C^{k,γ} → C^{1,1}` domain bridge**: proves `IsBoundedCkHolderDomain.isC11Domain` for
   `2 ≤ k`, unlocking (under standard Lean axioms) Calderón–Zygmund `W^{2,2}` a priori regularity
   `exists_w22_norm_le_vecRealLaplacianL_of_hasZeroDirichletTrace` for `H^2 ∩ H^1_0` vector fields
   on bounded `C^k` domains.
2. **Arbitrary-dimension Helmholtz–Leray projection and `W^{2,2}` Stokes pressure**:
   proves `isClosed_range_w1p_gradientL_dim` and `exists_poincare_wirtinger_connected_w1p` on
   bounded Lipschitz domains (`0 < d`), constructs `lerayProjectionL`, `gradProjectionL`,
   `vecRealLaplacianL`, `divGradSubLaplacianL`, and `stokesPressureGradL`, together with
   `helmholtz_decomp`, `exists_stokesPressure_zeroMean`, and the weak commutator identity
   `inner_divGradSubLaplacianL_gradient_eq_inner_leray_commutator`.

## Main declarations

* `TauCeti.PDE.IsBoundedCkHolderDomain.isC11Domain`
* `TauCeti.PDE.isClosed_range_w1p_gradientL_dim`
* `TauCeti.PDE.exists_poincare_wirtinger_connected_w1p`
* `TauCeti.PDE.gradProjectionL`, `TauCeti.PDE.lerayProjectionL`, `TauCeti.PDE.helmholtz_decomp`
* `TauCeti.PDE.vecRealLaplacianL`, `TauCeti.PDE.divGradSubLaplacianL`
* `TauCeti.PDE.stokesPressureGradL`, `TauCeti.PDE.exists_stokesPressure_zeroMean`
* `TauCeti.PDE.inner_divGradSubLaplacianL_gradient_eq_inner_leray_commutator`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

/-! ### Section 1: Bridge `IsBoundedCkHolderDomain → IsC11Domain` -/

section CkHolderToC11

private def splitFirstSucc (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin m ↦ x i.succ)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
    { toFun := fun z ↦ WithLp.toLp 2 (Fin.cons z.fst fun i ↦ z.snd i)
      map_add' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
      map_smul' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    (by ext z; rfl) (by ext x j; refine Fin.cases ?_ ?_ j <;> simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs]

private def splitFirstEquiv {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  match d, hd with
  | m + 1, _ => splitFirstSucc m

private lemma splitFirstEquiv_symm_apply_zero {d : ℕ} (hd : 0 < d)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    (splitFirstEquiv hd).symm z ⟨0, hd⟩ = z.fst := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ m => rfl

private lemma exists_lipschitzOnWith_ball_of_contDiff_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ (2 : ℕ) g) (x : E) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ g) (ball x r) := by
  have hfd : ContDiff ℝ (1 : ℕ) (fderiv ℝ g) := hg.fderiv_right (m := (1 : ℕ)) (by norm_cast)
  have hcont : ContinuousOn (fun y ↦ ‖fderiv ℝ (fderiv ℝ g) y‖) (closedBall x r) :=
    (hfd.continuous_fderiv (by norm_cast)).norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y _ ↦ (hfd.differentiable (by norm_cast)).differentiableAt)
    (fun y hy ↦ ?_) (convex_ball x r)⟩
  have hle : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hM y (ball_subset_closedBall hy))
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact hle.trans (Real.le_coe_toNNReal M)

private def chartG {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)

private def chartFwdMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcont : Continuous C.profile) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (splitFirstEquiv hd).symm (graphFlattening C.profile hcont (chartG hd C x))

private def chartInvMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcont : Continuous C.profile) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (chartG hd C).symm ((graphFlattening C.profile hcont).symm (splitFirstEquiv hd y))

private lemma chartInvMap_chartFwdMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcont : Continuous C.profile) (x : EuclideanSpace ℝ (Fin d)) :
    chartInvMap hd C hcont (chartFwdMap hd C hcont x) = x := by
  dsimp only [chartInvMap, chartFwdMap]
  rw [(splitFirstEquiv hd).apply_symm_apply, (graphFlattening C.profile hcont).symm_apply_apply,
    (chartG hd C).symm_apply_apply]

private lemma chartFwdMap_chartInvMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcont : Continuous C.profile) (y : EuclideanSpace ℝ (Fin d)) :
    chartFwdMap hd C hcont (chartInvMap hd C hcont y) = y := by
  dsimp only [chartInvMap, chartFwdMap]
  rw [(chartG hd C).apply_symm_apply, (graphFlattening C.profile hcont).apply_symm_apply,
    (splitFirstEquiv hd).symm_apply_apply]

private lemma contDiff_two_chartFwdMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcd2 : ContDiff ℝ (2 : ℕ) C.profile) :
    ContDiff ℝ (2 : ℕ) (chartFwdMap hd C hcd2.continuous) := by
  have hg_cd2 : ContDiff ℝ (2 : ℕ) (⇑(chartG hd C)) :=
    (contDiff_affineIsometryEquiv (chartG hd C)).of_le (by simp)
  exact (splitFirstEquiv hd).symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_graphFlattening hcd2).comp hg_cd2)

private lemma contDiff_two_chartInvMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcd2 : ContDiff ℝ (2 : ℕ) C.profile) :
    ContDiff ℝ (2 : ℕ) (chartInvMap hd C hcd2.continuous) := by
  have hgs_cd2 : ContDiff ℝ (2 : ℕ) (⇑(chartG hd C).symm) :=
    (contDiff_affineIsometryEquiv (chartG hd C).symm).of_le (by simp)
  have hcd2_neg : ContDiff ℝ (2 : ℕ) (-C.profile) := hcd2.neg
  have hsymm : ⇑(graphFlattening C.profile hcd2.continuous).symm =
      ⇑(graphFlattening (-C.profile) hcd2_neg.continuous) := by
    funext z; simp [graphFlattening_symm]
  have hfl_symm_cd : ContDiff ℝ (2 : ℕ) (⇑(graphFlattening C.profile hcd2.continuous).symm) := by
    rw [hsymm]
    exact contDiff_graphFlattening hcd2_neg
  exact hgs_cd2.comp (hfl_symm_cd.comp (splitFirstEquiv hd).toContinuousLinearMap.contDiff)

private lemma chartG_apply_center {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hcent : C.center = x₀) :
    chartG hd C x₀ = 0 := by
  change euclideanSplitEquiv hd (C.rotation ((-C.center) +ᵥ x₀)) = 0
  rw [hcent, vadd_eq_add, neg_add_cancel, map_zero, map_zero]

private lemma splitEquiv_symm_chartG_eq_toCoord {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanSplitEquiv hd).symm (chartG hd C x) = C.toCoord x := by
  change (euclideanSplitEquiv hd).symm
    (euclideanSplitEquiv hd (C.rotation ((-C.center) +ᵥ x))) = C.toCoord x
  rw [(euclideanSplitEquiv hd).symm_apply_apply, BoundaryGraphChart.toCoord_apply, vadd_eq_add]
  congr 1
  ext j; simp [sub_eq_add_neg, add_comm]

private lemma chartFwdMap_apply_zero {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcont : Continuous C.profile) (x : EuclideanSpace ℝ (Fin d)) :
    chartFwdMap hd C hcont x ⟨0, hd⟩ = (chartG hd C x).fst - C.profile (chartG hd C x).snd := by
  dsimp only [chartFwdMap]
  rw [splitFirstEquiv_symm_apply_zero hd, graphFlattening_apply]
  rfl

private lemma chartFwd_mem_omega_iff {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (C : BoundaryGraphChart d)
    (hcont : Continuous C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {x : EuclideanSpace ℝ (Fin d)}
    (hcyl_mem : chartG hd C x ∈ normalCylinder ((2 * M + 2) * r₀) r₀) :
    x ∈ Ω ↔ 0 < chartFwdMap hd C hcont x ⟨0, hd⟩ := by
  have hsplit_eq := splitEquiv_symm_chartG_eq_toCoord hd C x
  have hy_cyl : C.toCoord x ∈ boundaryCylinder d r₀ M := by
    rw [← hsplit_eq, mem_boundaryCylinder]
    rw [mem_normalCylinder] at hcyl_mem
    simp only [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd, abs_lt]
    exact ⟨hcyl_mem.2.2, hcyl_mem.1, hcyl_mem.2.1⟩
  have hmem : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M ↔
      C.toCoord x ∈ {v | v ∈ boundaryCylinder d r₀ M ∧
        C.profile (tangentialCoord v) < verticalCoord v} := by
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
  have htc_inj : Function.Injective C.toCoord := fun a b hab ↦ by
    rw [← C.fromCoord_toCoord a, ← C.fromCoord_toCoord b, hab]
  have hΩ_iff : x ∈ Ω ↔ C.profile (chartG hd C x).snd < (chartG hd C x).fst := by
    rw [← htc_inj.mem_set_image]
    have h2 : C.toCoord x ∈ C.toCoord '' Ω ↔
        C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) :=
      ⟨fun hyΩ ↦ (hmem.mp ⟨hyΩ, hy_cyl⟩).2, fun hlt ↦ (hmem.mpr ⟨hy_cyl, hlt⟩).1⟩
    rw [h2, ← hsplit_eq]
    simp only [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd]
  rw [hΩ_iff, chartFwdMap_apply_zero, sub_pos]

private lemma contDiff_one_chartFwdMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcd1 : ContDiff ℝ 1 C.profile) (hcont : Continuous C.profile) :
    ContDiff ℝ 1 (chartFwdMap hd C hcont) := by
  have hg_cd1 : ContDiff ℝ 1 (⇑(chartG hd C)) :=
    (contDiff_affineIsometryEquiv (chartG hd C)).of_le (by simp)
  have hfl : ContDiff ℝ 1 (⇑(graphFlattening C.profile hcont)) :=
    contDiff_graphFlattening hcd1
  exact (splitFirstEquiv hd).symm.toContinuousLinearMap.contDiff.comp (hfl.comp hg_cd1)

private lemma contDiff_one_chartInvMap {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (hcd1 : ContDiff ℝ 1 C.profile) (hcont : Continuous C.profile) :
    ContDiff ℝ 1 (chartInvMap hd C hcont) := by
  have hgs_cd1 : ContDiff ℝ 1 (⇑(chartG hd C).symm) :=
    (contDiff_affineIsometryEquiv (chartG hd C).symm).of_le (by simp)
  have hcd1_neg : ContDiff ℝ 1 (-C.profile) := hcd1.neg
  have hsymm : ⇑(graphFlattening C.profile hcont).symm =
      ⇑(graphFlattening (-C.profile) hcont.neg) := by
    funext z; simp [graphFlattening_symm]
  have hfl_symm : ContDiff ℝ 1 (⇑(graphFlattening C.profile hcont).symm) := by
    rw [hsymm]
    exact contDiff_graphFlattening hcd1_neg
  exact hgs_cd1.comp (hfl_symm.comp (splitFirstEquiv hd).toContinuousLinearMap.contDiff)

private lemma shrink_c11_diffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {U₀ : Set E} {x₀ : E} {Φ Ψ : E → E}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀)
    (hΦ_cd1 : ContDiff ℝ 1 Φ) (hΨ_cd1 : ContDiff ℝ 1 Ψ)
    (hΦ_cd2n : ContDiff ℝ (2 : ℕ) Φ) (hΨ_cd2n : ContDiff ℝ (2 : ℕ) Ψ)
    (hL : ∀ x, Ψ (Φ x) = x) (hR : ∀ y, Φ (Ψ y) = y) :
    ∃ (U V : Set E) (K : ℝ≥0),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
      ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
      LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_ball_of_contDiff_two hΦ_cd2n x₀ 1
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzOnWith_ball_of_contDiff_two hΨ_cd2n (Φ x₀) 1
  let U : Set E := (U₀ ∩ ball x₀ 1) ∩ Φ ⁻¹' ball (Φ x₀) 1
  let V : Set E := ball (Φ x₀) 1 ∩ Ψ ⁻¹' (U₀ ∩ ball x₀ 1)
  exact ⟨U, V, max K₁ K₂,
    (hU₀.inter isOpen_ball).inter (isOpen_ball.preimage hΦ_cd1.continuous),
    isOpen_ball.inter ((hU₀.inter isOpen_ball).preimage hΨ_cd1.continuous),
    ⟨⟨hx₀, mem_ball_self one_pos⟩, mem_ball_self one_pos⟩,
    inter_subset_left.trans inter_subset_left,
    fun x hx ↦ ⟨hx.2, by rw [mem_preimage, hL]; exact hx.1⟩,
    fun y hy ↦ ⟨hy.2, by rw [mem_preimage, hR]; exact hy.1⟩,
    fun x _ ↦ hL x, fun y _ ↦ hR y,
    hΦ_cd1.contDiffOn, hΨ_cd1.contDiffOn,
    (hK₁.mono (inter_subset_left.trans inter_subset_right)).weaken (le_max_left K₁ K₂),
    (hK₂.mono inter_subset_left).weaken (le_max_right K₁ K₂)⟩

private lemma exists_c11_chart_of_boundaryGraphChart {d : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (C : BoundaryGraphChart d) (hcent : C.center = x₀)
    (hcd1 : ContDiff ℝ 1 C.profile) (hcd2 : ContDiff ℝ (2 : ℕ) C.profile)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    ∃ (U V : Set (EuclideanSpace ℝ (Fin d)))
      (Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
      ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
      LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
      ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hd⟩ := by
  have ha_c : 0 < (2 * M + 2) * r₀ := by positivity
  have hx₀_U₀ : x₀ ∈ chartG hd C ⁻¹' normalCylinder ((2 * M + 2) * r₀) r₀ := by
    rw [mem_preimage, mem_normalCylinder, chartG_apply_center hd C hcent, WithLp.zero_fst,
      WithLp.zero_snd, norm_zero]
    exact ⟨neg_lt_zero.mpr ha_c, ha_c, hr₀⟩
  obtain ⟨U, V, K, hU, hV, hxU, hsub, hmΦ, hmΨ, hL, hR, hcdΦ, hcdΨ, hlipΦ, hlipΨ⟩ :=
    shrink_c11_diffeo ((isOpen_normalCylinder _ r₀).preimage (chartG hd C).continuous) hx₀_U₀
      (contDiff_one_chartFwdMap hd C hcd1 hcd2.continuous)
      (contDiff_one_chartInvMap hd C hcd1 hcd2.continuous)
      (contDiff_two_chartFwdMap hd C hcd2) (contDiff_two_chartInvMap hd C hcd2)
      (chartInvMap_chartFwdMap hd C hcd2.continuous) (chartFwdMap_chartInvMap hd C hcd2.continuous)
  exact ⟨U, V, chartFwdMap hd C hcd2.continuous, chartInvMap hd C hcd2.continuous, K,
    hU, hV, hxU, hmΦ, hmΨ, hL, hR, hcdΦ, hcdΨ, hlipΦ, hlipΨ,
    fun x hx ↦ chartFwd_mem_omega_iff hd C hcd2.continuous hmatch (hsub hx)⟩

/-- Every bounded $C^{k,\gamma}$ domain ($k \ge 2$) is a `C^{1,1}` domain. -/
theorem IsBoundedCkHolderDomain.isC11Domain {d k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hk : 2 ≤ k)
    (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    IsC11Domain (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, hbdd, hne, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
  rw [isC11Domain_iff]
  refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨C, hcent, _, hcd, _, _, hmatch⟩ := hcharts x₀ hx₀
  exact exists_c11_chart_of_boundaryGraphChart hd hr₀ hM C hcent
    (hcd.of_le (by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hk)))
    (hcd.of_le (by exact_mod_cast hk)) hmatch

end CkHolderToC11

/-! ### Section 2: Arbitrary-Dimension Helmholtz–Leray Projection and `W^{2,2}` Stokes Pressure -/

section HelmholtzLerayAndStokesPressure

section LpEquiv

variable {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}

private def toLpEuclidFun (μ : Measure α) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ where
  toFun u := ∑ i : Fin d,
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ (u i)
  map_add' u v := by
    simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

private def ofLpEuclidFun (μ : Measure α) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 μ →ₗ[ℝ] PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) where
  toFun f := WithLp.toLp 2 fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ f
  map_add' f g := PiLp.ext fun i ↦
    map_add ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ) f g
  map_smul' c f := PiLp.ext fun i ↦
    map_smul ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ) c f

private lemma toLpEuclidFun_apply_ae (u : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
    (toLpEuclidFun μ u : α → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 fun i ↦ u i x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ fun i : Fin d ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ (u i)
  have hcomp := ae_all_iff.2 fun i : Fin d ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL
      (μ := μ) (u i)
  filter_upwards [hsum, hcomp] with x hx1 hx2
  have hx1' : (toLpEuclidFun μ u : α → EuclideanSpace ℝ (Fin d)) x =
      (∑ i : Fin d,
        ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL
          2 μ (u i) : α → EuclideanSpace ℝ (Fin d))) x := hx1
  rw [hx1', Finset.sum_apply]
  ext j
  simp only [hx2, ContinuousLinearMap.toSpanSingleton_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [EuclideanSpace.single]

private lemma ofLpEuclidFun_apply_ae (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    (ofLpEuclidFun μ f i : α → ℝ) =ᵐ[μ] fun x ↦ f x i := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL (μ := μ) f] with x hx
  simpa [ofLpEuclidFun] using hx

/-- Canonical linear isometry equivalence identifying `PiLp 2 (Fin d → L²(μ))` with
`L²(μ; ℝ^d)`. -/
def piLpLpEquiv (μ : Measure α) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ where
  toLinearEquiv := LinearEquiv.ofLinearMap (toLpEuclidFun μ) (ofLpEuclidFun μ)
    (by
      ext1 f
      refine Lp.ext ?_
      have hof : ∀ᵐ x ∂μ, ∀ i : Fin d,
          (ofLpEuclidFun μ f i : α → ℝ) x = (f : α → EuclideanSpace ℝ (Fin d)) x i :=
        ae_all_iff.2 fun i ↦ (ofLpEuclidFun_apply_ae f i).eventually
      filter_upwards [toLpEuclidFun_apply_ae (ofLpEuclidFun μ f), hof] with x hx1 hx2
      change (toLpEuclidFun μ (ofLpEuclidFun μ f) : α → EuclideanSpace ℝ (Fin d)) x = f x
      rw [hx1]
      ext i
      exact hx2 i)
    (by
      ext1 u
      refine PiLp.ext fun i ↦ Lp.ext ?_
      filter_upwards [ofLpEuclidFun_apply_ae (toLpEuclidFun μ u) i,
        toLpEuclidFun_apply_ae u] with x hx1 hx2
      change (ofLpEuclidFun μ (toLpEuclidFun μ u) i : α → ℝ) x = u i x
      rw [hx1, hx2])
  norm_map' u := by
    change ‖toLpEuclidFun μ u‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Lp.integral_norm_sq_eq_norm_sq (toLpEuclidFun μ u), PiLp.norm_sq_eq_of_L2]
    have hint : ∀ i : Fin d, Integrable (fun x ↦ (u i x) ^ 2) μ := fun i ↦
      ((Lp.memLp (u i)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hcongr : ∫ x, ‖toLpEuclidFun μ u x‖ ^ 2 ∂μ =
        ∫ x, ∑ i : Fin d, (u i x) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [toLpEuclidFun_apply_ae u] with x hx
      rw [hx, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (u i)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

@[simp]
theorem piLpLpEquiv_symm_apply_ae (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    ((piLpLpEquiv μ).symm f i : α → ℝ) =ᵐ[μ] fun x ↦ f x i :=
  ofLpEuclidFun_apply_ae f i

@[simp]
theorem piLpLpEquiv_apply_ae (u : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
    (piLpLpEquiv μ u : α → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 fun i ↦ u i x :=
  toLpEuclidFun_apply_ae u

/-- Inner product compatibility for `piLpLpEquiv μ` as a sum over coordinates. -/
theorem inner_piLpLpEquiv_eq (u : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ))
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
    ⟪piLpLpEquiv μ u, f⟫_ℝ = ∑ i : Fin d, ⟪u i, (piLpLpEquiv μ).symm f i⟫_ℝ := by
  rw [← (piLpLpEquiv μ).symm.inner_map_map (piLpLpEquiv μ u) f,
    (piLpLpEquiv μ).symm_apply_apply, PiLp.inner_apply]

end LpEquiv

variable {d : ℕ}

/-- **Closed range of `W1p.gradientL` in arbitrary dimension `0 < d`**: on any bounded Lipschitz
domain `Ω ⊆ ℝ^d`, the gradient subspace `range W1p.gradientL` is norm-closed in `L²(Ω; ℝ^d)`. -/
theorem isClosed_range_w1p_gradientL_dim (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsClosed (((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
      Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
      Set (Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by
  let T := W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)
  let K : Submodule ℝ (W1p volume Ω 2) := T.ker
  have hK_closed : IsClosed (K : Set (W1p volume Ω 2)) := T.isClosed_ker
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hKperp_closed : IsClosed (Kᗮ : Set (W1p volume Ω 2)) := K.isClosed_orthogonal
  have : CompleteSpace Kᗮ := hKperp_closed.completeSpace_coe
  have hcomp : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ 1 * ‖T u‖ + ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
    rw [one_mul, add_comm, W1p.valueL_apply, W1p.gradientL_apply]
    exact W1p.norm_le_norm_value_add_norm_gradient u
  have hdisj : Disjoint T.ker Kᗮ := by
    rw [Submodule.disjoint_def]
    intro u hu hu_orth
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal K u).mp hu_orth u hu)
  obtain ⟨c, hc, hcoerc⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate hcomp hbound hKperp_closed hdisj
  refine IsSeqClosed.isClosed fun g y hg_mem hgtend ↦ ?_
  have hseq : ∀ n : ℕ, ∃ v : W1p volume Ω 2, v ∈ Kᗮ ∧ T v = g n := fun n ↦ by
    obtain ⟨u, hu⟩ := hg_mem n
    refine ⟨Kᗮ.starProjection u, Submodule.starProjection_apply_mem Kᗮ u, ?_⟩
    have hsub : u - Kᗮ.starProjection u = K.starProjection u :=
      sub_eq_of_eq_add (K.starProjection_add_starProjection_orthogonal u).symm
    have hmem : u - Kᗮ.starProjection u ∈ K := hsub ▸ Submodule.starProjection_apply_mem K u
    have hker : T (u - Kᗮ.starProjection u) = 0 := hmem
    rw [map_sub, sub_eq_zero] at hker
    exact hker.symm.trans hu
  choose v hv_mem hv using hseq
  have hcauchy_v : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hgtend.cauchySeq (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : c * ‖v m - v n‖ ≤ ‖g m - g n‖ := by
      rw [← hv m, ← hv n, ← map_sub]
      exact hcoerc (v m - v n) (Submodule.sub_mem _ (hv_mem m) (hv_mem n))
    have hlt : c * dist (v m) (v n) < c * ε := by
      rw [dist_eq_norm]
      exact hle.trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)
    exact lt_of_mul_lt_mul_left hlt hc.le
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcauchy_v
  have hT_tend : Tendsto g atTop (𝓝 (T v₀)) :=
    ((T.continuous.tendsto v₀).comp hv₀).congr hv
  exact ⟨v₀, tendsto_nhds_unique hT_tend hgtend⟩

/-- **Poincaré–Wirtinger inequality on connected bounded Lipschitz domains (`0 < d`)**:
there exists `C > 0` such that `‖u - const(⨍_Ω u)‖_{W^{1,2}(Ω)} ≤ C ‖∇ u‖_{L²(Ω)}`
for all `u ∈ W^{1,2}(Ω)` whenever `Ω` is nonempty and connected. -/
theorem exists_poincare_wirtinger_connected_w1p (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u - constW1p (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x)‖ ≤ C * ‖W1p.gradient u‖ := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  have hfin_r : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
    simpa using hfin
  let T : W1p volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × ℝ :=
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).prod
      ((Set.setIntegralLp (𝕜 := ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) hfin_r).comp W1p.valueL)
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ 1 * ‖T u‖ + ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
    have hle : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.norm_def] using
        le_max_left ‖W1p.gradient u‖ _
    rw [one_mul, add_comm, W1p.valueL_apply]
    exact (W1p.norm_le_norm_value_add_norm_gradient u).trans (by gcongr)
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω 2)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    have hu0 : T u = 0 := hu
    have hgrad : W1p.gradient u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.fst_zero] using
        congrArg Prod.fst hu0
    have hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x = 0 := by
      have h2' : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        simpa only [T, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          W1p.valueL_apply, Set.setIntegralLp_apply, Prod.snd_zero] using congrArg Prod.snd hu0
      rwa [Measure.restrict_restrict Ω.isOpen.measurableSet, inter_self] at h2'
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad
    have hvol : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hconn.nonempty).ne' hfin.ne
    have hcu : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x =
        c * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
      rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hc0 : c = 0 :=
      (mul_eq_zero.mp (hcu.symm.trans hint)).resolve_right hvol.ne'
    refine W1p.ext_value ?_
    rw [← W1p.valueL_apply (0 : W1p volume Ω 2), map_zero]
    refine Lp.ext ?_
    filter_upwards [hc,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx h0
    rw [hx, hc0, h0, Pi.zero_apply]
  obtain ⟨c, hc, hcoerc⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
  refine ⟨c⁻¹, inv_pos.mpr hc, fun u ↦ ?_⟩
  let m : ℝ := ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x
  let w : W1p volume Ω 2 := u - constW1p hfin m
  have hw_grad : W1p.gradient w = W1p.gradient u := by
    rw [show w = u - constW1p hfin m from rfl, ← W1p.gradientL_apply, map_sub,
      W1p.gradientL_apply, W1p.gradientL_apply, gradient_constW1p, sub_zero]
  have hw_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value w x = 0 := by
    have hae : (W1p.value w : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ W1p.value u x - m := by
      have hvw : W1p.value w = W1p.value u - W1p.value (constW1p hfin m) := by
        rw [show w = u - constW1p hfin m from rfl, ← W1p.valueL_apply, map_sub,
          W1p.valueL_apply, W1p.valueL_apply]
      rw [hvw]
      filter_upwards [Lp.coeFn_sub (W1p.value u) (W1p.value (constW1p hfin m)),
        value_constW1p_ae hfin m] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [integral_congr_ae hae, integral_sub ((Lp.memLp (W1p.value u)).integrable one_le_two)
      (integrable_const m), setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol_ne : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal ≠ 0 :=
      (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hconn.nonempty).ne' hfin.ne).ne'
    have hm_eq : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * m =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x := by
      dsimp only [m]
      rw [setAverage_eq, smul_eq_mul, Measure.real_def]
      field_simp [hvol_ne]
    linarith
  have hw_int_r : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value w x
      ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rwa [Measure.restrict_restrict Ω.isOpen.measurableSet, inter_self]
  have hTw : ‖T w‖ = ‖W1p.gradient u‖ := by
    rw [Prod.norm_def]
    simp only [T, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      W1p.gradientL_apply, W1p.valueL_apply, Set.setIntegralLp_apply, hw_int_r, hw_grad,
      norm_zero, max_eq_left (norm_nonneg _)]
  have hle := hcoerc w Submodule.mem_top
  rw [hTw] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

/-- **Gradient orthogonal projection `gradProjectionL`**: orthogonal projection of `L²(Ω; ℝ^d)`
onto the closed gradient subspace `(W1p.gradientL).range`. -/
def gradProjectionL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  have : CompleteSpace ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
      Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
    (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
  ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).starProjection

/-- **Helmholtz–Leray projection `lerayProjectionL`**: orthogonal projection of `L²(Ω; ℝ^d)` onto
the divergence-free zero-normal-trace subspace `(W1p.gradientL).rangeᗮ`. -/
def lerayProjectionL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ContinuousLinearMap.id ℝ _ - gradProjectionL hd hΩ

/-- Definitional unfolding of `gradProjectionL`. -/
theorem gradProjectionL_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    gradProjectionL hd hΩ =
      have : CompleteSpace ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
          Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
        (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
        Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).starProjection := by
  rfl

/-- Definitional unfolding of `lerayProjectionL`. -/
theorem lerayProjectionL_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    lerayProjectionL hd hΩ = ContinuousLinearMap.id ℝ _ - gradProjectionL hd hΩ := by
  rfl

/-- `lerayProjectionL` equals the orthogonal projection onto `(range W1p.gradientL)ᗮ`. -/
theorem lerayProjectionL_eq_starProjection_orthogonal (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    have : CompleteSpace (((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
        Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))ᗮ) :=
      (Submodule.isClosed_orthogonal
        ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
          Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))).completeSpace_coe
    lerayProjectionL hd hΩ =
      (((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
        Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))ᗮ).starProjection := by
  intro _
  let S : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range
  have : CompleteSpace S := (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
  ext1 u
  exact sub_eq_of_eq_add' (S.starProjection_add_starProjection_orthogonal u).symm

private abbrev gradRange {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range

private lemma lerayProjectionL_apply_eq (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    have : CompleteSpace (gradRange Ω)ᗮ :=
      (gradRange Ω).isClosed_orthogonal.completeSpace_coe
    lerayProjectionL hd hΩ u = (gradRange Ω)ᗮ.starProjection u := by
  intro _
  exact congrArg (fun T ↦ T u) (lerayProjectionL_eq_starProjection_orthogonal hd hΩ)

@[simp]
theorem lerayProjectionL_idempotent (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lerayProjectionL hd hΩ (lerayProjectionL hd hΩ u) = lerayProjectionL hd hΩ u := by
  have : CompleteSpace (gradRange Ω)ᗮ := (gradRange Ω).isClosed_orthogonal.completeSpace_coe
  rw [lerayProjectionL_apply_eq hd hΩ, lerayProjectionL_apply_eq hd hΩ]
  exact ((gradRange Ω)ᗮ.starProjection_eq_self_iff).mpr
    (Submodule.starProjection_apply_mem (gradRange Ω)ᗮ u)

@[simp]
theorem gradProjectionL_idempotent (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    gradProjectionL hd hΩ (gradProjectionL hd hΩ u) = gradProjectionL hd hΩ u := by
  have : CompleteSpace (gradRange Ω) := (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
  change (gradRange Ω).starProjection ((gradRange Ω).starProjection u) =
    (gradRange Ω).starProjection u
  exact ((gradRange Ω).starProjection_eq_self_iff).mpr
    (Submodule.starProjection_apply_mem (gradRange Ω) u)

/-- `lerayProjectionL u` is orthogonal to `W1p.gradientL q` for all `q ∈ W^{1,2}(Ω)`. -/
theorem inner_lerayProjectionL_gradient_eq_zero (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : W1p volume Ω 2) :
    ⟪lerayProjectionL hd hΩ u, W1p.gradientL q⟫_ℝ = 0 := by
  have : CompleteSpace (gradRange Ω)ᗮ := (gradRange Ω).isClosed_orthogonal.completeSpace_coe
  rw [lerayProjectionL_apply_eq hd hΩ]
  have hmem : (gradRange Ω)ᗮ.starProjection u ∈ (gradRange Ω)ᗮ :=
    Submodule.starProjection_apply_mem (gradRange Ω)ᗮ u
  rw [Submodule.mem_orthogonal] at hmem
  rw [real_inner_comm]
  exact hmem (W1p.gradientL q) ⟨q, rfl⟩

@[simp]
theorem norm_lerayProjectionL_le (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖lerayProjectionL hd hΩ u‖ ≤ ‖u‖ := by
  have : CompleteSpace (gradRange Ω)ᗮ := (gradRange Ω).isClosed_orthogonal.completeSpace_coe
  rw [lerayProjectionL_apply_eq hd hΩ]
  exact Submodule.norm_starProjection_apply_le (gradRange Ω)ᗮ u

@[simp]
theorem norm_gradProjectionL_le (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖gradProjectionL hd hΩ u‖ ≤ ‖u‖ := by
  have : CompleteSpace (gradRange Ω) := (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
  exact Submodule.norm_starProjection_apply_le (gradRange Ω) u

/-- Orthogonal decomposition identity `gradProjectionL u + lerayProjectionL u = u`. -/
theorem gradProjectionL_add_lerayProjectionL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    gradProjectionL hd hΩ u + lerayProjectionL hd hΩ u = u := by
  simp [lerayProjectionL_def]

/-- `gradProjectionL u` lies in the range of `W1p.gradientL`. -/
theorem gradProjectionL_mem_range (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ φ : W1p volume Ω 2, W1p.gradientL φ = gradProjectionL hd hΩ u := by
  have : CompleteSpace (gradRange Ω) := (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
  exact Submodule.starProjection_apply_mem (gradRange Ω) u

/-- Inner product with `W1p.gradientL q` passes unchanged through `gradProjectionL`. -/
theorem inner_gradProjectionL_gradient (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : W1p volume Ω 2) :
    ⟪gradProjectionL hd hΩ u, W1p.gradientL q⟫_ℝ = ⟪u, W1p.gradientL q⟫_ℝ := by
  have hsum := congrArg (fun z ↦ ⟪z, W1p.gradientL q⟫_ℝ)
    (gradProjectionL_add_lerayProjectionL hd hΩ u)
  rw [inner_add_left, inner_lerayProjectionL_gradient_eq_zero, add_zero] at hsum
  exact hsum

/-- **Helmholtz–Leray orthogonal decomposition in `L²(Ω; ℝ^d)`**: every `u ∈ L²(Ω; ℝ^d)` decomposes
as `u = lerayProjectionL u + W1p.gradientL φ` with `⟪lerayProjectionL u, W1p.gradientL q⟫ = 0` for
all `q ∈ W^{1,2}(Ω)`. -/
theorem helmholtz_decomp (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ φ : W1p volume Ω 2,
      u = lerayProjectionL hd hΩ u + W1p.gradientL φ ∧
      ∀ q : W1p volume Ω 2, ⟪lerayProjectionL hd hΩ u, W1p.gradientL q⟫_ℝ = 0 := by
  obtain ⟨φ, hφ⟩ := gradProjectionL_mem_range hd hΩ u
  refine ⟨φ, ?_, inner_lerayProjectionL_gradient_eq_zero hd hΩ u⟩
  rw [hφ, add_comm, gradProjectionL_add_lerayProjectionL]

/-- Vector-valued weak Laplacian `Δ : H²(Ω; ℝ^d) →L[ℝ] L²(Ω; ℝ^d)` defined componentwise via
`wkpLaplacianL 0`. -/
def vecRealLaplacianL {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SobolevHkVec Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let E := piLpLpEquiv (d := d) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sobolevHkVecCastLEL (Nat.zero_le 0)).comp (sobolevLaplacianL (Ω := Ω) 0))

/-- Definitional unfolding of `vecRealLaplacianL`. -/
theorem vecRealLaplacianL_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    vecRealLaplacianL (Ω := Ω) =
      let E := piLpLpEquiv (d := d) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      E.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((sobolevHkVecCastLEL (Nat.zero_le 0)).comp (sobolevLaplacianL (Ω := Ω) 0)) := by
  rfl

/-- Componentwise value formula for `(piLpLpEquiv _).symm (vecRealLaplacianL u) i`. -/
theorem symm_piLpLpEquiv_vecRealLaplacianL_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevHkVec Ω 2) (i : Fin d) :
    (piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm
      (vecRealLaplacianL u) i =
      Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 (u i)) := by
  rw [vecRealLaplacianL_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    sobolevHkVecCastLEL_apply, sobolevLaplacianL_apply]
  have h := value_wkpCastLEL (Nat.zero_le 0) (wkpLaplacianL (Ω := Ω) 0 (u i))
  rwa [Wkp.value_zero] at h

/-- On any open `Ω ⊆ ℝ^d`, `Wkp.value 0 (wkpLaplacianL 0 u)` agrees with `wkpWeakLaplacian u`. -/
theorem value_wkpLaplacianL_eq_wkpWeakLaplacian {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Wkp volume Ω 2 2) :
    Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) = wkpWeakLaplacian u := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let diffLp : Lp ℝ 2 μ := Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) - wkpWeakLaplacian u
  have hdiff : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • (diffLp : EuclideanSpace ℝ (Fin d) → ℝ) x
        ∂volume = 0 := by
    intro ψ
    let φ := W1p.ofTestFunctionₗ volume Ω 2 ψ
    have hφ0 := W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := 2) ψ
    have h1 := inner_gradient_eq_neg_laplacian_of_mem_w1p0 0 u hφ0
    have h2 := PaperLib.Analysis.EllipticPDE.integral_neg_wkpWeakLaplacian_mul_of_mem_w1p0 u hφ0
    have h1' : ∫ x, (-(Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x) * W1p.value φ x ∂μ =
        ∫ x, (-(wkpWeakLaplacian u : _ → ℝ) x) * W1p.value φ x ∂μ := by
      have hL : ⟪Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u), W1p.value φ⟫_ℝ =
          ∫ x, (Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x * W1p.value φ x ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      have hG : ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient φ⟫_ℝ =
          ∫ x, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ ∂μ :=
        L2.inner_def _ _
      have h1_int : ∫ x, -((Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x *
            W1p.value φ x) ∂μ =
          ∫ x, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient φ x⟫_ℝ ∂μ := by
        rw [integral_neg, ← hL, ← hG]
        exact h1.symm
      have hneg : ∫ x, (-(Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x) * W1p.value φ x ∂μ =
          ∫ x, -((Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x * W1p.value φ x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hneg, h1_int]
      exact h2.symm
    have hset : ∫ x, (ψ : _ → ℝ) x • (diffLp : _ → ℝ) x ∂μ = 0 := by
      have hi1 : Integrable
          (fun x ↦ (-(Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x) * W1p.value φ x) μ :=
        ((Lp.memLp (Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u))).neg).integrable_mul
          (Lp.memLp (W1p.value φ))
      have hi2 : Integrable
          (fun x ↦ (-(wkpWeakLaplacian u : _ → ℝ) x) * W1p.value φ x) μ :=
        ((Lp.memLp (wkpWeakLaplacian u)).neg).integrable_mul (Lp.memLp (W1p.value φ))
      have hcongr : ∫ x, (ψ : _ → ℝ) x • (diffLp : _ → ℝ) x ∂μ =
          ∫ x, ((-(wkpWeakLaplacian u : _ → ℝ) x) * W1p.value φ x -
            (-(Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u) : _ → ℝ) x) * W1p.value φ x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 u))
            (wkpWeakLaplacian u),
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ] with x hx1 hx2
        rw [show (diffLp : _ → ℝ) x = _ from hx1, Pi.sub_apply, hx2, smul_eq_mul]
        ring
      rw [hcongr, integral_sub hi2 hi1, h1', sub_self]
    rw [← hset]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)]).symm
  have hloc : LocallyIntegrableOn (diffLp : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    have : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x r).measure_lt_top⟩
    exact ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
      ((Lp.memLp diffLp).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two⟩
  have hae0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun h hcd hcs hts ↦ hdiff ⟨h, hcd, hcs, hts⟩
  exact sub_eq_zero.mp <| Lp.ext <| by
    filter_upwards [ae_restrict_of_ae hae0, ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 μ] with x hx hxΩ h0
    change (diffLp : EuclideanSpace ℝ (Fin d) → ℝ) x = _
    rw [h0]; exact hx hxΩ

/-- Squared `L²` norm of `vecRealLaplacianL u` equals the sum of squared componentwise weak
Laplacians. -/
theorem norm_vecRealLaplacianL_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevHkVec Ω 2) :
    ‖vecRealLaplacianL u‖ ^ 2 = ∑ i : Fin d, ‖wkpWeakLaplacian (u i)‖ ^ 2 := by
  rw [← (piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm.norm_map
      (vecRealLaplacianL u),
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symm_piLpLpEquiv_vecRealLaplacianL_eq, value_wkpLaplacianL_eq_wkpWeakLaplacian]

/-- **Under standard Lean axioms, global `H^2` Calderón–Zygmund bound via `vecRealLaplacianL`**:
on any bounded
$C^{k,\gamma}$ domain ($k \ge 2$), `‖u‖_{H²} ≤ C ‖Δ u‖_{L²}` for all `u ∈ H² ∩ H¹₀(Ω; ℝ^d)`. -/
theorem exists_w22_norm_le_vecRealLaplacianL_of_hasZeroDirichletTrace {k : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hk : 2 ≤ k)
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
      ‖u‖ ≤ C * ‖vecRealLaplacianL u‖ := by
  obtain ⟨C, hC, hest⟩ :=
    PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_w2p_norm_le_laplacian_of_hasZeroDirichletTrace
      (hΩ.isC11Domain hk) (Ω := Ω) (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun u hu0 ↦ le_of_sq_le_sq ?_ (mul_nonneg hC.le (norm_nonneg _))⟩
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, norm_vecRealLaplacianL_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (hest (u i) (hu0 i)) 2).trans_eq (mul_pow _ _ 2)

/-- The vector differential operator `u ↦ Δ u - ∇(div u)` (`-∇ × (∇ × u)` in `d = 3`) from
`H²(Ω; ℝ^d)` to `L²(Ω; ℝ^d)`. -/
def divGradSubLaplacianL {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SobolevHkVec Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  vecRealLaplacianL -
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
      ((wkpCastLEL (le_refl 1)).comp (sobolevDivHkL (Ω := Ω) 1))

/-- Definitional unfolding of `divGradSubLaplacianL`. -/
theorem divGradSubLaplacianL_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    divGradSubLaplacianL (Ω := Ω) =
      vecRealLaplacianL -
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
          ((wkpCastLEL (le_refl 1)).comp (sobolevDivHkL (Ω := Ω) 1)) := by
  rfl

@[simp]
theorem divGradSubLaplacianL_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevHkVec Ω 2) :
    divGradSubLaplacianL u =
      vecRealLaplacianL u - W1p.gradientL (wkpCastLEL (le_refl 1) (sobolevDivHkL 1 u)) := by
  rfl

/-- **Weak divergence-free property of `Δ u - ∇(div u)`**: for any `u ∈ H²(Ω; ℝ^d)` and
`ψ ∈ W^{1,2}_0(Ω)`, `⟪Δ u - ∇(div u), ∇ ψ⟫ = 0`. -/
theorem inner_divGradSubLaplacianL_gradient_eq_zero_of_mem_w1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevHkVec Ω 2)
    {ψ : W1p volume Ω 2} (hψ : ψ ∈ w1p0Submodule volume Ω 2) :
    ⟪divGradSubLaplacianL u, W1p.gradientL ψ⟫_ℝ = 0 := by
  let L : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (divGradSubLaplacianL u)).comp
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  have hsub : (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) ⊆ {v | L v = 0} :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun χ ↦ by
      simp only [Set.mem_ofPred_eq, L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        divGradSubLaplacianL_apply, inner_sub_left, sub_eq_zero]
      let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
      let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
      let φ := W1p.ofTestFunctionₗ volume Ω 2 χ
      have hgrad_φ : (W1p.gradient φ : _ → _) =ᵐ[μ] _root_.gradient (χ : _ → ℝ) := by
        rw [show φ = W1p.ofTestFunctionₗ volume Ω 2 χ from rfl, W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 χ
      have hpd_φ : ∀ i : Fin d, (w1pPartialDerivL i φ : _ → ℝ) =ᵐ[μ]
          fun x ↦ (∂_{e i} χ : 𝓓(Ω, ℝ)) x := fun i ↦ by
        filter_upwards [w1pPartialDerivL_apply_ae i φ, hgrad_φ] with x hx1 hx2
        have hdiff : DifferentiableAt ℝ (χ : _ → ℝ) x :=
          (χ.contDiff.differentiable (by simp)).differentiableAt
        rw [hx1, hx2, TestFunction.lineDerivOp_apply, hdiff.lineDeriv_eq_fderiv,
          ← inner_gradient_left]
      have hibp2 : ∀ (w : Wkp volume Ω 2 2) (i j k : Fin d),
          ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j) (wkpLineDerivL (Ω := Ω) 1 (e k) w)),
            w1pPartialDerivL i φ⟫_ℝ =
          ∫ x, (∂_{e k} (∂_{e j} (∂_{e i} χ)) : 𝓓(Ω, ℝ)) x • Wkp.value 2 w x ∂volume := by
        intro w i j k
        let θ : 𝓓(Ω, ℝ) := ∂_{e i} χ
        have h1 : ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
              (wkpLineDerivL (Ω := Ω) 1 (e k) w)), w1pPartialDerivL i φ⟫_ℝ =
            ∫ x, (θ : _ → ℝ) x • Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
              (wkpLineDerivL (Ω := Ω) 1 (e k) w)) x ∂volume := by
          rw [L2.inner_def]
          have hcongr : ∫ x, ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
                (wkpLineDerivL (Ω := Ω) 1 (e k) w)) x, w1pPartialDerivL i φ x⟫_ℝ ∂μ =
              ∫ x, (θ : _ → ℝ) x • Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
                (wkpLineDerivL (Ω := Ω) 1 (e k) w)) x ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hpd_φ i] with x hx
            rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul]
          rw [hcongr]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (θ.tsupport_subset hm)]
        have h2 := (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) 0 (e j)
          (wkpLineDerivL (Ω := Ω) 1 (e k) w)).integral_lineDeriv_smul_eq_neg_integral_smul θ
        simp_rw [← TestFunction.lineDerivOp_apply] at h2
        have h3 := (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) 1 (e k) w)
          |>.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{e j} θ)
        simp_rw [← TestFunction.lineDerivOp_apply] at h3
        linarith [h1, h2, h3]
      have hgrad_symm : ∀ (v : W1p volume Ω 2) (i : Fin d),
          (piLpLpEquiv μ).symm (W1p.gradientL v) i = w1pPartialDerivL i v := fun v i ↦ by
        refine Lp.ext ?_
        filter_upwards [piLpLpEquiv_symm_apply_ae (W1p.gradientL v) i,
          w1pPartialDerivL_apply_ae i v] with x hx1 hx2
        rw [hx1, hx2, W1p.gradientL_apply, EuclideanSpace.inner_single_right]
        simp
      have hLHS : ⟪vecRealLaplacianL u, W1p.gradientL φ⟫_ℝ =
          ∑ i : Fin d, ∑ j : Fin d,
            ∫ x, (∂_{e j} (∂_{e j} (∂_{e i} χ)) : 𝓓(Ω, ℝ)) x •
              Wkp.value 2 (u i) x ∂volume := by
        rw [vecRealLaplacianL_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          inner_piLpLpEquiv_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp_val : (sobolevHkVecCastLEL (Nat.zero_le 0) (sobolevLaplacianL 0 u) i) =
            ∑ j : Fin d, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
              (wkpLineDerivL (Ω := Ω) 1 (e j) (u i))) := by
          rw [sobolevHkVecCastLEL_apply, sobolevLaplacianL_apply]
          have h := value_wkpCastLEL (Nat.zero_le 0) (wkpLaplacianL (Ω := Ω) 0 (u i))
          rw [Wkp.value_zero] at h
          rw [h, wkpLaplacianL_apply, ← Wkp.valueL_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Wkp.valueL_apply 0 _
        rw [ContinuousLinearMap.comp_apply, hcomp_val, hgrad_symm φ i, sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ hibp2 (u i) i j j
      have hRHS : ⟪W1p.gradientL (wkpCastLEL (le_refl 1) (sobolevDivHkL 1 u)),
            W1p.gradientL φ⟫_ℝ =
          ∑ i : Fin d, ∑ j : Fin d,
            ∫ x, (∂_{e j} (∂_{e i} (∂_{e i} χ)) : 𝓓(Ω, ℝ)) x •
              Wkp.value 2 (u j) x ∂volume := by
        let div1 : W1p volume Ω 2 := wkpCastLEL (le_refl 1) (sobolevDivHkL 1 u)
        have hdiv1_eq : (div1 : Wkp volume Ω 2 1) = sobolevDivHkL 1 u := by
          refine Wkp.ext 1 ?_
          exact value_wkpCastLEL (le_refl 1) (sobolevDivHkL 1 u)
        change ⟪W1p.gradientL div1, W1p.gradientL φ⟫_ℝ = _
        rw [← (piLpLpEquiv μ).symm.inner_map_map, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiv_i : (piLpLpEquiv μ).symm (W1p.gradientL div1) i =
            ∑ j : Fin d, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e i)
              (wkpLineDerivL (Ω := Ω) 1 (e j) (u j))) := by
          have hp2 : w1pPartialDerivL i div1 =
              Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e i) (sobolevDivHkL 1 u)) := by
            rw [← hdiv1_eq]
            refine Lp.ext ?_
            filter_upwards [w1pPartialDerivL_apply_ae i div1,
              wkpLineDerivL_zero_ae (Ω := Ω) (e i) (div1 : Wkp volume Ω 2 1)] with x hx1 hx2
            rw [hx1, Wkp.value_zero, hx2]
          rw [hgrad_symm div1 i, hp2, sobolevDivHkL_apply, map_sum, ← Wkp.valueL_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Wkp.valueL_apply 0 _
        rw [hdiv_i, hgrad_symm φ i, sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ hibp2 (u j) i i j
      rw [hLHS, hRHS, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomm : (∂_{e i} (∂_{e i} (∂_{e j} χ)) : 𝓓(Ω, ℝ)) =
          ∂_{e j} (∂_{e i} (∂_{e i} χ)) := by
        rw [TestFunction.lineDerivOp_comm χ (e i) (e j),
          TestFunction.lineDerivOp_comm (∂_{e i} χ) (e i) (e j)]
      rw [hcomm]
  exact hsub hψ

/-- **Stokes pressure gradient `stokesPressureGradL u`**: orthogonal projection of
`Δ u - ∇(div u)` onto `(W1p.gradientL).range`, i.e., `∇ p_s(u)` solving
`⟪∇ p_s(u), ∇ q⟫ = ⟪Δ u - ∇(div u), ∇ q⟫` for all `q ∈ W^{1,2}(Ω)`. -/
def stokesPressureGradL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHkVec Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (gradProjectionL hd hΩ).comp divGradSubLaplacianL

/-- Definitional unfolding of `stokesPressureGradL`. -/
theorem stokesPressureGradL_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    stokesPressureGradL hd hΩ = (gradProjectionL hd hΩ).comp divGradSubLaplacianL := by
  rfl

@[simp]
theorem stokesPressureGradL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHkVec Ω 2) :
    stokesPressureGradL hd hΩ u = gradProjectionL hd hΩ (divGradSubLaplacianL u) := by
  rfl

/-- Weak Stokes pressure identity `⟪stokesPressureGradL u, ∇ q⟫ = ⟪divGradSubLaplacianL u, ∇ q⟫`
for all `q ∈ W^{1,2}(Ω)`. -/
theorem inner_stokesPressureGradL_gradient (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHkVec Ω 2) (q : W1p volume Ω 2) :
    ⟪stokesPressureGradL hd hΩ u, W1p.gradientL q⟫_ℝ =
      ⟪divGradSubLaplacianL u, W1p.gradientL q⟫_ℝ :=
  inner_gradProjectionL_gradient hd hΩ (divGradSubLaplacianL u) q

/-- Every `u ∈ H²(Ω; ℝ^d)` on a nonempty bounded Lipschitz domain admits a zero-mean scalar Stokes
pressure `p_s ∈ W^{1,2}(Ω)` with `W1p.gradientL p_s = stokesPressureGradL u` and
`⟪∇ p_s, ∇ q⟫ = ⟪Δ u - ∇(div u), ∇ q⟫` for all `q ∈ W^{1,2}(Ω)`. -/
theorem exists_stokesPressure_zeroMean (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (u : SobolevHkVec Ω 2) :
    ∃ p_s : W1p volume Ω 2,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p_s x = 0) ∧
      W1p.gradientL p_s = stokesPressureGradL hd hΩ u ∧
      ∀ q : W1p volume Ω 2, ⟪W1p.gradientL p_s, W1p.gradientL q⟫_ℝ =
        ⟪divGradSubLaplacianL u, W1p.gradientL q⟫_ℝ := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  obtain ⟨p₀, hp₀⟩ := gradProjectionL_mem_range hd hΩ (divGradSubLaplacianL u)
  let m : ℝ := ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p₀ x
  let p_s : W1p volume Ω 2 := p₀ - constW1p hfin m
  have hgrad : W1p.gradientL p_s = stokesPressureGradL hd hΩ u := by
    rw [show p_s = p₀ - constW1p hfin m from rfl, map_sub, W1p.gradientL_apply (constW1p hfin m),
      gradient_constW1p, sub_zero]
    exact hp₀.trans (stokesPressureGradL_apply hd hΩ u).symm
  refine ⟨p_s, ?_, hgrad, fun q ↦ by rw [hgrad, inner_stokesPressureGradL_gradient]⟩
  have hae : (W1p.value p_s : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value p₀ x - m := by
    have hv : W1p.value p_s = W1p.value p₀ - W1p.value (constW1p hfin m) := by
      rw [show p_s = p₀ - constW1p hfin m from rfl, ← W1p.valueL_apply, map_sub,
        W1p.valueL_apply, W1p.valueL_apply]
    rw [hv]
    filter_upwards [Lp.coeFn_sub (W1p.value p₀) (W1p.value (constW1p hfin m)),
      value_constW1p_ae hfin m] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  rw [integral_congr_ae hae, integral_sub ((Lp.memLp (W1p.value p₀)).integrable one_le_two)
    (integrable_const m), setIntegral_const, smul_eq_mul, Measure.real_def]
  have hvol_ne : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal ≠ 0 :=
    (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne).ne'
  have hm_eq : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * m =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p₀ x := by
    dsimp only [m]
    rw [setAverage_eq, smul_eq_mul, Measure.real_def]
    field_simp [hvol_ne]
  linarith

/-- **Weak commutator identity `(Δ 𝒫 - 𝒫 Δ) u`**: for every `u ∈ H²(Ω; ℝ^d)`,
`⟪Δ u - ∇(div u), ∇ q⟫ = ⟪(id - 𝒫)(Δ u) - ∇(div u), ∇ q⟫` for all `q ∈ W^{1,2}(Ω)`. -/
theorem inner_divGradSubLaplacianL_gradient_eq_inner_leray_commutator
    (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHkVec Ω 2) (q : W1p volume Ω 2) :
    ⟪divGradSubLaplacianL u, W1p.gradientL q⟫_ℝ =
      ⟪(vecRealLaplacianL u - lerayProjectionL hd hΩ (vecRealLaplacianL u)) -
        W1p.gradientL (wkpCastLEL (le_refl 1) (sobolevDivHkL 1 u)), W1p.gradientL q⟫_ℝ := by
  rw [divGradSubLaplacianL_apply, inner_sub_left, inner_sub_left, inner_sub_left,
    inner_lerayProjectionL_gradient_eq_zero, sub_zero]

end HelmholtzLerayAndStokesPressure

end TauCeti.PDE
