/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.BoundaryReflection

import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.BallSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.CornerWeak
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.ReflectedWeak

/-!
# Local `C^{1,1/2}` Schauder Estimates for Cylindrical Slabs

This module combines the interior, lateral-Fermi, right-cap, and corner weak-reflection
identities with the translation-invariant local `C^{1,1/2}` Schauder estimate
(`TauCeti.PDE.exists_c1Half_ball_of_weakDiv`) to establish uniform `C^{1,1/2}` estimates on balls
in all four geometric regimes (interior, lateral boundary, right cap, and lateral-cap corner).

## Main declarations

* `PDE.LocalSchauder.dist_sq_eq_axial_add_cross`, `PDE.LocalSchauder.abs_axialCoord_sub_le_dist`,
  `PDE.LocalSchauder.dist_cylCrossProj_le_dist`: cylindrical Pythagorean distance identity and
  `1`-Lipschitz bounds for axial and cross-sectional projections.
* `PDE.LocalSchauder.fermi_neumann_zero`, `PDE.LocalSchauder.ball_subset_cylTube_of_zero`:
  flattened homogeneous Neumann boundary condition and centered ball inclusion in the cylindrical
  Fermi tube.
* `PDE.LocalSchauder.exists_interior_c1Half_ball`: uniform interior `C^{1,1/2}` Schauder estimate on
  balls.
* `PDE.LocalSchauder.exists_lateral_c1Half_ball`: uniform lateral-boundary `C^{1,1/2}` Schauder
  estimate for even-reflected Fermi pullbacks.
* `PDE.LocalSchauder.exists_rightCap_c1Half_ball`: uniform right-cap `C^{1,1/2}` Schauder estimate
  for shifted odd-reflected Dirichlet extensions.
* `PDE.LocalSchauder.exists_corner_c1Half_ball`: uniform lateral-cap corner `C^{1,1/2}` Schauder
  estimate for shifted corner-reflected Fermi pullbacks.
-/

open Filter Metric MeasureTheory Set Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace InnerProductSpace
open scoped Laplacian ContDiff

namespace PDE.LocalSchauder

open TauCeti TauCeti.PDE PDE.CornerWeak
open PaperLib.Analysis.PDE PaperLib.Analysis.PDE.CrossFermiChart

section Helpers

/-- Pythagorean decomposition of squared Euclidean distance in `ℝ^{d+2}` into the axial
(`axialCoord`) and cross-sectional (`cylCrossProj`) components. -/
public lemma dist_sq_eq_axial_add_cross {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    dist u v ^ 2 = (axialCoord u - axialCoord v) ^ 2 +
      dist (cylCrossProj u) (cylCrossProj v) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]
  congr 1
  · rw [axialCoord_def, axialCoord_def, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, cylCrossProj_apply (Nat.succ_pos _),
      cylCrossProj_apply (Nat.succ_pos _), Real.norm_eq_abs, Real.norm_eq_abs]
    rfl

/-- The axial coordinate projection `axialCoord` on `ℝ^{d+2}` is `1`-Lipschitz:
`|axialCoord u - axialCoord v| ≤ dist u v`. -/
public lemma abs_axialCoord_sub_le_dist {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    |axialCoord u - axialCoord v| ≤ dist u v := by
  have hsq : |axialCoord u - axialCoord v| ^ 2 ≤ dist u v ^ 2 := by
    rw [sq_abs, dist_sq_eq_axial_add_cross]
    linarith [sq_nonneg (dist (cylCrossProj u) (cylCrossProj v))]
  exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).1 hsq

/-- The cross-sectional projection `cylCrossProj` on `ℝ^{d+2}` is `1`-Lipschitz:
`dist (cylCrossProj u) (cylCrossProj v) ≤ dist u v`. -/
public lemma dist_cylCrossProj_le_dist {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    dist (cylCrossProj u) (cylCrossProj v) ≤ dist u v := by
  have hsq : dist (cylCrossProj u) (cylCrossProj v) ^ 2 ≤ dist u v ^ 2 := by
    rw [dist_sq_eq_axial_add_cross]
    linarith [sq_nonneg (axialCoord u - axialCoord v)]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 hsq

private lemma aestronglyMeasurable_ite {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {B s : Set (EuclideanSpace ℝ (Fin (d + 2)))} [DecidablePred (· ∈ s)]
    {f₁ f₂ : EuclideanSpace ℝ (Fin (d + 2)) → F} (hs : MeasurableSet s)
    (h₁ : AEStronglyMeasurable f₁ (volume.restrict (B ∩ s)))
    (h₂ : AEStronglyMeasurable f₂ (volume.restrict (B ∩ sᶜ))) :
    AEStronglyMeasurable (fun y ↦ if y ∈ s then f₁ y else f₂ y) (volume.restrict B) := by
  have h1' : AEStronglyMeasurable f₁ ((volume.restrict B).restrict s) := by
    rwa [Measure.restrict_restrict hs, inter_comm]
  have h2' : AEStronglyMeasurable f₂ ((volume.restrict B).restrict sᶜ) := by
    rwa [Measure.restrict_restrict hs.compl, inter_comm]
  have hp := h1'.piecewise hs.nullMeasurableSet h2'
  exact hp.congr (ae_of_all _ fun y ↦ by simp [Set.piecewise])

private lemma stationaryDriftOp_sub_const {d : ℕ}
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 2))}
    (hw : ContDiffAt ℝ 2 w x) (c : ℝ) :
    stationaryDriftOp k (fun z ↦ w z - c) x = stationaryDriftOp k w x := by
  have hgrad : ∀ z, ∇ (fun y ↦ w y - c) z = ∇ w z := fun z ↦ by
    simp only [gradient, fderiv_sub_const]
  have hlap : Δ (fun y ↦ w y - c) x = Δ w x := by
    have heq : (fun y ↦ w y - c) = w - fun _ ↦ c := rfl
    rw [heq, hw.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const]
    simp
  rw [stationaryDriftOp_apply, stationaryDriftOp_apply, hlap, hgrad x]

private lemma corner_neumann_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))} {f : ℝ → ℝ}
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hw_cd1 : ∀ x ∈ closure (cylSlab Ω R a), ContDiffAt ℝ 1 w x)
    (hw_sol : IsStationaryCylSol Ω (Ioo R a) k f w)
    {x : EuclideanSpace ℝ (Fin (d + 2))} (hx_cl : x ∈ closure (cylDomain Ω))
    (hx_fr : cylCrossProj x ∈ frontier Ω) (hx_a : axialCoord x = a)
    {ν' : EuclideanSpace ℝ (Fin (d + 1))} (hν' : HasInwardUnitNormalAt Ω ν' (cylCrossProj x)) :
    ⟪∇ w x, cylLiftNormal ν'⟫_ℝ = 0 := by
  obtain ⟨-, -, -, hbc⟩ := isStationaryCylSol_iff.1 hw_sol
  have hx_slab : x ∈ closure (cylSlab Ω R a) := by
    rw [closure_cylSlab (Nat.succ_pos _) Ω hRa]
    exact ⟨hx_cl, by linarith, hx_a.le⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun t ↦ x - t • EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ)
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous γ :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0 : γ 0 = x := by simp [γ]
    exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hgw_cont : ContinuousAt (∇ w) x :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
      ((hw_cd1 x hx_slab).continuousAt_fderiv one_ne_zero)
  have hlim : Tendsto (fun t ↦ ⟪∇ w (γ t), cylLiftNormal ν'⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪∇ w x, cylLiftNormal ν'⟫_ℝ) :=
    ((hgw_cont.tendsto.comp hγ_tend).inner tendsto_const_nhds)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪∇ w (γ t), cylLiftNormal ν'⟫_ℝ = 0 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.2 hRa)) fun t ⟨ht0, htR⟩ ↦ ?_
    have hcp : cylCrossProj (γ t) = cylCrossProj x := by
      ext j
      rw [cylCrossProj_apply (Nat.succ_pos _), cylCrossProj_apply (Nat.succ_pos _)]
      simp [γ]
    have hax : axialCoord (γ t) = a - t := by
      rw [axialCoord_def, ← hx_a, axialCoord_def]
      simp [γ]
    have hmem : γ t ∈ cylLateralSlice Ω (Ioo R a) := by
      rw [cylLateralSlice_def, cylLateralBoundary_def]
      exact ⟨⟨Nat.succ_pos _, hcp ▸ hx_fr⟩, hax ▸ ⟨by linarith, by linarith⟩⟩
    exact hbc (γ t) hmem ν' (hcp ▸ hν')
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- In a cylindrical Fermi chart `C : CrossFermiChart Ω q`, a stationary cylindrical solution `w`
on `cylSlab Ω R a` (`R < a`) that is `C¹` on `closure (cylSlab Ω R a)` satisfies the homogeneous
flattened Neumann condition `(∇ ((fun z ↦ w z - c) ∘ C.cylΦ) y) (Fin.last (d + 1)) = 0` for any
constant shift `c : ℝ` at every boundary point `y ∈ C.cylTubeBig` with `y (Fin.last (d + 1)) = 0`
and `R < y 0 ≤ a` (including the right-cap corner `y 0 = a`). -/
public lemma fermi_neumann_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω q)
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))} {f : ℝ → ℝ}
    {R a : ℝ} (hRa : R < a) {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hw_cd1 : ∀ x ∈ closure (cylSlab Ω R a), ContDiffAt ℝ 1 w x)
    (hw_sol : IsStationaryCylSol Ω (Ioo R a) k f w)
    (c : ℝ) {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C)
    (hy_last : y (Fin.last (d + 1)) = 0) (hy0_gt : R < y 0) (hy0_le : y 0 ≤ a) :
    (∇ ((fun z ↦ w z - c) ∘ cylΦ C) y) (Fin.last (d + 1)) = 0 := by
  have hy'_ball : cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
    (mem_cylTubeBig_iff C).1 hy
  have hy'_last : cylCrossProj y (Fin.last d) = 0 := by
    rw [cylCrossProj_apply (Nat.succ_pos _)]
    have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
      Fin.ext (by simp [Fin.val_last])
    rwa [heq]
  have hfr : cylCrossProj (cylΦ C y) ∈ frontier Ω := by
    rw [cylCrossProj_cylΦ C]
    exact (C.hmem_frontier _ hy'_ball).2 hy'_last
  have hcl : cylΦ C y ∈ closure (cylDomain Ω) := by
    rw [closure_cylDomain (Nat.succ_pos _)]
    exact frontier_subset_closure hfr
  have hax : axialCoord (cylΦ C y) = y 0 := by
    rw [axialCoord_cylΦ C, axialCoord_def]; simp
  have hslab : cylΦ C y ∈ closure (cylSlab Ω R a) := by
    rw [closure_cylSlab (Nat.succ_pos _) Ω hRa]
    exact ⟨hcl, hax ▸ hy0_gt.le, hax ▸ hy0_le⟩
  have hν' : HasInwardUnitNormalAt Ω (C.ν (cylCrossProj y)) (cylCrossProj (cylΦ C y)) := by
    rw [cylCrossProj_cylΦ C]
    exact C.hnormal _ hy'_ball hy'_last
  have hu_diff : DifferentiableAt ℝ (fun z ↦ w z - c) (cylΦ C y) :=
    ((hw_cd1 _ hslab).sub contDiffAt_const).differentiableAt one_ne_zero
  have hΦ_diff : DifferentiableAt ℝ (cylΦ C) y :=
    ((contDiffOn_cylΦ C).contDiffAt ((isOpen_cylTubeBig C).mem_nhds hy)).differentiableAt
      (by norm_num)
  have hcomp := gradient_comp_eq_adjoint_fderiv hu_diff hΦ_diff
  have hgrad_c : ∇ (fun z ↦ w z - c) (cylΦ C y) = ∇ w (cylΦ C y) := by
    simp only [gradient, fderiv_sub_const]
  have hinner0 : ⟪∇ w (cylΦ C y), cylLiftNormal (C.ν (cylCrossProj y))⟫_ℝ = 0 := by
    rcases lt_or_eq_of_le hy0_le with hlt | heq
    · obtain ⟨-, -, -, hbc⟩ := isStationaryCylSol_iff.1 hw_sol
      have hmem : cylΦ C y ∈ cylLateralSlice Ω (Ioo R a) := by
        rw [cylLateralSlice_def, cylLateralBoundary_def]
        exact ⟨⟨Nat.succ_pos _, hfr⟩, hax ▸ ⟨hy0_gt, hlt⟩⟩
      exact hbc _ hmem _ hν'
    · exact corner_neumann_zero hRa hw_cd1 hw_sol hcl hfr (hax.trans heq) hν'
  calc (∇ ((fun z ↦ w z - c) ∘ cylΦ C) y) (Fin.last (d + 1))
      = ⟪∇ ((fun z ↦ w z - c) ∘ cylΦ C) y, EuclideanSpace.single (Fin.last (d + 1)) 1⟫_ℝ := by
          rw [EuclideanSpace.inner_single_right]; simp
    _ = ⟪(fderiv ℝ (cylΦ C) y).adjoint (∇ w (cylΦ C y)),
          EuclideanSpace.single (Fin.last (d + 1)) 1⟫_ℝ := by
          rw [hcomp, hgrad_c]
    _ = ⟪∇ w (cylΦ C y), fderiv ℝ (cylΦ C) y (EuclideanSpace.single (Fin.last (d + 1)) 1)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = ⟪∇ w (cylΦ C y), cylLiftNormal (C.ν (cylCrossProj y))⟫_ℝ := by
          rw [fderiv_cylΦ_single_last C hy]
    _ = 0 := hinner0

private lemma norm_pullbackDrift_cylΦ_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω q)
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))} {M_k : ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C)
    (hk : ‖k (cylΦ C y)‖ ≤ M_k) :
    ‖pullbackDrift (cylΦ C) k y‖ ≤ 2 ^ (d + 2) * 2 * M_k := by
  have h1 := norm_pullbackDrift_le (U := ⟨cylTubeBig C, isOpen_cylTubeBig C⟩)
    (V := ⟨cylImageBig C, isOpen_cylImageBig C⟩) (Φ := cylΦ C) (Ψ := cylΨ C)
    ((contDiffOn_cylΦ C).differentiableOn (by norm_num)) (cylΦ_mapsTo C)
    ((contDiffOn_cylΨ C).differentiableOn (by norm_num)) (cylΦ_cylΨ C) (cylΨ_cylΦ C) k hy
    (norm_fderiv_cylΦ_le C hy) (norm_fderiv_cylΨ_le C (cylΦ_mapsTo C hy))
  rw [Fintype.card_fin] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hk (by positivity))

private lemma abs_pullbackDensity_cylΦ_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω q)
    {g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {M_f : ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))} (hy : y ∈ cylTubeBig C)
    (hg : |g (cylΦ C y)| ≤ M_f) :
    |pullbackDensity (cylΦ C) g y| ≤ 2 ^ (d + 2) * M_f := by
  rw [pullbackDensity_apply, abs_mul, abs_abs]
  exact mul_le_mul (abs_det_fderiv_cylΦ_le C hy) hg (abs_nonneg _) (by positivity)

private lemma continuousOn_pullbackDrift_cylΦ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω q)
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hk : Continuous k) :
    ContinuousOn (pullbackDrift (cylΦ C) k) (cylTubeBig C) := by
  have hdet : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) (cylTubeBig C) :=
    continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
          (isOpen_cylTubeBig C) le_rfl))
  have hDΨ : ContinuousOn (fun y ↦ fderiv ℝ (cylΨ C) (cylΦ C y)) (cylTubeBig C) :=
    (((contDiffOn_cylΨ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
      (isOpen_cylImageBig C) le_rfl).comp ((contDiffOn_cylΦ C).continuousOn) (cylΦ_mapsTo C)
  have hkΦ : ContinuousOn (fun y ↦ k (cylΦ C y)) (cylTubeBig C) :=
    hk.comp_continuousOn (contDiffOn_cylΦ C).continuousOn
  refine (hdet.smul (hDΨ.clm_apply hkΦ)).congr fun y hy ↦ ?_
  exact pullbackDrift_eq_of_invOn (U := ⟨cylTubeBig C, isOpen_cylTubeBig C⟩)
    (V := ⟨cylImageBig C, isOpen_cylImageBig C⟩)
    ((contDiffOn_cylΦ C).differentiableOn (by norm_num))
    (cylΦ_mapsTo C) ((contDiffOn_cylΨ C).differentiableOn (by norm_num))
    (cylΦ_cylΨ C) (cylΨ_cylΦ C) k hy

private lemma continuousOn_pullbackDensity_cylΦ {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {q : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω q) {g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hs : s ⊆ cylTubeBig C)
    (hg : ContinuousOn g (cylΦ C '' s)) :
    ContinuousOn (pullbackDensity (cylΦ C) g) s := by
  have hdet : ContinuousOn (fun y ↦ |(fderiv ℝ (cylΦ C) y).det|) s :=
    (continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (((contDiffOn_cylΦ C).of_le one_le_two).continuousOn_fderiv_of_isOpen
          (isOpen_cylTubeBig C) le_rfl))).mono hs
  have hgΦ : ContinuousOn (fun y ↦ g (cylΦ C y)) s :=
    hg.comp ((contDiffOn_cylΦ C).continuousOn.mono hs) (mapsTo_image (cylΦ C) s)
  exact (hdet.mul hgΦ).congr fun y _ ↦ pullbackDensity_apply (cylΦ C) g y

/-- Any open ball `ball y₀ R` centered on the Fermi chart axis (`cylCrossProj y₀ = 0`) with radius
`R ≤ C.r` is contained in the cylindrical Fermi tube `C.cylTube`. -/
public lemma ball_subset_cylTube_of_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω q)
    {y₀ : EuclideanSpace ℝ (Fin (d + 2))} {R : ℝ}
    (hy₀ : cylCrossProj y₀ = 0) (hR : R ≤ C.r) :
    ball y₀ R ⊆ cylTube C := by
  intro y hy
  rw [mem_cylTube_iff C, mem_closedBall, ← hy₀]
  calc dist (cylCrossProj y) (cylCrossProj y₀) ≤ dist y y₀ := dist_cylCrossProj_le_dist y y₀
    _ ≤ R := (mem_ball.1 hy).le
    _ ≤ 3 * C.r / 2 := by linarith [C.hr]

private lemma uniformlyEllipticOn_mono {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω₁ Ω₂ : Set X} {a : X → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn Ω₂ a lam Lam) (hsub : Ω₁ ⊆ Ω₂) :
    UniformlyEllipticOn Ω₁ a lam Lam := by
  obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 h
  exact uniformlyEllipticOn_iff.2 ⟨h1, h2, fun _ hx ↦ h3 (hsub hx)⟩

end Helpers

public section

/-- **Uniform interior `C^{1,1/2}` Schauder estimate on balls.**
Given `M_k ≥ 0`, `M_f ≥ 0`, and `R > 0`, there exists `B > 0` (depending only on `d`, `M_k`, `M_f`,
and `R`, independent of `x₀`, `k`, `f`, `w`) such that any `C²` solution `w` of
`stationaryDriftOp k w = f ∘ w` on `ball x₀ R` taking values in `[0, 1]`, with drift `k` continuous
and bounded in norm by `M_k` on `ball x₀ R` and reaction `f` continuous and bounded in absolute
value by `M_f` on `[0, 1]`, satisfies `‖∇ w x‖ ≤ B` and
`HolderOnWith B.toNNReal (1 / 2) (∇ w) (closedBall x₀ (R / 2))` on `closedBall x₀ (R / 2)`. -/
theorem exists_interior_c1Half_ball {d : ℕ} {M_k M_f R : ℝ}
    (hM_k : 0 ≤ M_k) (hM_f : 0 ≤ M_f) (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 2)))
      {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
      {f : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      ContDiffOn ℝ 2 w (ball x₀ R) →
      (∀ x ∈ ball x₀ R, w x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ ball x₀ R, stationaryDriftOp k w x = f (w x)) →
      ContinuousOn k (ball x₀ R) →
      (∀ x ∈ ball x₀ R, ‖k x‖ ≤ M_k) →
      ContinuousOn f (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f) →
      (∀ x ∈ closedBall x₀ (R / 2), ‖∇ w x‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ w) (closedBall x₀ (R / 2)) := by
  obtain ⟨C, hC, hsch⟩ :=
    exists_c1Half_ball_of_weakDiv (d + 1) (lam := 1) (Lam := 1) (Ka := 0) (Mb := M_k) (R := R)
      one_pos hM_k hR
  refine ⟨C * (1 + M_f), by positivity, fun x₀ {k f w} hw_cd hw_mem hpde hk_cont hk_bdd hf_cont
      hf_bdd ↦ ?_⟩
  have hfw_cont : ContinuousOn (fun x ↦ f (w x)) (ball x₀ R) :=
    hf_cont.comp hw_cd.continuousOn hw_mem
  have h1_ell : UniformlyEllipticOn (ball x₀ R)
      (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)) 1 1 :=
    uniformlyEllipticOn_mono (uniformlyEllipticOn_const_one_one (n := Fin (d + 2)) (Ω := univ))
      (subset_univ _)
  have h1_hol : HolderOnWith 0 (1 / 2)
      (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦
        matrixBilinearForm (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)) (ball x₀ R) :=
    fun _ _ _ _ ↦ by simp
  refine hsch x₀ (u := w) (a := fun _ ↦ 1) (b := k) (g := fun x ↦ f (w x)) (Mu := 1) (Mg := M_f)
    zero_le_one hM_f (hw_cd.of_le one_le_two)
    (fun x hx ↦ abs_le.2 ⟨by linarith [(hw_mem x hx).1], (hw_mem x hx).2⟩)
    h1_ell h1_hol
    (hk_cont.aestronglyMeasurable isOpen_ball.measurableSet) hk_bdd
    (hfw_cont.aestronglyMeasurable isOpen_ball.measurableSet)
    (fun x hx ↦ hf_bdd (w x) (hw_mem x hx))
    fun φ ↦ ?_
  have hweak := setIntegral_stationaryDriftOp_weak isOpen_ball hw_cd hk_cont hpde
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
  refine (setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_).trans hweak
  rw [matrixBilinearForm_one_eq_inner]

end

public section

/-- **Uniform lateral-boundary `C^{1,1/2}` Schauder estimate on Fermi balls.**
Given a cross-sectional Fermi chart `C : CrossFermiChart Ω q`, `M_k ≥ 0`, `M_f ≥ 0`, and `R > 0`,
there exists `B > 0` (independent of `y₀`, `k`, `f`, `R_s`, `a`, `w`) such that whenever `R_s < a`,
`y₀ (Fin.last (d + 1)) = 0`, `ball y₀ R ⊆ C.cylTube`, `R_s ≤ y₀ 0 - R`, `y₀ 0 + R ≤ a`, `k` is
continuous with `‖k‖ ≤ M_k` on `closure (cylDomain Ω)`, `f` is continuous with `|f| ≤ M_f` on
`[0, 1]`, and `w` is a stationary cylindrical solution on `Ioo R_s a` that is `C¹` and
`[0, 1]`-valued on `closure (cylSlab Ω R_s a)`, the even reflection
`v := evenReflect (Fin.last (d + 1)) 0 (w ∘ C.cylΦ)` is `C¹` with `|v| ≤ 2` on `ball y₀ R`, and
satisfies `‖∇ v‖ ≤ B` and `HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ (R / 2))`. -/
theorem exists_lateral_c1Half_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {q : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω q) {M_k M_f R : ℝ} (hM_k : 0 ≤ M_k) (hM_f : 0 ≤ M_f) (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (y₀ : EuclideanSpace ℝ (Fin (d + 2)))
      {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
      {f : ℝ → ℝ} {R_s a : ℝ} {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      R_s < a → y₀ (Fin.last (d + 1)) = 0 → ball y₀ R ⊆ cylTube C →
      R_s ≤ y₀ 0 - R → y₀ 0 + R ≤ a →
      Continuous k → (∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k) →
      Continuous f → (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f) →
      (∀ x ∈ closure (cylSlab Ω R_s a), ContDiffAt ℝ 1 w x) →
      (∀ x ∈ closure (cylSlab Ω R_s a), w x ∈ Icc (0 : ℝ) 1) →
      IsStationaryCylSol Ω (Ioo R_s a) k f w →
      let v := evenReflect (Fin.last (d + 1)) 0 (w ∘ cylΦ C)
      ContDiffOn ℝ 1 v (ball y₀ R) ∧
      (∀ y ∈ ball y₀ R, |v y| ≤ 2) ∧
      (∀ y ∈ closedBall y₀ (R / 2), ‖∇ v y‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ (R / 2)) := by
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_cylAEven C
  let Mb : ℝ := 2 ^ (d + 2) * 2 * M_k
  let Mg : ℝ := 2 ^ (d + 2) * M_f
  obtain ⟨C₀, hC₀, hsch⟩ :=
    exists_c1Half_ball_of_weakDiv (d + 1) (lam := 1 / 8) (Lam := 2 ^ (d + 2) * 4)
      (Ka := Ka) (Mb := Mb) (R := R) (by norm_num) (by positivity) hR
  refine ⟨C₀ * (1 + Mg), by positivity, fun y₀ {k f R_s a w} hRa hy₀_last hB_tube hlo hhi
      hk_cont hk_bdd hf_cont hf_bdd hw_cd1 hw_mem hw_sol ↦ ?_⟩
  let il : Fin (d + 2) := Fin.last (d + 1)
  let B := ball y₀ R
  let B_pos := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 < y il}
  let B_ge := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y il}
  let v := evenReflect il 0 (w ∘ cylΦ C)
  let b_even : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) := fun y ↦
    if 0 ≤ y il then pullbackDrift (cylΦ C) k y
    else reflectCoordLinear il (pullbackDrift (cylΦ C) k (reflectCoordLinear il y))
  let g_even : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦
    if 0 ≤ y il then pullbackDensity (cylΦ C) (f ∘ w) y
    else pullbackDensity (cylΦ C) (f ∘ w) (reflectCoordLinear il y)
  have hB_big : B ⊆ cylTubeBig C := hB_tube.trans (cylTube_subset_cylTubeBig C)
  have hB_sym : ∀ y ∈ B, reflectCoordAt il 0 y ∈ B :=
    fun y hy ↦ (reflectCoordAt_mem_ball_iff hy₀_last).2 hy
  have hy0_Ioo : ∀ y ∈ B, y 0 ∈ Ioo R_s a := fun y hy ↦ by
    have hd : |y 0 - y₀ 0| < R := by
      have h1 := (abs_axialCoord_sub_le_dist y y₀).trans_lt (mem_ball.1 hy)
      simpa [axialCoord_def] using h1
    rw [abs_lt] at hd
    exact ⟨by linarith, by linarith⟩
  have hmem_slab_ge : ∀ y ∈ B, 0 ≤ y il → cylΦ C y ∈ closure (cylSlab Ω R_s a) :=
      fun y hy hyl ↦ by
    rw [closure_cylSlab (Nat.succ_pos _) Ω hRa, closure_cylDomain (Nat.succ_pos _)]
    have hy'_ball : cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
      (mem_cylTubeBig_iff C).1 (hB_big hy)
    have hy'_ge : 0 ≤ cylCrossProj y (Fin.last d) := by
      rw [cylCrossProj_apply (Nat.succ_pos _)]
      have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = il :=
        Fin.ext (by simp [il, Fin.val_last])
      rwa [heq]
    have hax : axialCoord (cylΦ C y) = y 0 := by rw [axialCoord_cylΦ C, axialCoord_def]; simp
    exact ⟨by rw [Set.mem_preimage, cylCrossProj_cylΦ C]
              exact (C.hmem_closure _ hy'_ball).2 hy'_ge,
      hax ▸ (hy0_Ioo y hy).1.le, hax ▸ (hy0_Ioo y hy).2.le⟩
  have hmem_slab_pos : ∀ y ∈ B_pos, cylΦ C y ∈ cylSlab Ω R_s a := fun y hy ↦ by
    rw [cylSlab_def, cylSlice_def, cylDomain_def]
    have hy'_ball : cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
      (mem_cylTubeBig_iff C).1 (hB_big hy.1)
    have hy'_pos : 0 < cylCrossProj y (Fin.last d) := by
      rw [cylCrossProj_apply (Nat.succ_pos _)]
      have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = il :=
        Fin.ext (by simp [il, Fin.val_last])
      rw [heq]; exact hy.2
    have hax : axialCoord (cylΦ C y) = y 0 := by rw [axialCoord_cylΦ C, axialCoord_def]; simp
    exact ⟨⟨Nat.succ_pos _,
      by rw [cylCrossProj_cylΦ C]; exact (C.hmem_Ω _ hy'_ball).2 hy'_pos⟩,
      hax ▸ hy0_Ioo y hy.1⟩
  have hu_cd1 : ∀ y ∈ B, 0 ≤ y il → ContDiffAt ℝ 1 (w ∘ cylΦ C) y := fun y hy hyl ↦
    (hw_cd1 _ (hmem_slab_ge y hy hyl)).comp y
      (((contDiffOn_cylΦ C).of_le one_le_two).contDiffAt
        ((isOpen_cylTubeBig C).mem_nhds (hB_big hy)))
  have hneu : ∀ y ∈ B, y il = 0 → (∇ (w ∘ cylΦ C) y) il = 0 := fun y hy hyl ↦ by
    have h := fermi_neumann_zero C hRa hw_cd1 hw_sol 0 (hB_big hy) hyl
      (hy0_Ioo y hy).1 (hy0_Ioo y hy).2.le
    simpa only [sub_zero] using h
  obtain ⟨hv_cd, -, -⟩ := contDiffOn_evenReflect isOpen_ball hB_sym hu_cd1 hneu
  have hv_bdd1 : ∀ y ∈ B, |v y| ≤ 1 := fun y hy ↦ by
    by_cases hyl : 0 ≤ y il
    · dsimp only [v]; rw [evenReflect_of_ge hyl, Function.comp_apply]
      have hm := hw_mem _ (hmem_slab_ge y hy hyl)
      exact abs_le.2 ⟨by linarith [hm.1], hm.2⟩
    · push Not at hyl
      dsimp only [v]; rw [evenReflect_of_lt hyl, Function.comp_apply]
      have hRy : reflectCoordAt il 0 y ∈ B := hB_sym y hy
      have hRyl : 0 ≤ (reflectCoordAt il 0 y) il := by rw [reflectCoordAt_apply_self]; linarith
      have hm := hw_mem _ (hmem_slab_ge _ hRy hRyl)
      exact abs_le.2 ⟨by linarith [hm.1], hm.2⟩
  have hs_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y il} :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.measurable
  have hb_meas : AEStronglyMeasurable b_even (volume.restrict B) := by
    refine aestronglyMeasurable_ite (s := {y | 0 ≤ y il}) hs_meas ?_ ?_
    · exact ((continuousOn_pullbackDrift_cylΦ C hk_cont).mono
        (inter_subset_left.trans hB_big)).aestronglyMeasurable
        (isOpen_ball.measurableSet.inter hs_meas)
    · have hmaps : MapsTo (reflectCoordLinear il)
          (B ∩ {y | 0 ≤ y il}ᶜ) (cylTubeBig C) := fun y hy ↦
        hB_big (by rw [← reflectCoordAt_zero]; exact hB_sym y hy.1)
      exact ((reflectCoordLinear il).continuous.comp_continuousOn
        ((continuousOn_pullbackDrift_cylΦ C hk_cont).comp
          (reflectCoordLinear il).continuous.continuousOn hmaps)).aestronglyMeasurable
        (isOpen_ball.measurableSet.inter hs_meas.compl)
  have hb_bdd : ∀ y ∈ B, ‖b_even y‖ ≤ Mb := fun y hy ↦ by
    dsimp only [b_even]
    by_cases hyl : 0 ≤ y il
    · simp only [hyl, ↓reduceIte]
      have hcl : cylΦ C y ∈ closure (cylDomain Ω) := by
        have hm := hmem_slab_ge y hy hyl
        rw [closure_cylSlab (Nat.succ_pos _) Ω hRa] at hm; exact hm.1
      exact norm_pullbackDrift_cylΦ_le C (hB_big hy) (hk_bdd _ hcl)
    · simp only [hyl, ↓reduceIte, LinearIsometryEquiv.norm_map]
      have hRy : reflectCoordLinear il y ∈ B := by
        rw [← reflectCoordAt_zero]; exact hB_sym y hy
      have hRyl : 0 ≤ (reflectCoordLinear il y) il := by
        rw [reflectCoordLinear_apply_self]; linarith
      have hcl : cylΦ C (reflectCoordLinear il y) ∈ closure (cylDomain Ω) := by
        have hm := hmem_slab_ge _ hRy hRyl
        rw [closure_cylSlab (Nat.succ_pos _) Ω hRa] at hm; exact hm.1
      exact norm_pullbackDrift_cylΦ_le C (hB_big hRy) (hk_bdd _ hcl)
  have hfw_cont_ge : ContinuousOn (f ∘ w) (cylΦ C '' B_ge) := by
    refine hf_cont.comp_continuousOn fun x hx ↦ ?_
    rcases hx with ⟨y, ⟨hyB, hyl⟩, rfl⟩
    exact (hw_cd1 _ (hmem_slab_ge y hyB hyl)).continuousAt.continuousWithinAt
  have hg_meas : AEStronglyMeasurable g_even (volume.restrict B) := by
    refine aestronglyMeasurable_ite (s := {y | 0 ≤ y il}) hs_meas ?_ ?_
    · exact (continuousOn_pullbackDensity_cylΦ C (inter_subset_left.trans hB_big)
        hfw_cont_ge).aestronglyMeasurable (isOpen_ball.measurableSet.inter hs_meas)
    · have hmaps : MapsTo (reflectCoordLinear il) (B ∩ {y | 0 ≤ y il}ᶜ) B_ge := fun y hy ↦
        ⟨by rw [← reflectCoordAt_zero]; exact hB_sym y hy.1, by
          change 0 ≤ (reflectCoordLinear il y) il
          rw [reflectCoordLinear_apply_self]
          have hlt : y il < 0 := not_le.1 hy.2
          linarith⟩
      exact ((continuousOn_pullbackDensity_cylΦ C (inter_subset_left.trans hB_big)
        hfw_cont_ge).comp (reflectCoordLinear il).continuous.continuousOn
        hmaps).aestronglyMeasurable (isOpen_ball.measurableSet.inter hs_meas.compl)
  have hg_bdd : ∀ y ∈ B, |g_even y| ≤ Mg := fun y hy ↦ by
    dsimp only [g_even]
    by_cases hyl : 0 ≤ y il
    · simp only [hyl, ↓reduceIte]
      exact abs_pullbackDensity_cylΦ_le C (hB_big hy)
        (hf_bdd _ (hw_mem _ (hmem_slab_ge y hy hyl)))
    · simp only [hyl, ↓reduceIte]
      have hRy : reflectCoordLinear il y ∈ B := by
        rw [← reflectCoordAt_zero]; exact hB_sym y hy
      have hRyl : 0 ≤ (reflectCoordLinear il y) il := by
        rw [reflectCoordLinear_apply_self]; linarith
      exact abs_pullbackDensity_cylΦ_le C (hB_big hRy)
        (hf_bdd _ (hw_mem _ (hmem_slab_ge _ hRy hRyl)))
  obtain ⟨hw_cd2_slab, -, hpde_slab, -⟩ := isStationaryCylSol_iff.1 hw_sol
  have hu_cd2 : ContDiffOn ℝ 2 w (cylΦ C '' B_pos) := fun x hx ↦ by
    rcases hx with ⟨y, hy, rfl⟩
    exact (hw_cd2_slab _ ((cylSlab_def (n := d + 2) Ω R_s a) ▸
      hmem_slab_pos y hy)).contDiffWithinAt
  have hpde_pos : ∀ x ∈ cylΦ C '' B_pos, stationaryDriftOp k w x = (f ∘ w) x := by
    rintro _ ⟨y, hy, rfl⟩
    exact hpde_slab _ ((cylSlab_def (n := d + 2) Ω R_s a) ▸ hmem_slab_pos y hy)
  have hres := hsch y₀ (u := v) (a := cylAEven C) (b := b_even) (g := g_even) (Mu := 1) (Mg := Mg)
    zero_le_one (by positivity) hv_cd hv_bdd1
    (uniformlyEllipticOn_mono (uniformlyEllipticOn_cylAEven C) hB_big) (hKa.mono hB_tube)
    hb_meas hb_bdd hg_meas hg_bdd fun φ ↦
      C.weakDiv_evenReflect_lateral hR hy₀_last hB_big hu_cd1 hu_cd2 (hk_cont.continuousOn)
        hfw_cont_ge hpde_pos hneu (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
        φ.tsupport_subset
  exact ⟨hv_cd, fun y hy ↦ (hv_bdd1 y hy).trans (by norm_num), hres.1, hres.2⟩

/-- **Uniform right-cap `C^{1,1/2}` Schauder estimate on balls.**
Given `M_k ≥ 0`, `M_f ≥ 0`, and `R > 0`, there exists `B > 0` (independent of `x₀`, `k`, `f`, `R_s`,
`a`, `w`) such that whenever `R_s < a`, `x₀ 0 = a`, `ball (cylCrossProj x₀) R ⊆ Ω`, `R_s ≤ a - R`,
`k` is continuous with `‖k‖ ≤ M_k` on `closure (cylDomain Ω)`, `f` is continuous with `|f| ≤ M_f`
on `[0, 1]`, and `w` is a stationary cylindrical solution on `Ioo R_s a` that is `C¹` and
`[0, 1]`-valued on `closure (cylSlab Ω R_s a)` with `w = 1` on the right cap `axialCoord x = a`,
the shifted odd reflection `v x := oddReflect 0 a (fun z ↦ w z - 1) x + 1` is `C¹` with `|v| ≤ 2`
on `ball x₀ R`, agrees with `w` for `x 0 ≤ a`, and satisfies `‖∇ v‖ ≤ B` and
`HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall x₀ (R / 2))`. -/
theorem exists_rightCap_c1Half_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {M_k M_f R : ℝ}
    (hM_k : 0 ≤ M_k) (hM_f : 0 ≤ M_f) (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 2)))
      {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
      {f : ℝ → ℝ} {R_s a : ℝ} {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      R_s < a → x₀ 0 = a → ball (cylCrossProj x₀) R ⊆ Ω → R_s ≤ a - R →
      Continuous k → (∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k) →
      Continuous f → (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f) →
      (∀ x ∈ closure (cylSlab Ω R_s a), ContDiffAt ℝ 1 w x) →
      (∀ x ∈ closure (cylSlab Ω R_s a), w x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w x = 1) →
      IsStationaryCylSol Ω (Ioo R_s a) k f w →
      let v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
        fun x ↦ oddReflect (0 : Fin (d + 2)) a (fun z ↦ w z - 1) x + 1
      ContDiffOn ℝ 1 v (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, |v x| ≤ 2) ∧
      (∀ x ∈ ball x₀ R, x 0 ≤ a → v x = w x) ∧
      (∀ x ∈ closedBall x₀ (R / 2), ‖∇ v x‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall x₀ (R / 2)) := by
  obtain ⟨C₀, hC₀, hsch⟩ :=
    exists_c1Half_ball_of_weakDiv (d + 1) (lam := 1) (Lam := 1) (Ka := 0) (Mb := M_k) (R := R)
      one_pos hM_k hR
  refine ⟨C₀ * (1 + M_f), by positivity, fun x₀ {k f R_s a w} hRa hx₀_zero hcross hlo
      hk_cont hk_bdd hf_cont hf_bdd hw_cd1 hw_mem hw_cap hw_sol ↦ ?_⟩
  let i0 : Fin (d + 2) := 0
  let B := ball x₀ R
  let u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ w z - 1
  let v₀ := oddReflect i0 a u
  let v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦ v₀ x + 1
  let b_odd : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) := fun x ↦
    if x i0 ≤ a then k x else reflectCoordLinear i0 (k (reflectCoordAt i0 a x))
  let g_odd : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦
    if x i0 ≤ a then f (w x) else -f (w (reflectCoordAt i0 a x))
  have hB_sym : ∀ x ∈ B, reflectCoordAt i0 a x ∈ B :=
    fun x hx ↦ (reflectCoordAt_mem_ball_iff hx₀_zero).2 hx
  have hcross_B : ∀ x ∈ B, cylCrossProj x ∈ Ω := fun x hx ↦
    hcross (mem_ball.2 ((dist_cylCrossProj_le_dist x x₀).trans_lt (mem_ball.1 hx)))
  have hmem_cl_B : ∀ x ∈ B, x ∈ closure (cylDomain Ω) := fun x hx ↦ by
    rw [closure_cylDomain (Nat.succ_pos _)]
    exact subset_closure (hcross_B x hx)
  have hax_gt : ∀ x ∈ B, R_s < x i0 := fun x hx ↦ by
    have hd : |x i0 - a| < R := by
      have h1 := (abs_axialCoord_sub_le_dist x x₀).trans_lt (mem_ball.1 hx)
      simpa [axialCoord_def, hx₀_zero, i0] using h1
    rw [abs_lt] at hd; linarith
  have hmem_slab_le : ∀ x ∈ B, x i0 ≤ a → x ∈ closure (cylSlab Ω R_s a) := fun x hx hxle ↦ by
    rw [closure_cylSlab (Nat.succ_pos _) Ω hRa]
    have hax : axialCoord x = x i0 := by rw [axialCoord_def]; rfl
    exact ⟨hmem_cl_B x hx, hax ▸ (hax_gt x hx).le, hax ▸ hxle⟩
  have hmem_slab_lt : ∀ x ∈ B, x i0 < a → x ∈ cylSlab Ω R_s a := fun x hx hxlt ↦ by
    rw [cylSlab_def, cylSlice_def, cylDomain_def]
    have hax : axialCoord x = x i0 := by rw [axialCoord_def]; rfl
    exact ⟨⟨Nat.succ_pos _, hcross_B x hx⟩, hax ▸ ⟨hax_gt x hx, hxlt⟩⟩
  have hu_cd1 : ∀ x ∈ B, x i0 ≤ a → ContDiffAt ℝ 1 u x := fun x hx hxle ↦
    (hw_cd1 x (hmem_slab_le x hx hxle)).sub contDiffAt_const
  have hdir : ∀ x ∈ B, x i0 = a → u x = 0 := fun x hx hxa ↦ by
    have hax : axialCoord x = a := by rw [axialCoord_def]; exact hxa
    simp [u, hw_cap x (hmem_cl_B x hx) hax]
  obtain ⟨hv₀_cd, -, -⟩ := contDiffOn_oddReflect isOpen_ball hB_sym hu_cd1 hdir
  have hv₀_bdd : ∀ x ∈ B, |v₀ x| ≤ 1 := fun x hx ↦ by
    by_cases hxle : x i0 ≤ a
    · dsimp only [v₀]; rw [oddReflect_of_le hxle]
      have hm := hw_mem x (hmem_slab_le x hx hxle)
      exact abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · push Not at hxle
      dsimp only [v₀]; rw [oddReflect_of_gt hxle, abs_neg]
      have hRx : reflectCoordAt i0 a x ∈ B := hB_sym x hx
      have hRxle : (reflectCoordAt i0 a x) i0 ≤ a := by rw [reflectCoordAt_apply_self]; linarith
      have hm := hw_mem _ (hmem_slab_le _ hRx hRxle)
      exact abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hs_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin (d + 2)) | x i0 ≤ a} :=
    measurableSet_le
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.measurable
      measurable_const
  have hb_meas : AEStronglyMeasurable b_odd (volume.restrict B) := by
    refine aestronglyMeasurable_ite (s := {x | x i0 ≤ a}) hs_meas ?_ ?_
    · exact hk_cont.aestronglyMeasurable
    · exact ((reflectCoordLinear i0).continuous.comp
        (hk_cont.comp (contDiff_reflectCoordAt i0 a).continuous)).aestronglyMeasurable
  have hb_bdd : ∀ x ∈ B, ‖b_odd x‖ ≤ M_k := fun x hx ↦ by
    dsimp only [b_odd]
    by_cases hxle : x i0 ≤ a
    · simp only [hxle, ↓reduceIte]; exact hk_bdd x (hmem_cl_B x hx)
    · simp only [hxle, ↓reduceIte, LinearIsometryEquiv.norm_map]
      exact hk_bdd _ (hmem_cl_B _ (hB_sym x hx))
  have hfw_cont_le : ContinuousOn (f ∘ w) (B ∩ {x | x i0 ≤ a}) :=
    hf_cont.comp_continuousOn fun x hx ↦
      (hw_cd1 x (hmem_slab_le x hx.1 hx.2)).continuousAt.continuousWithinAt
  have hg_meas : AEStronglyMeasurable g_odd (volume.restrict B) := by
    refine aestronglyMeasurable_ite (s := {x | x i0 ≤ a}) hs_meas ?_ ?_
    · exact hfw_cont_le.aestronglyMeasurable (isOpen_ball.measurableSet.inter hs_meas)
    · have hmaps : MapsTo (reflectCoordAt i0 a)
          (B ∩ {x | x i0 ≤ a}ᶜ) (B ∩ {x | x i0 ≤ a}) := fun x hx ↦
        ⟨hB_sym x hx.1, by
          change (reflectCoordAt i0 a x) i0 ≤ a
          rw [reflectCoordAt_apply_self]
          have hgt : a < x i0 := not_le.1 hx.2
          linarith⟩
      exact (hfw_cont_le.comp (contDiff_reflectCoordAt i0 a).continuous.continuousOn
        hmaps).neg.aestronglyMeasurable (isOpen_ball.measurableSet.inter hs_meas.compl)
  have hg_bdd : ∀ x ∈ B, |g_odd x| ≤ M_f := fun x hx ↦ by
    dsimp only [g_odd]
    by_cases hxle : x i0 ≤ a
    · simp only [hxle, ↓reduceIte]; exact hf_bdd _ (hw_mem x (hmem_slab_le x hx hxle))
    · simp only [hxle, ↓reduceIte, abs_neg]
      have hRx : reflectCoordAt i0 a x ∈ B := hB_sym x hx
      have hRxle : (reflectCoordAt i0 a x) i0 ≤ a := by rw [reflectCoordAt_apply_self]; linarith
      exact hf_bdd _ (hw_mem _ (hmem_slab_le _ hRx hRxle))
  obtain ⟨hw_cd2_slab, -, hpde_slab, -⟩ := isStationaryCylSol_iff.1 hw_sol
  have hu_cd2 : ContDiffOn ℝ 2 u (B ∩ {x | x i0 < a}) := fun x hx ↦
    ((hw_cd2_slab x ((cylSlab_def (n := d + 2) Ω R_s a) ▸ hmem_slab_lt x hx.1 hx.2)).sub
      contDiffAt_const).contDiffWithinAt
  have hpde_lt : ∀ x ∈ B ∩ {x | x i0 < a}, stationaryDriftOp k u x = (f ∘ w) x := fun x hx ↦ by
    have hmem_x : x ∈ cylSlice Ω (Ioo R_s a) :=
      (cylSlab_def (n := d + 2) Ω R_s a) ▸ hmem_slab_lt x hx.1 hx.2
    rw [stationaryDriftOp_sub_const (hw_cd2_slab x hmem_x) 1]
    exact hpde_slab x hmem_x
  have h1_ell : UniformlyEllipticOn B
      (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)) 1 1 :=
    uniformlyEllipticOn_mono (uniformlyEllipticOn_const_one_one (n := Fin (d + 2)) (Ω := univ))
      (subset_univ _)
  have h1_hol : HolderOnWith 0 (1 / 2)
      (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦
        matrixBilinearForm (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)) B :=
    fun _ _ _ _ ↦ by simp
  have hres := hsch x₀ (u := v₀) (a := fun _ ↦ 1) (b := b_odd) (g := g_odd) (Mu := 1) (Mg := M_f)
    zero_le_one hM_f hv₀_cd hv₀_bdd h1_ell h1_hol hb_meas hb_bdd hg_meas hg_bdd fun φ ↦
      weakDiv_oddReflect_rightCap hR hx₀_zero hu_cd1 hu_cd2 hk_cont.continuousOn hfw_cont_le
        hpde_lt hdir (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
  have hgrad_eq : ∇ v = ∇ v₀ := by
    ext x j; simp only [v, gradient, fderiv_add_const]
  refine ⟨hv₀_cd.add contDiffOn_const, fun x hx ↦ ?_, fun x _ hxle ↦ ?_,
    by rw [hgrad_eq]; exact hres.1, by rw [hgrad_eq]; exact hres.2⟩
  · have h1 := hv₀_bdd x hx
    exact (abs_add_le (v₀ x) 1).trans (by rw [abs_one]; linarith)
  · change oddReflect i0 a (fun z ↦ w z - 1) x + 1 = w x
    rw [oddReflect_of_le hxle]; ring

private lemma aestronglyMeasurable_corner_drift {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 2))}
    {R a : ℝ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {b0 : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hB_sub : ball y₀ R ⊆ U)
    (hB_R0 : ∀ y ∈ ball y₀ R, reflectCoordAt (0 : Fin (d + 2)) a y ∈ ball y₀ R)
    (hB_Rl : ∀ y ∈ ball y₀ R, reflectCoordLinear (Fin.last (d + 1)) y ∈ ball y₀ R)
    (hb0_cont : ContinuousOn b0 U) :
    let i0 : Fin (d + 2) := 0
    let il : Fin (d + 2) := Fin.last (d + 1)
    let R0 := reflectCoordAt i0 a
    let Rl := reflectCoordLinear il
    AEStronglyMeasurable (fun y ↦
      if y i0 ≤ a then if 0 ≤ y il then b0 y else Rl (b0 (Rl y))
      else if 0 ≤ y il then reflectCoordLinear i0 (b0 (R0 y))
      else reflectCoordLinear i0 (Rl (b0 (Rl (R0 y))))) (volume.restrict (ball y₀ R)) := by
  intro i0 il R0 Rl
  have hs0 : MeasurableSet {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 ≤ a} :=
    measurableSet_le
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.measurable
      measurable_const
  have hsl : MeasurableSet {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y il} :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.measurable
  refine aestronglyMeasurable_ite (s := {y | y i0 ≤ a}) hs0 ?_ ?_
  · refine aestronglyMeasurable_ite (s := {y | 0 ≤ y il}) hsl ?_ ?_
    · exact (hb0_cont.mono ((inter_subset_left.trans inter_subset_left).trans
        hB_sub)).aestronglyMeasurable ((isOpen_ball.measurableSet.inter hs0).inter hsl)
    · have hm : MapsTo Rl ((ball y₀ R ∩ {y | y i0 ≤ a}) ∩ {y | 0 ≤ y il}ᶜ) U :=
        fun y hy ↦ hB_sub (hB_Rl y hy.1.1)
      exact (Rl.continuous.comp_continuousOn
        (hb0_cont.comp Rl.continuous.continuousOn hm)).aestronglyMeasurable
        ((isOpen_ball.measurableSet.inter hs0).inter hsl.compl)
  · refine aestronglyMeasurable_ite (s := {y | 0 ≤ y il}) hsl ?_ ?_
    · have hm : MapsTo R0 ((ball y₀ R ∩ {y | y i0 ≤ a}ᶜ) ∩ {y | 0 ≤ y il}) U :=
        fun y hy ↦ hB_sub (hB_R0 y hy.1.1)
      exact ((reflectCoordLinear i0).continuous.comp_continuousOn
        (hb0_cont.comp (contDiff_reflectCoordAt i0 a).continuous.continuousOn
          hm)).aestronglyMeasurable ((isOpen_ball.measurableSet.inter hs0.compl).inter hsl)
    · have hm : MapsTo (fun y ↦ Rl (R0 y))
          ((ball y₀ R ∩ {y | y i0 ≤ a}ᶜ) ∩ {y | 0 ≤ y il}ᶜ) U :=
        fun y hy ↦ hB_sub (hB_Rl _ (hB_R0 y hy.1.1))
      exact ((reflectCoordLinear i0).continuous.comp_continuousOn
        (Rl.continuous.comp_continuousOn (hb0_cont.comp
          (Rl.continuous.comp (contDiff_reflectCoordAt i0 a).continuous).continuousOn
          hm))).aestronglyMeasurable ((isOpen_ball.measurableSet.inter hs0.compl).inter hsl.compl)

private lemma aestronglyMeasurable_corner_density {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 2))}
    {R a : ℝ} {g0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hB_R0 : ∀ y ∈ ball y₀ R, reflectCoordAt (0 : Fin (d + 2)) a y ∈ ball y₀ R)
    (hB_Rl : ∀ y ∈ ball y₀ R, reflectCoordLinear (Fin.last (d + 1)) y ∈ ball y₀ R)
    (hg0_cont : ContinuousOn g0
      (ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y 0 ≤ a ∧ 0 ≤ y (Fin.last (d + 1))})) :
    let i0 : Fin (d + 2) := 0
    let il : Fin (d + 2) := Fin.last (d + 1)
    let R0 := reflectCoordAt i0 a
    let Rl := reflectCoordLinear il
    AEStronglyMeasurable (fun y ↦
      if y i0 ≤ a then if 0 ≤ y il then g0 y else g0 (Rl y)
      else if 0 ≤ y il then -g0 (R0 y) else -g0 (Rl (R0 y))) (volume.restrict (ball y₀ R)) := by
  intro i0 il R0 Rl
  have hne : i0 ≠ il := by intro h; have := congrArg Fin.val h; simp [i0, il, Fin.val_last] at this
  have hs0 : MeasurableSet {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 ≤ a} :=
    measurableSet_le
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.measurable
      measurable_const
  have hsl : MeasurableSet {y : EuclideanSpace ℝ (Fin (d + 2)) | 0 ≤ y il} :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous.measurable
  let Q1_cl := ball y₀ R ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 ≤ a ∧ 0 ≤ y il}
  refine aestronglyMeasurable_ite (s := {y | y i0 ≤ a}) hs0 ?_ ?_
  · refine aestronglyMeasurable_ite (s := {y | 0 ≤ y il}) hsl ?_ ?_
    · have hsub : (ball y₀ R ∩ {y | y i0 ≤ a}) ∩ {y | 0 ≤ y il} ⊆ Q1_cl := fun y hy ↦
        ⟨hy.1.1, hy.1.2, hy.2⟩
      exact (hg0_cont.mono hsub).aestronglyMeasurable
        ((isOpen_ball.measurableSet.inter hs0).inter hsl)
    · have hm : MapsTo Rl ((ball y₀ R ∩ {y | y i0 ≤ a}) ∩ {y | 0 ≤ y il}ᶜ) Q1_cl := fun y hy ↦
        ⟨hB_Rl y hy.1.1, by rw [reflectCoordLinear_apply_of_ne hne]; exact hy.1.2,
          by dsimp only [Rl]; rw [reflectCoordLinear_apply_self]
             have hlt : y il < 0 := not_le.1 hy.2; linarith⟩
      exact (hg0_cont.comp Rl.continuous.continuousOn hm).aestronglyMeasurable
        ((isOpen_ball.measurableSet.inter hs0).inter hsl.compl)
  · refine aestronglyMeasurable_ite (s := {y | 0 ≤ y il}) hsl ?_ ?_
    · have hm : MapsTo R0 ((ball y₀ R ∩ {y | y i0 ≤ a}ᶜ) ∩ {y | 0 ≤ y il}) Q1_cl := fun y hy ↦
        ⟨hB_R0 y hy.1.1, by dsimp only [R0]; rw [reflectCoordAt_apply_self]
                            have hgt : a < y i0 := not_le.1 hy.1.2; linarith,
          by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hy.2⟩
      exact (hg0_cont.comp (contDiff_reflectCoordAt i0 a).continuous.continuousOn
        hm).neg.aestronglyMeasurable ((isOpen_ball.measurableSet.inter hs0.compl).inter hsl)
    · have hm : MapsTo (fun y ↦ Rl (R0 y))
          ((ball y₀ R ∩ {y | y i0 ≤ a}ᶜ) ∩ {y | 0 ≤ y il}ᶜ) Q1_cl := fun y hy ↦
        ⟨hB_Rl _ (hB_R0 y hy.1.1),
          by rw [reflectCoordLinear_apply_of_ne hne]; dsimp only [R0]
             rw [reflectCoordAt_apply_self]
             have hgt : a < y i0 := not_le.1 hy.1.2; linarith,
          by dsimp only [Rl, R0]
             rw [reflectCoordLinear_apply_self, reflectCoordAt_apply_of_ne hne.symm]
             have hlt : y il < 0 := not_le.1 hy.2; linarith⟩
      exact (hg0_cont.comp
        (Rl.continuous.comp (contDiff_reflectCoordAt i0 a).continuous).continuousOn
        hm).neg.aestronglyMeasurable ((isOpen_ball.measurableSet.inter hs0.compl).inter hsl.compl)

private lemma abs_cornerReflect_le_of_quadrant {d : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin (d + 2))} {R a M : ℝ}
    {h : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hB_R0 : ∀ y ∈ ball y₀ R, reflectCoordAt (0 : Fin (d + 2)) a y ∈ ball y₀ R)
    (hB_Rl : ∀ y ∈ ball y₀ R, reflectCoordLinear (Fin.last (d + 1)) y ∈ ball y₀ R)
    (hh : ∀ z ∈ ball y₀ R, z 0 ≤ a → 0 ≤ z (Fin.last (d + 1)) → |h z| ≤ M) :
    ∀ y ∈ ball y₀ R, |cornerReflect a h y| ≤ M := fun y hy ↦ by
  let i0 : Fin (d + 2) := 0
  let il : Fin (d + 2) := Fin.last (d + 1)
  have hne : i0 ≠ il := by intro h; have := congrArg Fin.val h; simp [i0, il, Fin.val_last] at this
  let R0 := reflectCoordAt i0 a
  let Rl := reflectCoordLinear il
  rw [cornerReflect_apply]
  by_cases h0 : y i0 ≤ a
  · rw [oddReflect_of_le h0]
    by_cases hl : 0 ≤ y il
    · rw [evenReflect_of_ge hl]; exact hh y hy h0 hl
    · rw [evenReflect_of_lt (not_le.1 hl), reflectCoordAt_zero]
      have hyl : 0 ≤ (Rl y) il := by
        dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith
      have hy0 : (Rl y) i0 ≤ a := by rw [reflectCoordLinear_apply_of_ne hne]; exact h0
      exact hh (Rl y) (hB_Rl y hy) hy0 hyl
  · rw [oddReflect_of_gt (not_le.1 h0), abs_neg]
    have hy0_R0 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
    by_cases hl : 0 ≤ (R0 y) il
    · rw [evenReflect_of_ge hl]; exact hh (R0 y) (hB_R0 y hy) hy0_R0 hl
    · rw [evenReflect_of_lt (not_le.1 hl), reflectCoordAt_zero]
      have hy0 : (Rl (R0 y)) i0 ≤ a := by rw [reflectCoordLinear_apply_of_ne hne]; exact hy0_R0
      have hyl : 0 ≤ (Rl (R0 y)) il := by
        dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith
      exact hh (Rl (R0 y)) (hB_Rl _ (hB_R0 y hy)) hy0 hyl

private lemma norm_corner_drift_le {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 2))} {R a M : ℝ}
    {b0 : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hB_R0 : ∀ y ∈ ball y₀ R, reflectCoordAt (0 : Fin (d + 2)) a y ∈ ball y₀ R)
    (hB_Rl : ∀ y ∈ ball y₀ R, reflectCoordLinear (Fin.last (d + 1)) y ∈ ball y₀ R)
    (hb : ∀ z ∈ ball y₀ R, z 0 ≤ a → 0 ≤ z (Fin.last (d + 1)) → ‖b0 z‖ ≤ M) :
    let i0 : Fin (d + 2) := 0
    let il : Fin (d + 2) := Fin.last (d + 1)
    let R0 := reflectCoordAt i0 a
    let Rl := reflectCoordLinear il
    ∀ y ∈ ball y₀ R, ‖if y i0 ≤ a then if 0 ≤ y il then b0 y else Rl (b0 (Rl y))
      else if 0 ≤ y il then reflectCoordLinear i0 (b0 (R0 y))
      else reflectCoordLinear i0 (Rl (b0 (Rl (R0 y))))‖ ≤ M := by
  intro i0 il R0 Rl y hy
  have hne : i0 ≠ il := by intro h; have := congrArg Fin.val h; simp [i0, il, Fin.val_last] at this
  split_ifs with h0 hl hl
  · exact hb y hy h0 hl
  · rw [LinearIsometryEquiv.norm_map]
    exact hb (Rl y) (hB_Rl y hy) (by rw [reflectCoordLinear_apply_of_ne hne]; exact h0)
      (by dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith)
  · rw [LinearIsometryEquiv.norm_map]
    exact hb (R0 y) (hB_R0 y hy) (by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith)
      (by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hl)
  · rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact hb (Rl (R0 y)) (hB_Rl _ (hB_R0 y hy))
      (by rw [reflectCoordLinear_apply_of_ne hne]; dsimp only [R0]
          rw [reflectCoordAt_apply_self]; linarith)
      (by dsimp only [Rl, R0]
          rw [reflectCoordLinear_apply_self, reflectCoordAt_apply_of_ne hne.symm]; linarith)

private lemma abs_corner_density_le {d : ℕ} {y₀ : EuclideanSpace ℝ (Fin (d + 2))} {R a M : ℝ}
    {g0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hB_R0 : ∀ y ∈ ball y₀ R, reflectCoordAt (0 : Fin (d + 2)) a y ∈ ball y₀ R)
    (hB_Rl : ∀ y ∈ ball y₀ R, reflectCoordLinear (Fin.last (d + 1)) y ∈ ball y₀ R)
    (hg : ∀ z ∈ ball y₀ R, z 0 ≤ a → 0 ≤ z (Fin.last (d + 1)) → |g0 z| ≤ M) :
    let i0 : Fin (d + 2) := 0
    let il : Fin (d + 2) := Fin.last (d + 1)
    let R0 := reflectCoordAt i0 a
    let Rl := reflectCoordLinear il
    ∀ y ∈ ball y₀ R, |if y i0 ≤ a then if 0 ≤ y il then g0 y else g0 (Rl y)
      else if 0 ≤ y il then -g0 (R0 y) else -g0 (Rl (R0 y))| ≤ M := by
  intro i0 il R0 Rl y hy
  have hne : i0 ≠ il := by intro h; have := congrArg Fin.val h; simp [i0, il, Fin.val_last] at this
  split_ifs with h0 hl hl
  · exact hg y hy h0 hl
  · exact hg (Rl y) (hB_Rl y hy) (by rw [reflectCoordLinear_apply_of_ne hne]; exact h0)
      (by dsimp only [Rl]; rw [reflectCoordLinear_apply_self]; linarith)
  · rw [abs_neg]
    exact hg (R0 y) (hB_R0 y hy) (by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith)
      (by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hl)
  · rw [abs_neg]
    exact hg (Rl (R0 y)) (hB_Rl _ (hB_R0 y hy))
      (by rw [reflectCoordLinear_apply_of_ne hne]; dsimp only [R0]
          rw [reflectCoordAt_apply_self]; linarith)
      (by dsimp only [Rl, R0]
          rw [reflectCoordLinear_apply_self, reflectCoordAt_apply_of_ne hne.symm]; linarith)

/-- **Uniform lateral-cap corner `C^{1,1/2}` Schauder estimate on Fermi balls.**
Given a cross-sectional Fermi chart `C : CrossFermiChart Ω q`, `M_k ≥ 0`, `M_f ≥ 0`, and `R > 0`,
there exists `B > 0` (independent of `y₀`, `k`, `f`, `R_s`, `a`, `w`) such that whenever `R_s < a`,
`y₀ 0 = a`, `y₀ (Fin.last (d + 1)) = 0`, `ball y₀ R ⊆ C.cylTube`, `R_s ≤ a - R`, `k` is continuous
with `‖k‖ ≤ M_k` on `closure (cylDomain Ω)`, `f` is continuous with `|f| ≤ M_f` on `[0, 1]`, and
`w` is a stationary cylindrical solution on `Ioo R_s a` that is `C¹` and `[0, 1]`-valued on
`closure (cylSlab Ω R_s a)` with `w = 1` on the right cap `axialCoord x = a`, the shifted corner
reflection `v y := cornerReflect a ((fun z ↦ w z - 1) ∘ C.cylΦ) y + 1` is `C¹` with `|v| ≤ 2` on
`ball y₀ R`, agrees with `w ∘ C.cylΦ` in the physical quadrant `y 0 ≤ a` and
`0 ≤ y (Fin.last (d + 1))`, and satisfies `‖∇ v‖ ≤ B` and
`HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ (R / 2))`. -/
theorem exists_corner_c1Half_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {q : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω q) {M_k M_f R : ℝ} (hM_k : 0 ≤ M_k) (hM_f : 0 ≤ M_f) (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (y₀ : EuclideanSpace ℝ (Fin (d + 2)))
      {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
      {f : ℝ → ℝ} {R_s a : ℝ} {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
      R_s < a → y₀ 0 = a → y₀ (Fin.last (d + 1)) = 0 → ball y₀ R ⊆ cylTube C → R_s ≤ a - R →
      Continuous k → (∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k) →
      Continuous f → (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f) →
      (∀ x ∈ closure (cylSlab Ω R_s a), ContDiffAt ℝ 1 w x) →
      (∀ x ∈ closure (cylSlab Ω R_s a), w x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w x = 1) →
      IsStationaryCylSol Ω (Ioo R_s a) k f w →
      let v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
        fun y ↦ cornerReflect a ((fun z ↦ w z - 1) ∘ cylΦ C) y + 1
      ContDiffOn ℝ 1 v (ball y₀ R) ∧
      (∀ y ∈ ball y₀ R, |v y| ≤ 2) ∧
      (∀ y ∈ ball y₀ R, y 0 ≤ a → 0 ≤ y (Fin.last (d + 1)) → v y = w (cylΦ C y)) ∧
      (∀ y ∈ closedBall y₀ (R / 2), ‖∇ v y‖ ≤ B) ∧
      HolderOnWith B.toNNReal (1 / 2) (∇ v) (closedBall y₀ (R / 2)) := by
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_cylAEven C
  let Mb : ℝ := 2 ^ (d + 2) * 2 * M_k
  let Mg : ℝ := 2 ^ (d + 2) * M_f
  obtain ⟨C₀, hC₀, hsch⟩ :=
    exists_c1Half_ball_of_weakDiv (d + 1) (lam := 1 / 8) (Lam := 2 ^ (d + 2) * 4)
      (Ka := Ka) (Mb := Mb) (R := R) (by norm_num) (by positivity) hR
  refine ⟨C₀ * (1 + Mg), by positivity, fun y₀ {k f R_s a w} hRa hy₀_zero hy₀_last hB_tube hlo
      hk_cont hk_bdd hf_cont hf_bdd hw_cd1 hw_mem hw_cap hw_sol ↦ ?_⟩
  let i0 : Fin (d + 2) := 0
  let il : Fin (d + 2) := Fin.last (d + 1)
  let B := ball y₀ R
  let R0 := reflectCoordAt i0 a
  let Rl := reflectCoordLinear il
  let u : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ w z - 1
  let v₀ := cornerReflect a (u ∘ cylΦ C)
  let v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦ v₀ y + 1
  let b0 := pullbackDrift (cylΦ C) k
  let g0 := pullbackDensity (cylΦ C) (f ∘ w)
  let b_cor : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) := fun y ↦
    if y i0 ≤ a then
      if 0 ≤ y il then b0 y else Rl (b0 (Rl y))
    else
      if 0 ≤ y il then reflectCoordLinear i0 (b0 (R0 y))
      else reflectCoordLinear i0 (Rl (b0 (Rl (R0 y))))
  let g_cor : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun y ↦
    if y i0 ≤ a then
      if 0 ≤ y il then g0 y else g0 (Rl y)
    else
      if 0 ≤ y il then -g0 (R0 y) else -g0 (Rl (R0 y))
  have hB_big : B ⊆ cylTubeBig C := hB_tube.trans (cylTube_subset_cylTubeBig C)
  have hB_R0 : ∀ y ∈ B, R0 y ∈ B := fun y hy ↦ (reflectCoordAt_mem_ball_iff hy₀_zero).2 hy
  have hB_Rl : ∀ y ∈ B, Rl y ∈ B := fun y hy ↦ by
    rw [← reflectCoordAt_zero]; exact (reflectCoordAt_mem_ball_iff hy₀_last).2 hy
  have hy0_gt : ∀ y ∈ B, R_s < y i0 := fun y hy ↦ by
    have hd : |y i0 - a| < R := by
      have h1 := (abs_axialCoord_sub_le_dist y y₀).trans_lt (mem_ball.1 hy)
      simpa [axialCoord_def, hy₀_zero, i0] using h1
    rw [abs_lt] at hd; linarith
  let Q1_cl := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 ≤ a ∧ 0 ≤ y il}
  let Q1 := B ∩ {y : EuclideanSpace ℝ (Fin (d + 2)) | y i0 < a ∧ 0 < y il}
  have hmem_slab_cl : ∀ y ∈ B, y i0 ≤ a → 0 ≤ y il → cylΦ C y ∈ closure (cylSlab Ω R_s a) :=
    fun y hy hy0 hyl ↦ by
      rw [closure_cylSlab (Nat.succ_pos _) Ω hRa, closure_cylDomain (Nat.succ_pos _)]
      have hy'_ball : cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
        (mem_cylTubeBig_iff C).1 (hB_big hy)
      have hy'_ge : 0 ≤ cylCrossProj y (Fin.last d) := by
        rw [cylCrossProj_apply (Nat.succ_pos _)]
        have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = il :=
          Fin.ext (by simp [il, Fin.val_last])
        rwa [heq]
      have hax : axialCoord (cylΦ C y) = y i0 := by
        rw [axialCoord_cylΦ C, axialCoord_def]; simp [i0]
      exact ⟨by rw [Set.mem_preimage, cylCrossProj_cylΦ C]
                exact (C.hmem_closure _ hy'_ball).2 hy'_ge,
        hax ▸ (hy0_gt y hy).le, hax ▸ hy0⟩
  have hmem_slab_open : ∀ y ∈ Q1, cylΦ C y ∈ cylSlab Ω R_s a := fun y hy ↦ by
    rw [cylSlab_def, cylSlice_def, cylDomain_def]
    have hy'_ball : cylCrossProj y ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * C.r) :=
      (mem_cylTubeBig_iff C).1 (hB_big hy.1)
    have hy'_pos : 0 < cylCrossProj y (Fin.last d) := by
      rw [cylCrossProj_apply (Nat.succ_pos _)]
      have heq : (⟨(Fin.last d).1 + 1, by omega⟩ : Fin (d + 2)) = il :=
        Fin.ext (by simp [il, Fin.val_last])
      rw [heq]; exact hy.2.2
    have hax : axialCoord (cylΦ C y) = y i0 := by
      rw [axialCoord_cylΦ C, axialCoord_def]; simp [i0]
    exact ⟨⟨Nat.succ_pos _,
      by rw [cylCrossProj_cylΦ C]; exact (C.hmem_Ω _ hy'_ball).2 hy'_pos⟩,
      hax ▸ ⟨hy0_gt y hy.1, hy.2.1⟩⟩
  have hu_cd1 : ∀ y ∈ B, y i0 ≤ a → 0 ≤ y il → ContDiffAt ℝ 1 (u ∘ cylΦ C) y :=
    fun y hy hy0 hyl ↦
      ((hw_cd1 _ (hmem_slab_cl y hy hy0 hyl)).sub contDiffAt_const).comp y
        (((contDiffOn_cylΦ C).of_le one_le_two).contDiffAt
          ((isOpen_cylTubeBig C).mem_nhds (hB_big hy)))
  have hdir : ∀ y ∈ B, y i0 = a → 0 ≤ y il → (u ∘ cylΦ C) y = 0 := fun y hy hy0 hyl ↦ by
    have hcl : cylΦ C y ∈ closure (cylDomain Ω) := by
      have hm := hmem_slab_cl y hy hy0.le hyl
      rw [closure_cylSlab (Nat.succ_pos _) Ω hRa] at hm; exact hm.1
    have hax : axialCoord (cylΦ C y) = a := by
      rw [axialCoord_cylΦ C, axialCoord_def]; simpa [i0] using hy0
    simp [u, hw_cap _ hcl hax]
  have hneu : ∀ y ∈ B, y i0 ≤ a → y il = 0 → (∇ (u ∘ cylΦ C) y) il = 0 := fun y hy hy0 hyl ↦
    fermi_neumann_zero C hRa hw_cd1 hw_sol 1 (hB_big hy) hyl (hy0_gt y hy) hy0
  obtain ⟨hv₀_cd, -, -, -, -⟩ :=
    contDiffOn_cornerReflect isOpen_ball hB_Rl hB_R0 hu_cd1 hdir hneu
  have hv₀_bdd : ∀ y ∈ B, |v₀ y| ≤ 1 :=
    abs_cornerReflect_le_of_quadrant hB_R0 hB_Rl fun z hz hz0 hzl ↦ by
      have hm := hw_mem _ (hmem_slab_cl z hz hz0 hzl)
      dsimp only [Function.comp_apply, u]
      exact abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hb_meas : AEStronglyMeasurable b_cor (volume.restrict B) :=
    aestronglyMeasurable_corner_drift hB_big hB_R0 hB_Rl (continuousOn_pullbackDrift_cylΦ C hk_cont)
  have hb_bdd : ∀ y ∈ B, ‖b_cor y‖ ≤ Mb :=
    norm_corner_drift_le hB_R0 hB_Rl fun z hz hz0 hzl ↦ by
      have hm := hmem_slab_cl z hz hz0 hzl
      rw [closure_cylSlab (Nat.succ_pos _) Ω hRa] at hm
      exact norm_pullbackDrift_cylΦ_le C (hB_big hz) (hk_bdd _ hm.1)
  have hfw_cont_cl : ContinuousOn (f ∘ w) (cylΦ C '' Q1_cl) := by
    refine hf_cont.comp_continuousOn fun x hx ↦ ?_
    rcases hx with ⟨y, ⟨hyB, hy0, hyl⟩, rfl⟩
    exact (hw_cd1 _ (hmem_slab_cl y hyB hy0 hyl)).continuousAt.continuousWithinAt
  have hg0_cont : ContinuousOn g0 Q1_cl :=
    continuousOn_pullbackDensity_cylΦ C (inter_subset_left.trans hB_big) hfw_cont_cl
  have hg_meas : AEStronglyMeasurable g_cor (volume.restrict B) :=
    aestronglyMeasurable_corner_density hB_R0 hB_Rl hg0_cont
  have hg_bdd : ∀ y ∈ B, |g_cor y| ≤ Mg :=
    abs_corner_density_le hB_R0 hB_Rl fun z hz hz0 hzl ↦
      abs_pullbackDensity_cylΦ_le C (hB_big hz) (hf_bdd _ (hw_mem _ (hmem_slab_cl z hz hz0 hzl)))
  obtain ⟨hw_cd2_slab, -, hpde_slab, -⟩ := isStationaryCylSol_iff.1 hw_sol
  have hu_cd2 : ContDiffOn ℝ 2 u (cylΦ C '' Q1) := fun x hx ↦ by
    rcases hx with ⟨y, hy, rfl⟩
    have hmem_y : cylΦ C y ∈ cylSlice Ω (Ioo R_s a) :=
      (cylSlab_def (n := d + 2) Ω R_s a) ▸ hmem_slab_open y hy
    exact ((hw_cd2_slab _ hmem_y).sub contDiffAt_const).contDiffWithinAt
  have hpde_q1 : ∀ x ∈ cylΦ C '' Q1, stationaryDriftOp k u x = (f ∘ w) x := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem_y : cylΦ C y ∈ cylSlice Ω (Ioo R_s a) :=
      (cylSlab_def (n := d + 2) Ω R_s a) ▸ hmem_slab_open y hy
    rw [stationaryDriftOp_sub_const (hw_cd2_slab _ hmem_y) 1]
    exact hpde_slab _ hmem_y
  have hres := hsch y₀ (u := v₀) (a := cylAEven C) (b := b_cor) (g := g_cor) (Mu := 1) (Mg := Mg)
    zero_le_one (by positivity) hv₀_cd hv₀_bdd
    (uniformlyEllipticOn_mono (uniformlyEllipticOn_cylAEven C) hB_big) (hKa.mono hB_tube)
    hb_meas hb_bdd hg_meas hg_bdd fun φ ↦
      CrossFermiChart.weakDiv_cornerReflect C hR hy₀_zero hy₀_last hB_big hu_cd1 hu_cd2
        hk_cont.continuousOn hfw_cont_cl hpde_q1 hdir hneu (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport φ.tsupport_subset
  have hgrad_eq : ∇ v = ∇ v₀ := by
    ext y j; simp only [v, gradient, fderiv_add_const]
  refine ⟨hv₀_cd.add contDiffOn_const, fun y hy ↦ ?_, fun y _ hy0 hyl ↦ ?_,
    by rw [hgrad_eq]; exact hres.1, by rw [hgrad_eq]; exact hres.2⟩
  · have h1 := hv₀_bdd y hy
    exact (abs_add_le (v₀ y) 1).trans (by rw [abs_one]; linarith)
  · dsimp only [v, v₀]
    rw [cornerReflect_apply, oddReflect_of_le hy0, evenReflect_of_ge hyl, Function.comp_apply]
    ring

end

end PDE.LocalSchauder
