/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannChart

import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryMetric
import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryPullback
import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryStraighten
import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldHolder
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCampanato
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceMoser
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Global `C^{1,α}` Regularity and Gluing for Weak Neumann `p`-Laplace Eigenfunctions

This module proves global `C^{1,α}` regularity for weak Neumann `p`-Laplace eigenfunctions
(`1 < p`) on compact connected smooth Riemannian manifolds with (possibly empty) smooth boundary:

1. Shared Euclidean Moser--Campanato and Lipschitz-to-Hölder bridges.
2. Local `C^{1,α}` regularity in interior charts (`NeumannChart`) and straightened boundary charts
   (`BoundaryStraighten`, `BoundaryMetric`, `BoundaryPullback`).
3. Global gluing of local `C^1` representatives into a single global `C^{1,α}` eigenpair
   `(v, mgradient v)` with global Riemannian-distance Hölder bounds (`ManifoldHolder`).

## Main declarations

* `TauCeti.Manifold.exists_lip_of_contDiffOn_one_closedBall`
* `TauCeti.Manifold.exists_holderOnWith_of_lip_ball`
* `TauCeti.Manifold.aesm_of_lip_ball`
* `TauCeti.Manifold.weakMetricPLaplace_of_W1p_ae_eq`
* `TauCeti.Manifold.exists_c1alpha_of_weakMetricPLaplace_eigen`
* `TauCeti.Manifold.chartCovec_injective`
* `TauCeti.Manifold.exists_global_c1alpha_eigenpair`
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-! ### 1. Shared Euclidean Moser--Campanato and Hölder Bridges -/

section EuclideanHelpers

/-- Every `C¹` map on `ball x₀ R` has a uniform `fderiv` and Lipschitz bound on any strictly
smaller ball `ball x₀ r` (`0 < r < R`). -/
theorem exists_lip_of_contDiffOn_one_closedBall {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ} (_hr : 0 < r) (hrR : r < R)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hf : ContDiffOn ℝ 1 f (ball x₀ R)) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ L) ∧
      (∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f x - f y‖ ≤ L * ‖x - y‖) := by
  have hsub : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball hrR
  have hdf_cont : ContinuousOn (fderiv ℝ f) (closedBall x₀ r) :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hdf_cont
  let L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have hdb : ∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ L := fun x hx ↦
    (hL₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  refine ⟨L, hL, hdb, fun x hx y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ ball x₀ r, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.differentiableOn one_ne_zero z (ball_subset_ball hrR.le hz)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz))
  exact (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le hdiff hdb hy hx

/-- Every Lipschitz map on `ball x₀ R` is `β`-Hölder on `ball x₀ R` for any `β ≤ 1`. -/
theorem exists_holderOnWith_of_lip_ball {n : ℕ}
    {F : Type*} [NormedAddCommGroup F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hLip : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {β : ℝ≥0} (hβ : β ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K β f (ball x₀ R) := by
  have h2R : 0 ≤ 2 * R := by linarith
  have hM : 0 ≤ L * (2 * R) ^ (1 - (β : ℝ)) := mul_nonneg hL (Real.rpow_nonneg h2R _)
  refine ⟨Real.toNNReal (L * (2 * R) ^ (1 - (β : ℝ))), fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd : ‖x - y‖ ≤ 2 * R := by
    have hx1 := mem_ball.mp hx
    have hy1 := mem_ball.mp hy
    rw [dist_eq_norm] at hx1 hy1
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hx1.le hy1.le
      _ = 2 * R := by ring
  have hpow : ‖x - y‖ ≤ (2 * R) ^ (1 - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
    calc ‖x - y‖ = ‖x - y‖ ^ (1 - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ (2 * R) ^ (1 - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le hd (sub_nonneg.mpr (by exact_mod_cast hβ))) (by positivity)
  have hreal : ‖f x - f y‖ ≤ (L * (2 * R) ^ (1 - (β : ℝ))) * ‖x - y‖ ^ (β : ℝ) := by
    calc ‖f x - f y‖ ≤ L * ‖x - y‖ := hLip x hx y hy
      _ ≤ L * ((2 * R) ^ (1 - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hL
      _ = (L * (2 * R) ^ (1 - (β : ℝ))) * ‖x - y‖ ^ (β : ℝ) := by ring
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hM, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
    ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Every Lipschitz map on `ball x₀ R` is `AEStronglyMeasurable` on `ball x₀ R`. -/
theorem aesm_of_lip_ball {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hLip : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    AEStronglyMeasurable f (volume.restrict (ball x₀ R)) :=
  (Metric.continuousOn_iff.mpr fun z hz ε hε ↦
    ⟨ε / (L + 1), by positivity, fun w hw hzw ↦ by
      rw [dist_eq_norm] at hzw ⊢
      calc ‖f w - f z‖ ≤ L * ‖w - z‖ := hLip w hw z hz
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hzw.le hL
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith⟩
    ).aestronglyMeasurable measurableSet_ball

/-- Transfer a weak metric `p`-Laplace equation for a `W^{1,p}` function on `ball x₀ R` to any
representative `v` agreeing a.e. in value and gradient on a subball `ball x₀ r` (`r ≤ R`). -/
theorem weakMetricPLaplace_of_W1p_ae_eq {n : ℕ} {p lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ}
    (hrR : r ≤ R)
    {ρ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_sol : ∀ ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ y in ball x₀ R,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball x₀ R, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y)
    (hv_ae : W1p.value u =ᵐ[volume.restrict (ball x₀ r)] v)
    (hgv_ae : (W1p.gradient u : _ → _) =ᵐ[volume.restrict (ball x₀ r)] ∇ v) :
    ∀ ψ : 𝓓(⟨ball x₀ r, isOpen_ball⟩, ℝ),
      ∫ y in ball x₀ r,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ v y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball x₀ r, (lam * ρ y * signedPower p (v y)) * ψ y := by
  intro ψ
  let hsub : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrR
  let ψR : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hsub⟩
  have hψR_coe : (ψR : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = ψ := TestFunction.coe_mk
  have hsol := hu_sol ψR
  rw [hψR_coe] at hsol
  have hL_cut : ∫ y in ball x₀ R,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
      ∫ y in ball x₀ r,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hy (hsub (ψ.tsupport_subset hm))),
          inner_zero_right],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hy (ψ.tsupport_subset hm)),
          inner_zero_right]]
  have hR_cut : ∫ y in ball x₀ R, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y =
      ∫ y in ball x₀ r, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hsub (ψ.tsupport_subset hm))),
          mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (ψ.tsupport_subset hm)), mul_zero]]
  rw [hL_cut, hR_cut] at hsol
  have hL_ae : ∫ y in ball x₀ r,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ v y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
      ∫ y in ball x₀ r,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ :=
    integral_congr_ae (hgv_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hR_ae : ∫ y in ball x₀ r, (lam * ρ y * signedPower p (v y)) * ψ y =
      ∫ y in ball x₀ r, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y :=
    integral_congr_ae (hv_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hL_ae, hR_ae, hsol]

private lemma exists_chart_norm_grad_holder_of_holder {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R α : ℝ} (hR : 0 < R) (hα0 : 0 < α) (hα1 : α < 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : S ⊆ ball x₀ R)
    {L : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {ML LL Mg : ℝ} (hML : 0 ≤ ML) (hLL : 0 ≤ LL) (hMg : 0 ≤ Mg) {Kg : ℝ≥0}
    (hLb : ∀ z ∈ S, ‖L z‖ ≤ ML)
    (hLl : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖L z₁ - L z₂‖ ≤ LL * ‖z₁ - z₂‖)
    (hgb : ∀ z ∈ S, ‖g z‖ ≤ Mg)
    (hgh : HolderOnWith Kg (Real.toNNReal α) g S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |‖L z₁ (g z₁)‖ - ‖L z₂ (g z₂)‖| ≤ C * ‖z₁ - z₂‖ ^ α := by
  let C : ℝ := LL * Mg * (2 * R) ^ (1 - α) + ML * (Kg : ℝ)
  refine ⟨C, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h1 : |‖L z₁ (g z₁)‖ - ‖L z₂ (g z₂)‖| ≤ ‖L z₁ (g z₁) - L z₂ (g z₂)‖ :=
    abs_norm_sub_norm_le _ _
  have h2 : ‖L z₁ (g z₁) - L z₂ (g z₂)‖ ≤
      ‖L z₁ - L z₂‖ * ‖g z₁‖ + ‖L z₂‖ * ‖g z₁ - g z₂‖ := by
    have hsp : L z₁ (g z₁) - L z₂ (g z₂) = (L z₁ - L z₂) (g z₁) + L z₂ (g z₁ - g z₂) := by
      simp [map_sub]
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      (ContinuousLinearMap.le_opNorm _ _))
  have hg_r : ‖g z₁ - g z₂‖ ≤ (Kg : ℝ) * ‖z₁ - z₂‖ ^ α := by
    have h := hgh z₁ hz₁ z₂ hz₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal α hα0.le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le,
      ← ENNReal.ofReal_mul Kg.coe_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hd_le : ‖z₁ - z₂‖ ≤ 2 * R := by
    have h1 := mem_ball.mp (hS hz₁)
    have h2 := mem_ball.mp (hS hz₂)
    rw [dist_eq_norm] at h1 h2
    calc ‖z₁ - z₂‖ = ‖(z₁ - x₀) - (z₂ - x₀)‖ := by congr 1; abel
      _ ≤ ‖z₁ - x₀‖ + ‖z₂ - x₀‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add h1.le h2.le
      _ = 2 * R := by ring
  have hpow : ‖z₁ - z₂‖ ≤ (2 * R) ^ (1 - α) * ‖z₁ - z₂‖ ^ α := by
    rcases eq_or_lt_of_le (norm_nonneg (z₁ - z₂)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
    · calc ‖z₁ - z₂‖ = ‖z₁ - z₂‖ ^ (1 - α) * ‖z₁ - z₂‖ ^ α := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * R) ^ (1 - α) * ‖z₁ - z₂‖ ^ α :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hpos.le hd_le (sub_nonneg.mpr hα1.le)) (by positivity)
  calc |‖L z₁ (g z₁)‖ - ‖L z₂ (g z₂)‖|
      ≤ ‖L z₁ - L z₂‖ * ‖g z₁‖ + ‖L z₂‖ * ‖g z₁ - g z₂‖ := h1.trans h2
    _ ≤ (LL * ‖z₁ - z₂‖) * Mg + ML * ((Kg : ℝ) * ‖z₁ - z₂‖ ^ α) :=
        add_le_add (mul_le_mul (hLl z₁ hz₁ z₂ hz₂) (hgb z₁ hz₁) (norm_nonneg _) (by positivity))
          (mul_le_mul (hLb z₂ hz₂) hg_r (norm_nonneg _) hML)
    _ ≤ LL * ((2 * R) ^ (1 - α) * ‖z₁ - z₂‖ ^ α) * Mg + ML * ((Kg : ℝ) * ‖z₁ - z₂‖ ^ α) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hLL) hMg) le_rfl
    _ = C * ‖z₁ - z₂‖ ^ α := by dsimp only [C]; ring

private lemma restrict_weakMetricPLaplace_sol {n : ℕ} {p lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r : ℝ}
    (hrR : r ≤ R)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_sol : ∀ ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ y in ball x₀ R,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball x₀ R, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y) :
    let hle : (⟨ball x₀ r, isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤
        ⟨ball x₀ R, isOpen_ball⟩ := ball_subset_ball hrR
    let u₂ := W1p.restrictL hle u
    ∀ ψ : 𝓓(⟨ball x₀ r, isOpen_ball⟩, ℝ),
      ∫ y in ball x₀ r,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u₂ y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball x₀ r, (lam * ρ y * signedPower p (W1p.value u₂ y)) * ψ y := by
  intro hle u₂ ψ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ψR : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hle⟩
  have hψR_coe : (ψR : E → ℝ) = ψ := TestFunction.coe_mk
  have hsol := hu_sol ψR
  rw [hψR_coe] at hsol
  have hu₂_val : W1p.value u₂ =ᵐ[volume.restrict (ball x₀ r)] W1p.value u :=
    W1p.value_restrictL_ae hle u
  have hu₂_grad : (W1p.gradient u₂ : _ → _) =ᵐ[volume.restrict (ball x₀ r)] W1p.gradient u :=
    W1p.gradient_restrictL_ae hle u
  have hL_R : ∫ y in ball x₀ R,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y), ∇ (ψ : E → ℝ) y⟫_ℝ =
      ∫ y, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
        ∇ (ψ : E → ℝ) y⟫_ℝ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [gradient_of_notMem_tsupport (fun hm ↦ hy (hle (ψ.tsupport_subset hm))), inner_zero_right]
  have hR_R : ∫ y in ball x₀ R, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y =
      ∫ y, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hle (ψ.tsupport_subset hm))), mul_zero]
  have hL : ∫ y in ball x₀ r,
        ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u₂ y), ∇ (ψ : E → ℝ) y⟫_ℝ =
      ∫ y, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
        ∇ (ψ : E → ℝ) y⟫_ℝ := by
    have hae : (fun y ↦ ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u₂ y),
          ∇ (ψ : E → ℝ) y⟫_ℝ) =ᵐ[volume.restrict (ball x₀ r)]
        fun y ↦ ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
          ∇ (ψ : E → ℝ) y⟫_ℝ := by
      filter_upwards [hu₂_grad] with y hy; rw [hy]
    rw [integral_congr_ae hae]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [gradient_of_notMem_tsupport (fun hm ↦ hy (ψ.tsupport_subset hm)), inner_zero_right]
  have hR_eq : ∫ y in ball x₀ r, (lam * ρ y * signedPower p (W1p.value u₂ y)) * ψ y =
      ∫ y, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y := by
    have hae : (fun y ↦ (lam * ρ y * signedPower p (W1p.value u₂ y)) * ψ y) =ᵐ[volume.restrict
          (ball x₀ r)]
        fun y ↦ (lam * ρ y * signedPower p (W1p.value u y)) * ψ y := by
      filter_upwards [hu₂_val] with y hy; rw [hy]
    rw [integral_congr_ae hae]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (ψ.tsupport_subset hm)), mul_zero]
  rw [hL, hR_eq, ← hL_R, ← hR_R, hsol]

private lemma exists_c1alpha_of_weakMetricPLaplace_eigen_aux {n : ℕ} {p lam α : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hCamp : ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
      ∀ {m_ρ M_ρ L_ρ m_G M_G L_G M_f : ℝ},
        0 < m_ρ → m_ρ ≤ M_ρ → 0 ≤ L_ρ → 0 < m_G → m_G ≤ M_G → 0 ≤ L_G → 0 ≤ M_f →
      ∀ {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) →
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)) →
        AEStronglyMeasurable G (volume.restrict (ball x₀ R)) →
        AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
        (∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ) →
        (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |ρ x - ρ y| ≤ L_ρ * ‖x - y‖) →
        (∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric) →
        (∀ x ∈ ball x₀ R, ∀ ξ,
          m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
        (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖G x - G y‖ ≤ L_G * ‖x - y‖) →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
      ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
        (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
          ∫ x in ball x₀ R, ⟪ρ x • TauCeti.PDE.metricPLaplaceVec p (G x) (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) →
        ∃ (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0),
          ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
          W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
          W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
          HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 2)))
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {m_ρ M_ρ L_ρ m_G M_G L_G : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    (hρ_m : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)))
    (hG_m : AEStronglyMeasurable G (volume.restrict (ball x₀ R)))
    (hρ_b : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hρ_l : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |ρ x - ρ y| ≤ L_ρ * ‖x - y‖)
    (hG_s : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hG_e : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hG_l : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖G x - G y‖ ≤ L_G * ‖x - y‖)
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_sol : ∀ ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ y in ball x₀ R,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball x₀ R, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y) :
    ∃ (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 v (ball x₀ (R / 4)) ∧
      W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 4))] v ∧
      W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 4))] ∇ v ∧
      HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 4)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hMρ_pos : 0 < M_ρ := hmρ.trans_le hMρ
  have hMG_pos : 0 < M_G := hmG.trans_le hMG
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let Ω : TopologicalSpace.Opens E := ⟨ball x₀ R, isOpen_ball⟩
  let A : E → E → E := fun y ξ ↦ ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) ξ
  let f : E → ℝ := fun y ↦ lam * ρ y * signedPower p (W1p.value u y)
  have hA_m : AEStronglyMeasurable (fun y ↦ A y (W1p.gradient u y)) (volume.restrict Ω) :=
    hρ_m.smul (TauCeti.PDE.aestronglyMeasurable_metricPLaplaceVec hG_m
      (Lp.aestronglyMeasurable (W1p.gradient u)))
  have hA_coerc : ∀ᵐ y ∂volume.restrict Ω, ∀ ξ,
      (m_ρ * m_G ^ (p / 2)) * ‖ξ‖ ^ p ≤ ⟪A y ξ, ξ⟫_ℝ := by
    refine (ae_restrict_mem measurableSet_ball).mono fun y hy ξ ↦ ?_
    dsimp only [A]
    rw [real_inner_smul_left, TauCeti.PDE.metricPLaplaceVec_def, real_inner_smul_left]
    have hq_lo : m_G * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ := (hG_e y hy ξ).1
    have hq_nn : 0 ≤ ⟪G y ξ, ξ⟫_ℝ := (mul_nonneg hmG.le (sq_nonneg _)).trans hq_lo
    have hq_pow : m_G ^ (p / 2) * ‖ξ‖ ^ p ≤ ⟪G y ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪G y ξ, ξ⟫_ℝ := by
      rcases eq_or_lt_of_le hq_nn with h0 | hpos
      · have hξ0 : ‖ξ‖ = 0 := by
          have h1 : m_G * ‖ξ‖ ^ 2 ≤ 0 := hq_lo.trans_eq h0.symm
          exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hmG) (sq_nonneg _))
        rw [hξ0, Real.zero_rpow hp0.ne', mul_zero, ← h0, mul_zero]
      · have hrw : ⟪G y ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪G y ξ, ξ⟫_ℝ = ⟪G y ξ, ξ⟫_ℝ ^ (p / 2) := by
          rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
        rw [hrw]
        calc m_G ^ (p / 2) * ‖ξ‖ ^ p
            = m_G ^ (p / 2) * (‖ξ‖ ^ 2) ^ (p / 2) := by
                rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
                congr 2; push_cast; ring
          _ = (m_G * ‖ξ‖ ^ 2) ^ (p / 2) := (Real.mul_rpow hmG.le (sq_nonneg _)).symm
          _ ≤ ⟪G y ξ, ξ⟫_ℝ ^ (p / 2) :=
                Real.rpow_le_rpow (mul_nonneg hmG.le (sq_nonneg _)) hq_lo (by positivity)
    calc (m_ρ * m_G ^ (p / 2)) * ‖ξ‖ ^ p
        = m_ρ * (m_G ^ (p / 2) * ‖ξ‖ ^ p) := by ring
      _ ≤ ρ y * (⟪G y ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪G y ξ, ξ⟫_ℝ) :=
          mul_le_mul (hρ_b y hy).1 hq_pow (by positivity) (hmρ.le.trans (hρ_b y hy).1)
  have hA_grow : ∀ᵐ y ∂volume.restrict Ω, ∀ ξ,
      ‖A y ξ‖ ≤ (M_ρ * M_G ^ (p / 2)) * ‖ξ‖ ^ (p - 1) := by
    refine (ae_restrict_mem measurableSet_ball).mono fun y hy ξ ↦ ?_
    dsimp only [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hmρ.trans_le (hρ_b y hy).1)]
    have hmv := TauCeti.PDE.norm_metricPLaplaceVec_le hp hmG hMG_pos.le (hG_s y hy)
      (fun η ↦ (hG_e y hy η).1) (fun η ↦ (hG_e y hy η).2) ξ
    calc ρ y * ‖TauCeti.PDE.metricPLaplaceVec p (G y) ξ‖
        ≤ M_ρ * (M_G ^ (p / 2) * ‖ξ‖ ^ (p - 1)) :=
          mul_le_mul (hρ_b y hy).2 hmv (norm_nonneg _) hMρ_pos.le
      _ = (M_ρ * M_G ^ (p / 2)) * ‖ξ‖ ^ (p - 1) := by ring
  have hf_m : AEStronglyMeasurable f (volume.restrict Ω) :=
    (hρ_m.const_mul lam).mul ((continuous_signedPower hp).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value u)))
  have hf_bd : ∀ᵐ y ∂volume.restrict Ω, |f y| ≤ (|lam| * M_ρ) * |W1p.value u y| ^ (p - 1) := by
    refine (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ ?_
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_of_pos (hmρ.trans_le (hρ_b y hy).1), abs_signedPower hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hρ_b y hy).2 (abs_nonneg lam)) (by positivity)
  obtain ⟨K_inf, hK_inf, hu_inf⟩ :=
    TauCeti.PDE.exists_ae_abs_le_of_weakPLaplaceStruct (mu := volume) (Ω := Ω) hp
      (mul_pos hmρ (Real.rpow_pos_of_pos hmG _)) (by positivity) (by positivity)
      hA_m hA_coerc hA_grow hf_m hf_bd hu_sol hR subset_rfl
  let Ω₂ : TopologicalSpace.Opens E := ⟨ball x₀ (R / 2), isOpen_ball⟩
  have h2_le : Ω₂ ≤ Ω := ball_subset_ball (half_le_self hR.le)
  let u₂ : W1p volume Ω₂ (ENNReal.ofReal p) := W1p.restrictL h2_le u
  have hu₂_val : W1p.value u₂ =ᵐ[volume.restrict (ball x₀ (R / 2))] W1p.value u :=
    W1p.value_restrictL_ae h2_le u
  have hu₂_grad : (W1p.gradient u₂ : _ → _) =ᵐ[volume.restrict (ball x₀ (R / 2))] W1p.gradient u :=
    W1p.gradient_restrictL_ae h2_le u
  let f₂ : E → ℝ := fun y ↦ lam * ρ y * signedPower p (W1p.value u₂ y)
  have hρ_m2 : AEStronglyMeasurable ρ (volume.restrict (ball x₀ (R / 2))) :=
    hρ_m.mono_measure (Measure.restrict_mono h2_le le_rfl)
  have hG_m2 : AEStronglyMeasurable G (volume.restrict (ball x₀ (R / 2))) :=
    hG_m.mono_measure (Measure.restrict_mono h2_le le_rfl)
  have hf₂_m : AEStronglyMeasurable f₂ (volume.restrict (ball x₀ (R / 2))) :=
    (hρ_m2.const_mul lam).mul ((continuous_signedPower hp).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value u₂)))
  have hf₂_bd : ∀ᵐ y ∂volume.restrict (ball x₀ (R / 2)),
      |f₂ y| ≤ |lam| * M_ρ * K_inf ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hu_inf, hu₂_val] with y hy hKy hv2
    dsimp only [f₂]
    rw [hv2, abs_mul, abs_mul, abs_of_pos (hmρ.trans_le (hρ_b y (h2_le hy)).1), abs_signedPower hp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hρ_b y (h2_le hy)).2 (abs_nonneg lam))
      (Real.rpow_le_rpow (abs_nonneg _) hKy (sub_pos.mpr hp).le) (by positivity) (by positivity)
  have hu₂_sol := restrict_weakMetricPLaplace_sol (half_le_self hR.le) hu_sol
  have hMf₂ : 0 ≤ |lam| * M_ρ * K_inf ^ (p - 1) := by positivity
  obtain ⟨v, Kg, hv_cd, hv_ae, hgv_ae, hgv_h⟩ := hCamp (half_pos hR)
    hmρ hMρ hLρ hmG hMG hLG hMf₂ hρ_m2 hG_m2 hf₂_m
    (fun y hy ↦ hρ_b y (h2_le hy))
    (fun y₁ hy₁ y₂ hy₂ ↦ hρ_l y₁ (h2_le hy₁) y₂ (h2_le hy₂))
    (fun y hy ↦ hG_s y (h2_le hy))
    (fun y hy ↦ hG_e y (h2_le hy))
    (fun y₁ hy₁ y₂ hy₂ ↦ hG_l y₁ (h2_le hy₁) y₂ (h2_le hy₂))
    hf₂_bd hu₂_sol
  have h4_eq : ball x₀ (R / 2 / 2) = ball x₀ (R / 4) := by congr 1; ring
  have h42 : ball x₀ (R / 4) ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
  have hv_ae' : W1p.value u₂ =ᵐ[volume.restrict (ball x₀ (R / 4))] v := h4_eq ▸ hv_ae
  have hgv_ae' : (W1p.gradient u₂ : _ → _) =ᵐ[volume.restrict (ball x₀ (R / 4))] ∇ v :=
    h4_eq ▸ hgv_ae
  refine ⟨v, Kg, h4_eq ▸ hv_cd, ?_, ?_, h4_eq ▸ hgv_h⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset h42 hu₂_val, hv_ae'] with y h1 h2
    exact h1.symm.trans h2
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset h42 hu₂_grad, hgv_ae'] with y h1 h2
    exact h1.symm.trans h2

/-- Local `C^{1,α}` regularity for a `W^{1,p}` weak metric `p`-Laplace eigenfunction on `ball x₀ R`
with Lipschitz elliptic coefficients `ρ, G` (combining Moser `L^∞` bounds with Campanato decay). -/
theorem exists_c1alpha_of_weakMetricPLaplace_eigen {n : ℕ} {p lam : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {m_ρ M_ρ L_ρ m_G M_G L_G : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    (hρ_m : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)))
    (hG_m : AEStronglyMeasurable G (volume.restrict (ball x₀ R)))
    (hρ_b : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hρ_l : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |ρ x - ρ y| ≤ L_ρ * ‖x - y‖)
    (hG_s : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hG_e : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hG_l : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖G x - G y‖ ≤ L_G * ‖x - y‖)
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_sol : ∀ ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ y in ball x₀ R,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient u y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball x₀ R, (lam * ρ y * signedPower p (W1p.value u y)) * ψ y) :
    ∃ (α : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0),
      0 < α ∧ α < 1 ∧
      ContDiffOn ℝ 1 v (ball x₀ (R / 4)) ∧
      W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 4))] v ∧
      W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 4))] ∇ v ∧
      HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 4)) := by
  obtain ⟨α, hα0, hα1, hCamp⟩ :=
    TauCeti.PDE.exists_contDiffOn_one_holder_grad_of_weakMetricPLaplace (n := n) hp
  obtain ⟨v, K, hv_cd, hv_ae, hgv_ae, hgv_h⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen_aux hp hCamp hR hmρ hMρ hLρ hmG hMG hLG hρ_m hG_m
      hρ_b hρ_l hG_s hG_e hG_l hu_sol
  exact ⟨α, v, K, hα0, hα1, hv_cd, hv_ae, hgv_ae, hgv_h⟩

end EuclideanHelpers

/-! ### 2. Local `C^{1,α}` Charts and Global Gluing -/

section GlobalC1Alpha

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

local instance instContRiem_NeumannC1Alpha :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The coordinate covector map `chartCovec α x` is injective on `TangentSpace (𝓡∂ (n + 1)) x`
for every `x ∈ (extChartAt (𝓡∂ (n + 1)) α).source`. -/
theorem chartCovec_injective (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source)
    {v₁ v₂ : TangentSpace (𝓡∂ (n + 1)) x}
    (heq : chartCovec (n := n) (M := M) α x v₁ = chartCovec (n := n) (M := M) α x v₂) :
    v₁ = v₂ := by
  have h1 := symmL_chartMetricOp_chartCovec (n := n) (M := M) α hx v₁
  have h2 := symmL_chartMetricOp_chartCovec (n := n) (M := M) α hx v₂
  rw [← h1, ← h2, heq]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma mgradient_congr_of_eventuallyEq {f₁ f₂ : M → ℝ} {x : M}
    (hf : f₁ =ᶠ[𝓝 x] f₂) : mgradient (𝓡∂ (n + 1)) f₁ x = mgradient (𝓡∂ (n + 1)) f₂ x := by
  rw [mgradient_def, mgradient_def, hf.mvfderiv_eq]

private lemma local_interior_c1alpha [T2Space M] [ConnectedSpace M]
    {p lam α : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hα0 : 0 < α) (hα1 : α < 1)
    (hCamp : ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
      ∀ {m_ρ M_ρ L_ρ m_G M_G L_G M_f : ℝ},
        0 < m_ρ → m_ρ ≤ M_ρ → 0 ≤ L_ρ → 0 < m_G → m_G ≤ M_G → 0 ≤ L_G → 0 ≤ M_f →
      ∀ {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) →
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)) →
        AEStronglyMeasurable G (volume.restrict (ball x₀ R)) →
        AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
        (∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ) →
        (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |ρ x - ρ y| ≤ L_ρ * ‖x - y‖) →
        (∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric) →
        (∀ x ∈ ball x₀ R, ∀ ξ,
          m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
        (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖G x - G y‖ ≤ L_G * ‖x - y‖) →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
      ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
        (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
          ∫ x in ball x₀ R, ⟪ρ x • TauCeti.PDE.metricPLaplaceVec p (G x) (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) →
        ∃ (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0),
          ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
          W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
          W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
          HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 2)))
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam u g)
    {c : M} (hc : c ∉ (𝓡∂ (n + 1)).boundary M) :
    ∃ (U V : Set M) (vLoc : M → ℝ) (C : ℝ),
      IsOpen U ∧ IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 vLoc U ∧
      vLoc =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U,
        mgradient (𝓡∂ (n + 1)) vLoc x = g x) ∧
      0 ≤ C ∧ ∀ x ∈ V, ∀ y ∈ V,
        |‖mgradient (𝓡∂ (n + 1)) vLoc x‖ - ‖mgradient (𝓡∂ (n + 1)) vLoc y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let y₀ : E := φ c
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := exists_closedBall_subset_extChartAt_target_of_notMem_boundary hc
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hR_lt : R < R₀ := half_lt_self hR₀
  have hcb_R : closedBall y₀ R ⊆ φ.target :=
    (closedBall_subset_closedBall hR_lt.le).trans hR₀_sub
  have hball_R₀ : ball y₀ R₀ ⊆ φ.target := ball_subset_closedBall.trans hR₀_sub
  let ρ : E → ℝ := fun y ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm y)
  let G : E → (E →L[ℝ] E) := chartMetricOp (n := n) (M := M) c
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩ :=
    exists_uniformBounds_chartMetric (n := n) (M := M) c (isCompact_closedBall y₀ R) hcb_R
  obtain ⟨L_ρ, hLρ, -, hρ_l⟩ := exists_lip_of_contDiffOn_one_closedBall hR hR_lt
    (((contDiffOn_chartVolumeDensity_comp_symm (n := n) (M := M) c).mono hball_R₀).of_le (by simp))
  obtain ⟨L_G, hLG, -, hG_l⟩ := exists_lip_of_contDiffOn_one_closedBall hR hR_lt
    (((contDiffOn_chartMetricOp (n := n) (M := M) c).mono hball_R₀).of_le (by simp))
  obtain ⟨uW, huW_val, huW_grad, huW_sol⟩ :=
    exists_interior_chart_weakMetricPLaplace hp c hcb_R heig
  have hρ_m : AEStronglyMeasurable ρ (volume.restrict (ball y₀ R)) := aesm_of_lip_ball hLρ hρ_l
  have hG_m : AEStronglyMeasurable G (volume.restrict (ball y₀ R)) := aesm_of_lip_ball hLG hG_l
  obtain ⟨vE, Kg, hvE_cd, hvE_ae, hgvE_ae, hgvE_h⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen_aux hp hCamp hR hmρ hMρ hLρ hmG hMG hLG hρ_m hG_m
      (fun y hy ↦ hρ_b y (ball_subset_closedBall hy))
      (fun y₁ hy₁ y₂ hy₂ ↦ by simpa only [Real.norm_eq_abs] using hρ_l y₁ hy₁ y₂ hy₂)
      (fun y _ ↦ chartMetricOp_isSymmetric (n := n) (M := M) c y)
      (fun y hy ↦ hG_e y (ball_subset_closedBall hy)) hG_l huW_sol
  let U : Set M := φ.source ∩ φ ⁻¹' ball y₀ (R / 4)
  let V : Set M := φ.source ∩ φ ⁻¹' ball y₀ (R / 8)
  let vLoc : M → ℝ := vE ∘ φ
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' c isOpen_ball
  have hV_open : IsOpen V := isOpen_extChartAt_preimage' c isOpen_ball
  have hcV : c ∈ V := ⟨mem_extChartAt_source c, mem_ball_self (by positivity)⟩
  have hVU : V ⊆ U := inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith)))
  have hvLoc_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 vLoc U :=
    (hvE_cd.contMDiffOn).comp
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := 1) (x := c)).mono
        (inter_subset_left.trans (extChartAt_source (I := 𝓡∂ (n + 1)) c).subset))
      (fun _ hx ↦ hx.2)
  have hU_img : φ '' U = ball y₀ (R / 4) := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr ((ball_subset_ball (by linarith)).trans
        (ball_subset_closedBall.trans hcb_R))]
  have hv_ae_ball : (fun y ↦ vE y) =ᵐ[volume.restrict (ball y₀ (R / 4))] fun y ↦ u (φ.symm y) :=
    hvE_ae.symm.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huW_val)
  have hvLoc_ae : vLoc =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u := by
    refine ae_restrict_of_ae_comp_extChartAt_symm c inter_subset_left hU_open.measurableSet ?_
    rw [hU_img]
    filter_upwards [ae_restrict_mem measurableSet_ball, hv_ae_ball] with y hyB hyEq
    have hyt : y ∈ φ.target := hcb_R (ball_subset_closedBall (ball_subset_ball (by linarith) hyB))
    change vE (φ (φ.symm y)) = u (φ.symm y)
    rw [φ.right_inv hyt, hyEq]
  have hcov_vLoc : ∀ x ∈ U, chartCovec (n := n) (M := M) c x (mgradient (𝓡∂ (n + 1)) vLoc x) =
      ∇ vE (φ x) := fun x hx ↦
    chartCovec_mgradient_eq_gradient c hx.1
      ((hvE_cd.differentiableOn one_ne_zero (φ x) hx.2).differentiableAt
        (isOpen_ball.mem_nhds hx.2)) EventuallyEq.rfl
  have hgvLoc_ae : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U,
      mgradient (𝓡∂ (n + 1)) vLoc x = g x := by
    refine ae_restrict_of_ae_comp_extChartAt_symm c inter_subset_left hU_open.measurableSet ?_
    rw [hU_img]
    have hgv_ball := hgvE_ae.symm.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huW_grad)
    filter_upwards [ae_restrict_mem measurableSet_ball, hgv_ball] with y hyB hyG
    have hyt : y ∈ φ.target := hcb_R (ball_subset_closedBall (ball_subset_ball (by linarith) hyB))
    have hxU : φ.symm y ∈ U :=
      ⟨φ.map_target hyt, by simp only [mem_preimage, φ.right_inv hyt]; exact hyB⟩
    refine chartCovec_injective c hxU.1 ?_
    rw [hcov_vLoc _ hxU, φ.right_inv hyt, hyG]
  obtain ⟨L_on, hLon_cd, hLon_eq⟩ := exists_smooth_orthonormal_norm_rep (n := n) (M := M) c
  obtain ⟨M_L, hML⟩ := (isCompact_closedBall y₀ (R / 8)).exists_bound_of_continuousOn
    (hLon_cd.continuousOn.mono ((closedBall_subset_ball (by linarith : R / 8 < R)).trans
      (ball_subset_closedBall.trans hcb_R)))
  obtain ⟨L_L, hLL, -, hLon_l⟩ := exists_lip_of_contDiffOn_one_closedBall
    (by positivity : 0 < R / 8) (by linarith : R / 8 < R / 4)
    ((hLon_cd.mono ((ball_subset_ball (by linarith)).trans
      (ball_subset_closedBall.trans hcb_R))).of_le (by simp))
  have hgvE_cont : ContinuousOn (∇ vE) (closedBall y₀ (R / 8)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      ((hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (closedBall_subset_ball (by linarith)))
  obtain ⟨M_g, hMg⟩ := (isCompact_closedBall y₀ (R / 8)).exists_bound_of_continuousOn hgvE_cont
  obtain ⟨C₁, hC₁, hC₁_hold⟩ := exists_chart_norm_grad_holder_of_holder
    (by positivity : 0 < R / 8) hα0 hα1 Subset.rfl (le_max_right M_L 0) hLL (le_max_right M_g 0)
    (fun z hz ↦ (hML z (ball_subset_closedBall hz)).trans (le_max_left _ _)) hLon_l
    (fun z hz ↦ (hMg z (ball_subset_closedBall hz)).trans (le_max_left _ _))
    (hgvE_h.mono (ball_subset_ball (by linarith)))
  obtain ⟨L_d, hLd, hLip_d⟩ := exists_interior_chart_lipschitz_riemannianEDist (n := n) (M := M) c
    (by positivity : 0 < R / 8) (by linarith : R / 8 < R / 4)
    ((closedBall_subset_closedBall (by linarith)).trans hcb_R)
  refine ⟨U, V, vLoc, C₁ * L_d ^ α, hU_open, hV_open, hcV, hVU, hvLoc_cd, hvLoc_ae, hgvLoc_ae,
    by positivity, fun x hx y hy ↦ ?_⟩
  rw [hLon_eq hx.1, hLon_eq hy.1, hcov_vLoc x (hVU hx), hcov_vLoc y (hVU hy)]
  calc |‖L_on (φ x) (∇ vE (φ x))‖ - ‖L_on (φ y) (∇ vE (φ y))‖|
      ≤ C₁ * ‖φ x - φ y‖ ^ α := hC₁_hold (φ x) hx.2 (φ y) hy.2
    _ ≤ C₁ * (L_d * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hLip_d x hx y hy) hα0.le) hC₁
    _ = C₁ * L_d ^ α * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
        rw [Real.mul_rpow hLd ENNReal.toReal_nonneg, mul_assoc]

private lemma local_boundary_c1alpha [T2Space M] [ConnectedSpace M]
    {p lam α : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hα0 : 0 < α) (hα1 : α < 1)
    (hCamp : ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
      ∀ {m_ρ M_ρ L_ρ m_G M_G L_G M_f : ℝ},
        0 < m_ρ → m_ρ ≤ M_ρ → 0 ≤ L_ρ → 0 < m_G → m_G ≤ M_G → 0 ≤ L_G → 0 ≤ M_f →
      ∀ {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) →
          (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)) →
        AEStronglyMeasurable G (volume.restrict (ball x₀ R)) →
        AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
        (∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ) →
        (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |ρ x - ρ y| ≤ L_ρ * ‖x - y‖) →
        (∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric) →
        (∀ x ∈ ball x₀ R, ∀ ξ,
          m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
        (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖G x - G y‖ ≤ L_G * ‖x - y‖) →
        (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
      ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
        (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
          ∫ x in ball x₀ R, ⟪ρ x • TauCeti.PDE.metricPLaplaceVec p (G x) (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) →
        ∃ (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0),
          ContDiffOn ℝ 1 v (ball x₀ (R / 2)) ∧
          W1p.value u =ᵐ[volume.restrict (ball x₀ (R / 2))] v ∧
          W1p.gradient u =ᵐ[volume.restrict (ball x₀ (R / 2))] ∇ v ∧
          HolderOnWith K (Real.toNNReal α) (∇ v) (ball x₀ (R / 2)))
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam u g)
    {p₀ : M} (hp₀ : p₀ ∈ (𝓡∂ (n + 1)).boundary M) :
    ∃ (U V : Set M) (vLoc : M → ℝ) (C : ℝ),
      IsOpen U ∧ IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 vLoc U ∧
      vLoc =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U,
        mgradient (𝓡∂ (n + 1)) vLoc x = g x) ∧
      0 ≤ C ∧ ∀ x ∈ V, ∀ y ∈ V,
        |‖mgradient (𝓡∂ (n + 1)) vLoc x‖ - ‖mgradient (𝓡∂ (n + 1)) vLoc y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨H, R, hR, hH_src, hH_0, hH_zero, hH_tgt, hH_cd, hHsymm_cd, hdet, hcomp_l, hcomp_r,
    hadj, heig_orth⟩ := exists_boundary_straightening hp₀
  obtain ⟨m_ρ, M_ρ, L_ρ, m_G, M_G, L_G, _, _, _, _, _, _, _, _,
    hmρ, hMρ, hLρ, hmG, hMG, hLG, hρ_b, hρ_l, hG_s, hG_e, hG_l, -⟩ :=
    exists_reflected_straightened_data p₀ hR hH_src hH_tgt hH_cd hHsymm_cd hdet
      hcomp_l hadj heig_orth
  obtain ⟨uRef, huRef_val, huRef_grad, huRef_sol⟩ :=
    exists_boundary_chart_weakMetricPLaplace hp p₀ hR hH_src hH_zero hH_tgt hH_cd hHsymm_cd
      hdet hcomp_l hcomp_r hadj heig_orth heig
  have hρ_m : AEStronglyMeasurable (reflectedDensity (n := n) (M := M) p₀ H)
      (volume.restrict (ball 0 R)) :=
    aesm_of_lip_ball hLρ fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [Real.norm_eq_abs] using hρ_l z₁ hz₁ z₂ hz₂
  have hG_m : AEStronglyMeasurable (reflectedMetricOp (n := n) (M := M) p₀ H)
      (volume.restrict (ball 0 R)) := aesm_of_lip_ball hLG hG_l
  obtain ⟨vRef, Kg, hvRef_cd, hvRef_ae, hgvRef_ae, hgvRef_h⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen_aux hp hCamp hR hmρ hMρ hLρ hmG hMG hLG hρ_m hG_m
      hρ_b hρ_l hG_s hG_e hG_l huRef_sol
  have hball4_sub : ball (0 : E) (R / 4) ⊆ ball (0 : E) (2 * R) := ball_subset_ball (by linarith)
  have hball4_src : ball (0 : E) (R / 4) ⊆ H.source :=
    hball4_sub.trans (ball_subset_closedBall.trans hH_src)
  have hH_open4 : IsOpen (H '' ball (0 : E) (R / 4)) :=
    H.isOpen_image_of_subset_source isOpen_ball hball4_src
  have hH_open8 : IsOpen (H '' ball (0 : E) (R / 8)) :=
    H.isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball (by linarith)).trans hball4_src)
  let U : Set M := φ.source ∩ φ ⁻¹' (H '' ball (0 : E) (R / 4))
  let V : Set M := φ.source ∩ φ ⁻¹' (H '' ball (0 : E) (R / 8))
  let vLoc : M → ℝ := (vRef ∘ H.symm) ∘ φ
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p₀ hH_open4
  have hV_open : IsOpen V := isOpen_extChartAt_preimage' p₀ hH_open8
  have hp₀V : p₀ ∈ V := ⟨mem_extChartAt_source p₀, ⟨0, mem_ball_self (by positivity), hH_0⟩⟩
  have hVU : V ⊆ U := inter_subset_inter_right _ (preimage_mono
    (image_mono (ball_subset_ball (by linarith))))
  have hvRef_H_cd : ContDiffOn ℝ 1 (vRef ∘ H.symm) (H '' ball (0 : E) (R / 4)) :=
    hvRef_cd.comp ((hHsymm_cd.mono (image_mono hball4_sub)).of_le (by norm_num))
      (by rintro _ ⟨z, hz, rfl⟩; rwa [H.left_inv (hball4_src hz)])
  have hvLoc_cd : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 vLoc U :=
    (hvRef_H_cd.contMDiffOn).comp
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := 1) (x := p₀)).mono
        (inter_subset_left.trans (extChartAt_source (I := 𝓡∂ (n + 1)) p₀).subset))
      (fun _ hx ↦ hx.2)
  have hv_ae_ball : vRef =ᵐ[volume.restrict (ball (0 : E) (R / 4))]
      fun z ↦ u (φ.symm (H (foldHalfSpace z))) :=
    hvRef_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith))
      huRef_val)
  have hvRef_even : ∀ z ∈ ball (0 : E) (R / 4), vRef (reflectHalfSpaceCLM z) = vRef z := by
    have hcomp_ae : (fun z ↦ vRef (reflectHalfSpaceCLM z)) =ᵐ[
        volume.restrict (ball (0 : E) (R / 4))] vRef := by
      have hmp : MeasurePreserving reflectHalfSpaceCLM volume volume :=
        ⟨reflectHalfSpaceCLM.continuous.measurable, by
          let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInvolutive reflectHalfSpaceCLM.toLinearMap
            reflectHalfSpaceCLM_involutive
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply reflectHalfSpaceCLM.continuous.measurable hs]
          change volume (e ⁻¹' s) = volume s
          rw [Measure.addHaar_preimage_linearEquiv volume e s]
          have hsymm : (e.symm : E →ₗ[ℝ] E) = reflectHalfSpaceCLM.toLinearMap := rfl
          rw [hsymm, abs_det_reflectHalfSpaceCLM, ENNReal.ofReal_one, one_mul]⟩
      have hpre : reflectHalfSpaceCLM ⁻¹' ball (0 : E) (R / 4) = ball (0 : E) (R / 4) := by
        ext z; exact reflectHalfSpaceCLM_mem_ball_iff
      have hmp_r : MeasurePreserving reflectHalfSpaceCLM
          (volume.restrict (ball (0 : E) (R / 4))) (volume.restrict (ball (0 : E) (R / 4))) := by
        have h1 := hmp.restrict_preimage (s := ball (0 : E) (R / 4)) measurableSet_ball
        rwa [hpre] at h1
      have hpull := hmp_r.quasiMeasurePreserving.ae_eq_comp hv_ae_ball
      refine hpull.trans ?_
      filter_upwards [hv_ae_ball] with z hz
      dsimp only [Function.comp_apply]
      rw [foldHalfSpace_reflectHalfSpaceCLM, ← hz]
    exact Measure.eqOn_open_of_ae_eq hcomp_ae isOpen_ball
      (hvRef_cd.continuousOn.comp reflectHalfSpaceCLM.continuous.continuousOn
        fun z hz ↦ reflectHalfSpaceCLM_mem_ball_iff.mpr hz) hvRef_cd.continuousOn
  have hvRef_fold : ∀ z ∈ ball (0 : E) (R / 4), vRef (foldHalfSpace z) = vRef z := fun z hz ↦ by
    by_cases h0 : 0 ≤ z 0
    · rw [foldHalfSpace_of_nonneg h0]
    · rw [foldHalfSpace_of_neg (lt_of_not_ge h0), hvRef_even z hz]
  have hH_tgt4 : H '' ({z : E | 0 ≤ z 0} ∩ ball (0 : E) (R / 4)) ⊆ φ.target :=
    (image_mono (inter_subset_inter_right _
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))).trans hH_tgt
  have hH_zero4 : ∀ z ∈ ball (0 : E) (R / 4), (H z) 0 = z 0 := fun z hz ↦
    hH_zero z (ball_subset_closedBall (hball4_sub hz))
  have hvLoc_ae : vLoc =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u := by
    refine ae_restrict_of_ae_comp_straightened p₀ hball4_src hH_tgt4 hH_zero4
      ((hH_cd.mono hball4_sub).differentiableOn (by norm_num)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hv_ae_ball] with z hzB hzEq
    have hfold_B : foldHalfSpace z ∈ ball (0 : E) (R / 4) := by
      rw [mem_ball_zero_iff, norm_foldHalfSpace]; exact mem_ball_zero_iff.mp hzB
    have hfold_0 : 0 ≤ foldHalfSpace z 0 := by
      rw [foldHalfSpace_apply_zero]; exact abs_nonneg _
    have hyt : H (foldHalfSpace z) ∈ φ.target :=
      hH_tgt4 ⟨foldHalfSpace z, ⟨hfold_0, hfold_B⟩, rfl⟩
    dsimp only [vLoc, Function.comp_apply]
    rw [φ.right_inv hyt, H.left_inv (hball4_src hfold_B), hvRef_fold z hzB, hzEq]
  have hcov_vLoc : ∀ z ∈ {w : E | 0 ≤ w 0} ∩ ball (0 : E) (R / 4),
      chartCovec (n := n) (M := M) p₀ (φ.symm (H z))
          (mgradient (𝓡∂ (n + 1)) vLoc (φ.symm (H z))) =
        (fderiv ℝ H.symm (H z)).adjoint (∇ vRef z) := fun z ⟨hz0, hzB⟩ ↦ by
    have hyt : H z ∈ φ.target := hH_tgt4 ⟨z, ⟨hz0, hzB⟩, rfl⟩
    have hHsymm_d : DifferentiableAt ℝ H.symm (H z) :=
      (hHsymm_cd.differentiableOn (by norm_num) (H z) ⟨z, hball4_sub hzB, rfl⟩).differentiableAt
        ((H.isOpen_image_of_subset_source isOpen_ball
          (ball_subset_closedBall.trans hH_src)).mem_nhds ⟨z, hball4_sub hzB, rfl⟩)
    have hvRef_d : DifferentiableAt ℝ vRef z :=
      (hvRef_cd.differentiableOn one_ne_zero z hzB).differentiableAt (isOpen_ball.mem_nhds hzB)
    have hcomp_d : HasFDerivAt (vRef ∘ H.symm)
        ((fderiv ℝ vRef z).comp (fderiv ℝ H.symm (H z))) (H z) := by
      have h1 : HasFDerivAt vRef (fderiv ℝ vRef z) (H.symm (H z)) := by
        rw [H.left_inv (hball4_src hzB)]; exact hvRef_d.hasFDerivAt
      exact h1.comp (H z) hHsymm_d.hasFDerivAt
    have hcg := chartCovec_mgradient_eq_gradient p₀ (φ.map_target hyt)
      (by rw [φ.right_inv hyt]; exact hcomp_d.differentiableAt) EventuallyEq.rfl
    rw [φ.right_inv hyt] at hcg
    rw [hcg]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hcomp_d.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  have hgvLoc_ae : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U,
      mgradient (𝓡∂ (n + 1)) vLoc x = g x := by
    refine ae_restrict_of_ae_comp_straightened p₀ hball4_src hH_tgt4 hH_zero4
      ((hH_cd.mono hball4_sub).differentiableOn (by norm_num)) ?_
    have hgv_ball := hgvRef_ae.symm.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huRef_grad)
    have hgrad_even : ∀ z ∈ ball (0 : E) (R / 4),
        ∇ vRef (reflectHalfSpaceCLM z) = reflectHalfSpaceCLM (∇ vRef z) := fun z hz ↦ by
      have h1 : HasFDerivAt (vRef ∘ reflectHalfSpaceCLM)
          ((fderiv ℝ vRef (reflectHalfSpaceCLM z)).comp reflectHalfSpaceCLM) z :=
        ((hvRef_cd.differentiableOn one_ne_zero _
          (reflectHalfSpaceCLM_mem_ball_iff.mpr hz)).differentiableAt
            (isOpen_ball.mem_nhds (reflectHalfSpaceCLM_mem_ball_iff.mpr hz))).hasFDerivAt.comp z
          reflectHalfSpaceCLM.hasFDerivAt
      have hev : vRef ∘ reflectHalfSpaceCLM =ᶠ[𝓝 z] vRef :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun w hw ↦ hvRef_even w hw
      have hfd := (h1.congr_of_eventuallyEq hev.symm).fderiv
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, ← reflectHalfSpaceCLM_involutive w,
        ← ContinuousLinearMap.comp_apply (f := reflectHalfSpaceCLM), ← hfd,
        ← inner_gradient_left, inner_reflectHalfSpaceCLM]
    filter_upwards [ae_restrict_mem measurableSet_ball, hgv_ball] with z hzB hzG
    let w : E := foldHalfSpace z
    have hw0 : 0 ≤ w 0 := by dsimp only [w]; rw [foldHalfSpace_apply_zero]; exact abs_nonneg _
    have hwB : w ∈ ball (0 : E) (R / 4) := by
      dsimp only [w]; rw [mem_ball_zero_iff, norm_foldHalfSpace]; exact mem_ball_zero_iff.mp hzB
    have hyt : H w ∈ φ.target := hH_tgt4 ⟨w, ⟨hw0, hwB⟩, rfl⟩
    refine chartCovec_injective p₀ (φ.map_target hyt) ?_
    rw [hcov_vLoc w ⟨hw0, hwB⟩]
    have hgrad_w : ∇ vRef w = (fderiv ℝ H w).adjoint
        (chartCovec (n := n) (M := M) p₀ (φ.symm (H w)) (g (φ.symm (H w)))) := by
      by_cases hz0 : 0 ≤ z 0
      · have hwz : w = z := foldHalfSpace_of_nonneg hz0
        rw [hwz, hzG]; simp only [hz0, ↓reduceIte]; rfl
      · have hwz : w = reflectHalfSpaceCLM z := foldHalfSpace_of_neg (lt_of_not_ge hz0)
        rw [hwz, hgrad_even z hzB, hzG]
        simp only [hz0, ↓reduceIte, reflectHalfSpaceCLM_involutive]; rfl
    rw [hgrad_w, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      hcomp_r w (hball4_sub hwB), ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  obtain ⟨L_on, hLon_cd, hLon_eq⟩ := exists_smooth_orthonormal_norm_rep (n := n) (M := M) p₀
  let S₄ : Set E := {z : E | 0 ≤ z 0} ∩ ball (0 : E) (R / 4)
  let S₈ : Set E := {z : E | 0 ≤ z 0} ∩ ball (0 : E) (R / 8)
  let K₈ : Set E := {z : E | 0 ≤ z 0} ∩ closedBall (0 : E) (R / 8)
  have hK₈_comp : IsCompact K₈ :=
    (isCompact_closedBall (0 : E) (R / 8)).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hK₈_S₄ : K₈ ⊆ S₄ := inter_subset_inter_right _ (closedBall_subset_ball (by linarith))
  have hS₈_K₈ : S₈ ⊆ K₈ := inter_subset_inter_right _ ball_subset_closedBall
  have hS₄_uniq : UniqueDiffOn ℝ S₄ := by
    have hr : {z : E | 0 ≤ z 0} = range (𝓡∂ (n + 1)) :=
      (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm
    rw [show S₄ = range (𝓡∂ (n + 1)) ∩ ball 0 (R / 4) by rw [← hr]]
    exact (𝓡∂ (n + 1)).uniqueDiffOn.inter isOpen_ball
  have hS₈_uniq : UniqueDiffOn ℝ S₈ := by
    have hr : {z : E | 0 ≤ z 0} = range (𝓡∂ (n + 1)) :=
      (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm
    rw [show S₈ = range (𝓡∂ (n + 1)) ∩ ball 0 (R / 8) by rw [← hr]]
    exact (𝓡∂ (n + 1)).uniqueDiffOn.inter isOpen_ball
  have hLH_cd : ContDiffOn ℝ 1 (L_on ∘ H) S₄ :=
    (hLon_cd.of_le (by simp)).comp
      ((hH_cd.mono (inter_subset_right.trans hball4_sub)).of_le (by norm_num))
      (fun z hz ↦ hH_tgt4 ⟨z, hz, rfl⟩)
  obtain ⟨M₁, hM₁⟩ := hK₈_comp.exists_bound_of_continuousOn (hLH_cd.continuousOn.mono hK₈_S₄)
  obtain ⟨L₁, hL₁⟩ := hK₈_comp.exists_bound_of_continuousOn
    ((hLH_cd.continuousOn_fderivWithin hS₄_uniq le_rfl).mono hK₈_S₄)
  have hS₈_conv : Convex ℝ S₈ :=
    (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin (n + 1))).isLinear 0).inter
      (convex_ball 0 (R / 8))
  have hLH_lip : ∀ z₁ ∈ S₈, ∀ z₂ ∈ S₈, ‖L_on (H z₁) - L_on (H z₂)‖ ≤ max L₁ 0 * ‖z₁ - z₂‖ := by
    have hdiff : DifferentiableOn ℝ (L_on ∘ H) S₈ :=
      (hLH_cd.differentiableOn one_ne_zero).mono (hS₈_K₈.trans hK₈_S₄)
    have hfder_b : ∀ z ∈ S₈, ‖fderivWithin ℝ (L_on ∘ H) S₈ z‖ ≤ max L₁ 0 := fun z hz ↦ by
      have hfd_eq : fderivWithin ℝ (L_on ∘ H) S₈ z = fderivWithin ℝ (L_on ∘ H) S₄ z :=
        fderivWithin_subset (hS₈_K₈.trans hK₈_S₄) (hS₈_uniq z hz)
          (hLH_cd.differentiableOn one_ne_zero z (hK₈_S₄ (hS₈_K₈ hz)))
      rw [hfd_eq]; exact (hL₁ z (hS₈_K₈ hz)).trans (le_max_left _ _)
    intro z₁ hz₁ z₂ hz₂
    exact hS₈_conv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hfder_b hz₂ hz₁
  have hdHs_cd : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ H.symm (H z)) (ball (0 : E) (R / 4)) :=
    (hHsymm_cd.fderiv_of_isOpen (m := 1) (H.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hH_src))
      (by change ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ); exact_mod_cast (by decide : 1 + 1 ≤ 3))).comp
      ((hH_cd.mono hball4_sub).of_le (by norm_num))
      (fun z hz ↦ ⟨z, hball4_sub hz, rfl⟩)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) (R / 8)).exists_bound_of_continuousOn
    (hdHs_cd.continuousOn.mono (closedBall_subset_ball (by linarith)))
  obtain ⟨L₂, hL₂, -, hdHs_lip⟩ := exists_lip_of_contDiffOn_one_closedBall
    (by positivity : 0 < R / 8) (by linarith : R / 8 < R / 4) hdHs_cd
  let L_tot : E → (E →L[ℝ] E) := fun z ↦ (L_on (H z)).comp (fderiv ℝ H.symm (H z)).adjoint
  have hM₁0 : 0 ≤ max M₁ 0 := le_max_right _ _
  have hM₂0 : 0 ≤ max M₂ 0 := le_max_right _ _
  have hL₁0 : 0 ≤ max L₁ 0 := le_max_right _ _
  have hLtot_b : ∀ z ∈ S₈, ‖L_tot z‖ ≤ max M₁ 0 * max M₂ 0 := fun z hz ↦ by
    calc ‖L_tot z‖ ≤ ‖L_on (H z)‖ * ‖(fderiv ℝ H.symm (H z)).adjoint‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖L_on (H z)‖ * ‖fderiv ℝ H.symm (H z)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ max M₁ 0 * max M₂ 0 :=
          mul_le_mul ((hM₁ z (hS₈_K₈ hz)).trans (le_max_left _ _))
            ((hM₂ z (ball_subset_closedBall hz.2)).trans (le_max_left _ _)) (norm_nonneg _) hM₁0
  have hLtot_l : ∀ z₁ ∈ S₈, ∀ z₂ ∈ S₈,
      ‖L_tot z₁ - L_tot z₂‖ ≤ (max L₁ 0 * max M₂ 0 + max M₁ 0 * L₂) * ‖z₁ - z₂‖ :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
    have hsp : L_tot z₁ - L_tot z₂ =
        (L_on (H z₁) - L_on (H z₂)).comp (fderiv ℝ H.symm (H z₁)).adjoint +
        (L_on (H z₂)).comp ((fderiv ℝ H.symm (H z₁) - fderiv ℝ H.symm (H z₂)).adjoint) := by
      ext w; simp [L_tot, map_sub]
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(L_on (H z₁) - L_on (H z₂)).comp (fderiv ℝ H.symm (H z₁)).adjoint‖ ≤
        max L₁ 0 * ‖z₁ - z₂‖ * max M₂ 0 :=
      calc _ ≤ ‖L_on (H z₁) - L_on (H z₂)‖ * ‖(fderiv ℝ H.symm (H z₁)).adjoint‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖L_on (H z₁) - L_on (H z₂)‖ * ‖fderiv ℝ H.symm (H z₁)‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ max L₁ 0 * ‖z₁ - z₂‖ * max M₂ 0 :=
            mul_le_mul (hLH_lip z₁ hz₁ z₂ hz₂)
              ((hM₂ z₁ (ball_subset_closedBall hz₁.2)).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
    have h2 : ‖(L_on (H z₂)).comp ((fderiv ℝ H.symm (H z₁) - fderiv ℝ H.symm (H z₂)).adjoint)‖ ≤
        max M₁ 0 * (L₂ * ‖z₁ - z₂‖) :=
      calc _ ≤ ‖L_on (H z₂)‖ * ‖(fderiv ℝ H.symm (H z₁) - fderiv ℝ H.symm (H z₂)).adjoint‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖L_on (H z₂)‖ * ‖fderiv ℝ H.symm (H z₁) - fderiv ℝ H.symm (H z₂)‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ max M₁ 0 * (L₂ * ‖z₁ - z₂‖) :=
            mul_le_mul ((hM₁ z₂ (hS₈_K₈ hz₂)).trans (le_max_left _ _))
              (hdHs_lip z₁ hz₁.2 z₂ hz₂.2) (norm_nonneg _) hM₁0
    linarith
  have hgvRef_cont : ContinuousOn (∇ vRef) (closedBall (0 : E) (R / 8)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      ((hvRef_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (closedBall_subset_ball (by linarith)))
  obtain ⟨M_g, hMg⟩ := (isCompact_closedBall (0 : E) (R / 8)).exists_bound_of_continuousOn
    hgvRef_cont
  obtain ⟨C₁, hC₁, hC₁_hold⟩ := exists_chart_norm_grad_holder_of_holder
    (by positivity : 0 < R / 8) hα0 hα1 inter_subset_right
    (mul_nonneg hM₁0 hM₂0) (by positivity) (le_max_right M_g 0)
    hLtot_b hLtot_l
    (fun z hz ↦ (hMg z (ball_subset_closedBall hz.2)).trans (le_max_left _ _))
    (hgvRef_h.mono (inter_subset_right.trans (ball_subset_ball (by linarith))))
  obtain ⟨L_d, hLd, hLip_d⟩ := exists_boundary_chart_lipschitz_riemannianEDist (n := n) (M := M) p₀
    (by positivity : 0 < R / 8) (by linarith : R / 8 < R) hH_src hH_zero hH_tgt hH_cd hHsymm_cd
  refine ⟨U, V, vLoc, C₁ * L_d ^ α, hU_open, hV_open, hp₀V, hVU, hvLoc_cd, hvLoc_ae, hgvLoc_ae,
    by positivity, fun x hx y hy ↦ ?_⟩
  have hmem_S₈ : ∀ {w : M}, w ∈ V →
      H.symm (φ w) ∈ S₈ ∧ φ.symm (H (H.symm (φ w))) = w ∧ H (H.symm (φ w)) = φ w := fun {w} hw ↦ by
    obtain ⟨z, hzB, hzEq⟩ := hw.2
    have hHz : H.symm (φ w) = z := by
      rw [← hzEq, H.left_inv (hball4_src (ball_subset_ball (by linarith) hzB))]
    have hw0 : 0 ≤ (φ w) 0 := by
      have hm := extChartAt_target_subset_range p₀ (φ.map_source hw.1)
      rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hm
    have hz0 : 0 ≤ z 0 := by rw [← hH_zero4 z (ball_subset_ball (by linarith) hzB), hzEq]; exact hw0
    refine ⟨by rw [hHz]; exact ⟨hz0, hzB⟩, ?_, ?_⟩
    · rw [hHz, hzEq, φ.left_inv hw.1]
    · rw [hHz, hzEq]
  obtain ⟨hxS, hxback, hxH⟩ := hmem_S₈ hx
  obtain ⟨hyS, hyback, hyH⟩ := hmem_S₈ hy
  have hnx : ‖mgradient (𝓡∂ (n + 1)) vLoc x‖ = ‖L_tot (H.symm (φ x)) (∇ vRef (H.symm (φ x)))‖ := by
    rw [hLon_eq hx.1]
    have hcov := hcov_vLoc (H.symm (φ x)) (hS₈_K₈.trans hK₈_S₄ <| hxS)
    rw [hxback] at hcov
    dsimp only [L_tot, ContinuousLinearMap.comp_apply]
    rw [hcov, hxH]
  have hny : ‖mgradient (𝓡∂ (n + 1)) vLoc y‖ = ‖L_tot (H.symm (φ y)) (∇ vRef (H.symm (φ y)))‖ := by
    rw [hLon_eq hy.1]
    have hcov := hcov_vLoc (H.symm (φ y)) (hS₈_K₈.trans hK₈_S₄ <| hyS)
    rw [hyback] at hcov
    dsimp only [L_tot, ContinuousLinearMap.comp_apply]
    rw [hcov, hyH]
  rw [hnx, hny]
  calc |‖L_tot (H.symm (φ x)) (∇ vRef (H.symm (φ x)))‖ -
          ‖L_tot (H.symm (φ y)) (∇ vRef (H.symm (φ y)))‖|
      ≤ C₁ * ‖H.symm (φ x) - H.symm (φ y)‖ ^ α := hC₁_hold _ hxS _ hyS
    _ ≤ C₁ * (L_d * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hLip_d x hx y hy) hα0.le) hC₁
    _ = C₁ * L_d ^ α * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
        rw [Real.mul_rpow hLd ENNReal.toReal_nonneg, mul_assoc]

/-- **Global `C^{1,α}` regularity for weak Neumann `p`-Laplace eigenfunctions**: every weak
Neumann `p`-Laplace eigenfunction (`1 < p`) has a unique a.e.-equal global `C^1` representative
`v` solving the eigenpair equation with global Riemannian-distance Hölder bounds on `v` and
`‖mgradient v‖`. -/
theorem exists_global_c1alpha_eigenpair [T2Space M] [ConnectedSpace M]
    {p lam : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {u : M → ℝ}
    (hu : IsWeakNeumannPLaplaceEigenfunction (𝓡∂ (n + 1)) p lam u) :
    ∃ (v : M → ℝ) (α C : ℝ),
      v =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v ∧
      IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v) ∧
      0 < α ∧ α < 1 ∧ 0 ≤ C ∧
      ∀ x y : M,
        |v x - v y| ≤ C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α ∧
        |‖mgradient (𝓡∂ (n + 1)) v x‖ - ‖mgradient (𝓡∂ (n + 1)) v y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := by
  obtain ⟨g, heig⟩ := (isWeakNeumannPLaplaceEigenfunction_iff (𝓡∂ (n + 1)) p lam u).mp hu
  obtain ⟨α, hα0, hα1, hCamp⟩ :=
    TauCeti.PDE.exists_contDiffOn_one_holder_grad_of_weakMetricPLaplace (n := n) hp
  have hloc : ∀ c : M, ∃ (U V : Set M) (vLoc : M → ℝ) (C : ℝ),
      IsOpen U ∧ IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 vLoc U ∧
      vLoc =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U] u ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U,
        mgradient (𝓡∂ (n + 1)) vLoc x = g x) ∧
      0 ≤ C ∧ ∀ x ∈ V, ∀ y ∈ V,
        |‖mgradient (𝓡∂ (n + 1)) vLoc x‖ - ‖mgradient (𝓡∂ (n + 1)) vLoc y‖| ≤
          C * (Manifold.riemannianEDist (𝓡∂ (n + 1)) x y).toReal ^ α := fun c ↦ by
    by_cases hc : c ∈ (𝓡∂ (n + 1)).boundary M
    · exact local_boundary_c1alpha hp hα0 hα1 hCamp heig hc
    · exact local_interior_c1alpha hp hα0 hα1 hCamp heig hc
  choose U V vLoc Cloc hU_open hV_open hcV hVU hvLoc_cd hvLoc_ae hgvLoc_ae hCloc hhold_loc
    using hloc
  let v : M → ℝ := fun x ↦ vLoc x x
  have hglue : ∀ c₁ c₂ : M, EqOn (vLoc c₁) (vLoc c₂) (U c₁ ∩ U c₂) := fun c₁ c₂ ↦ by
    have hae : vLoc c₁ =ᵐ[(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict (U c₁ ∩ U c₂)]
        vLoc c₂ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvLoc_ae c₁),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hvLoc_ae c₂)] with x h1 h2
      exact h1.trans h2.symm
    exact Measure.eqOn_open_of_ae_eq hae ((hU_open c₁).inter (hU_open c₂))
      ((hvLoc_cd c₁).continuousOn.mono inter_subset_left)
      ((hvLoc_cd c₂).continuousOn.mono inter_subset_right)
  have hv_eq_loc : ∀ c : M, EqOn v (vLoc c) (U c) := fun c x hx ↦
    hglue x c ⟨hVU x (hcV x), hx⟩
  have hv_c1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v := fun c ↦
    ((hvLoc_cd c).contMDiffAt ((hU_open c).mem_nhds (hVU c (hcV c)))).congr_of_eventuallyEq
      (Filter.mem_of_superset ((hU_open c).mem_nhds (hVU c (hcV c))) (hv_eq_loc c))
  have hgrad_eq_loc : ∀ c : M, ∀ x ∈ U c,
      mgradient (𝓡∂ (n + 1)) v x = mgradient (𝓡∂ (n + 1)) (vLoc c) x := fun c x hx ↦
    mgradient_congr_of_eventuallyEq (Filter.mem_of_superset ((hU_open c).mem_nhds hx) (hv_eq_loc c))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hcV x⟩)
  let μ := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hv_ae : v =ᵐ[μ] u := by
    have hnull : ∀ c ∈ s, μ (U c ∩ {x | v x ≠ u x}) = 0 := fun c _ ↦ by
      have hae : ∀ᵐ x ∂μ.restrict (U c), v x = u x := by
        filter_upwards [ae_restrict_mem (hU_open c).measurableSet, hvLoc_ae c] with x hx hvu
        rw [hv_eq_loc c hx, hvu]
      rw [ae_iff, Measure.restrict_apply' (hU_open c).measurableSet] at hae
      rwa [inter_comm] at hae
    change ∀ᵐ x ∂μ, v x = u x
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      ((measure_biUnion_null_iff s.countable_toSet).mpr hnull)
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_biUnion hcs ⟨hVU c hxc, hx⟩
  have hg_ae : ∀ᵐ x ∂μ, mgradient (𝓡∂ (n + 1)) v x = g x := by
    have hnull : ∀ c ∈ s, μ (U c ∩ {x | mgradient (𝓡∂ (n + 1)) v x ≠ g x}) = 0 := fun c _ ↦ by
      have hae : ∀ᵐ x ∂μ.restrict (U c), mgradient (𝓡∂ (n + 1)) v x = g x := by
        filter_upwards [ae_restrict_mem (hU_open c).measurableSet, hgvLoc_ae c] with x hx hgx
        rw [hgrad_eq_loc c x hx, hgx]
      rw [ae_iff, Measure.restrict_apply' (hU_open c).measurableSet] at hae
      rwa [inter_comm] at hae
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      ((measure_biUnion_null_iff s.countable_toSet).mpr hnull)
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_biUnion hcs ⟨hVU c hxc, hx⟩
  have heig_v : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam v (mgradient (𝓡∂ (n + 1)) v) := by
    rw [isWeakNeumannPLaplaceEigenpair_iff]
    obtain ⟨-, hweak⟩ := (isWeakNeumannPLaplaceEigenpair_iff (𝓡∂ (n + 1)) p lam u g).mp heig
    refine ⟨hasWeakMGradientLp_of_contMDiff (zero_lt_one.trans hp) hv_c1, fun φ gφ hφ ↦ ?_⟩
    obtain ⟨hL_int, hR_int, heq_int⟩ := hweak φ gφ hφ
    have hL_ae : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (gφ x)) =ᵐ[μ]
        fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient (𝓡∂ (n + 1)) v x)) (gφ x) :=
      hg_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    have hR_ae : (fun x ↦ signedPower p (u x) * φ x) =ᵐ[μ]
        fun x ↦ signedPower p (v x) * φ x :=
      hv_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    exact ⟨hL_int.congr hL_ae, hR_int.congr hR_ae, by
      rw [← integral_congr_ae hL_ae, ← integral_congr_ae hR_ae, heq_int]⟩
  obtain ⟨L_v, hLv, hLip_v⟩ := exists_lipschitz_riemannianEDist_of_contMDiff (n := n) (M := M) hv_c1
  obtain ⟨C_v, hCv, hHold_v⟩ := exists_global_holder_riemannianEDist_of_lipschitz (n := n) (M := M)
    hLv hα0 hα1.le (fun x y ↦ by simpa only [Real.norm_eq_abs] using hLip_v x y)
  have hnorm_cont : Continuous (fun x : M ↦ ‖mgradient (𝓡∂ (n + 1)) v x‖) :=
    continuous_norm_mgradient hv_c1
  obtain ⟨C_g, hCg, hHold_g⟩ := exists_global_holder_riemannianEDist_of_cover (n := n) (M := M)
    s (fun c _ ↦ hV_open c)
    (fun x ↦ by obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs (mem_univ x)); exact ⟨c, hcs, hxc⟩)
    hnorm_cont hα0 fun c _ ↦
      ⟨Cloc c, hCloc c, fun x hx y hy ↦ by
        rw [hgrad_eq_loc c x (hVU c hx), hgrad_eq_loc c y (hVU c hy)]
        exact hhold_loc c x hx y hy⟩
  let C : ℝ := max C_v C_g
  refine ⟨v, α, C, hv_ae, hv_c1, heig_v, hα0, hα1, le_trans hCv (le_max_left _ _),
    fun x y ↦ ⟨?_, ?_⟩⟩
  · exact (hHold_v x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hHold_g x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end GlobalC1Alpha

end TauCeti.Manifold

end
