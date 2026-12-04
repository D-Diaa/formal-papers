/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere
public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSubcriticalRigidity

import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSubcriticalRegularity
import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSubcriticalVariational
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Sharp Subcritical Spherical Sobolev Inequalities (`Sᵐ` and `Sᵐ(r)`, `2 ≤ m`)

Let `E` be a real inner product space of dimension `m + 1` with `2 ≤ m`, and let
`S = Metric.sphere (0 : E) 1` carry the unit round metric (`TauCeti.sphereRoundMetric`), Riemannian
volume measure `dV = riemannianVolume (𝓡 m) S`, and normalized uniform probability measure
`μ = TauCeti.sphereProbMeasure m E`.

Combining subcritical variational minimization (`SphereSubcriticalVariational`), `2 ≤ m` smooth
positive elliptic regularity (`SphereSubcriticalRegularity`), Bidaut-Véron–Véron PDE rigidity
(`SphereSubcriticalRigidity`), and the critical-endpoint sharp Sobolev inequality (`Sphere`), this
module establishes **Bidaut-Véron–Véron (1991) Corollary 6.2** — the sharp subcritical and
critical-endpoint Sobolev interpolation inequalities on `Sᵐ` and rescaled spheres `Sᵐ(r)` in every
dimension `2 ≤ m` (including `m = 2`, i.e. `S²`):

1. **Sharp subcritical and critical-endpoint Sobolev inequalities on `Sᵐ` (`2 ≤ m`)**:
   For `1 < p`, `(m - 2 : ℝ) * p ≤ m + 2`, and `0 ≤ s ≤ m / (p - 1)`, every `u ∈ H¹(Sᵐ)` and every
   `C¹`/`C^∞` function `u : Sᵐ → ℝ` satisfies
   `s * |Sᵐ|^((p-1)/(p+1)) * (∫ |u|^(p+1) dV)^(2/(p+1)) ≤ ∫ ‖∇u‖² dV + s * ∫ u² dV`,
   together with the normalized probability-measure form.
2. **Rescaled sharp Sobolev inequalities on `Sᵐ(r)` (`0 < r`)**:
   For `0 ≤ r ^ 2 * s ≤ m / (p - 1)` (in particular for `0 < r ≤ 1` and `0 ≤ s ≤ m / (p - 1)`),
   every `C¹`/`C^∞` function `u : WithMetric (sphereRoundMetricOfRadius r hr) → ℝ` satisfies
   `s * |Sᵐ(r)|^((p-1)/(p+1)) * (∫ |u|^(p+1) dV_r)^(2/(p+1)) ≤ ∫ ‖∇_r u‖² dV_r + s * ∫ u² dV_r`.
3. **Constant saturation and sharpness**:
   Constant functions attain equality for every `r > 0` and `s ≥ 0`; conversely, whenever
   `s > m / ((p - 1) * r ^ 2)`, first-spherical-harmonic perturbations `u_ε(x) = 1 + ε ⟪x, e₀⟫`
   violate the inequality for small `ε > 0`.

## Main declarations

* `TauCeti.Yamabe.sharpSubcriticalSobolev_sphere_H1_volume`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphere_H1_prob`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphere_contMDiff_volume`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphere_smooth_volume`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphere_contMDiff_prob`
* `TauCeti.Yamabe.sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphereOfRadius_smooth_volume`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphereOfRadius_le_one_contMDiff_volume`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphereOfRadius_le_one_smooth_volume`
* `TauCeti.Yamabe.sharpSubcriticalSobolev_sphere_const_eq`,
  `TauCeti.Yamabe.sharpSubcriticalSobolev_sphereOfRadius_const_eq`,
  `TauCeti.Yamabe.exists_sharpSubcriticalSobolev_sphere_counterexample`,
  `TauCeti.Yamabe.exists_sharpSubcriticalSobolev_sphereOfRadius_counterexample`
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti.Manifold
open Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace Laplacian Manifold NNReal

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [Fact (finrank ℝ E = m + 1)]

/-! ### Section 1: Sharp Subcritical & Critical-Endpoint Sobolev Inequality on `Sᵐ` (`2 ≤ m`) -/

/-- Strictly subcritical case `(m - 2) * p < m + 2`, `0 < s ≤ m / (p - 1)` of the sharp spherical
Sobolev inequality (Bidaut-Véron–Véron) on `H¹(Sᵐ)` (`2 ≤ m`): variational minimization, smooth
positive regularity, and rigidity force the minimizer to be constant, identifying the infimum as
`s * |Sᵐ|^((p - 1) / (p + 1))`. -/
private theorem sharpSubcriticalSobolev_sphere_H1_volume_strict (hm : 2 ≤ m) {p s : ℝ}
    (hp1 : 1 < p) (hp_sub : ((m : ℝ) - 2) * p < (m : ℝ) + 2) (hs_pos : 0 < s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) (u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
    s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |SobolevH1.toLp u x| ^ (p + 1)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
      SobolevH1.dirichletForm u u +
        s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  have := nonempty_unitSphere m E
  set μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  set V := riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  obtain ⟨u₀, lam, hlam_pos, hu₀_nn, hu₀_norm, hJ_u₀, hmin, hPDE⟩ :=
    exists_minimizer_subcritical_sphere (E := E) hm hp1 hp_sub hs_pos
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hae0 : (fun x ↦ |SobolevH1.toLp u₀ x| ^ (p + 1)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      rw [h0, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    have hI0 : ∫ x, |SobolevH1.toLp u₀ x| ^ (p + 1) ∂μ = 0 := by
      rw [integral_congr_ae hae0, integral_zero]
    linarith
  obtain ⟨u_rep, hu_sm, hu_ae, hu_pos, hu_pde⟩ :=
    exists_smooth_pos_of_subcritical_weak_pde_sphere hm hp1 hp_sub hlam_pos hu₀_ne hu₀_nn hPDE
  obtain ⟨c, hc_pos, hc_eq⟩ := bvv_rigidity_sphere hm hp1 hp_sub hs_pos hs_le hlam_pos
    hu_sm hu_pos hu_pde
  have hc_pow : c ^ (p + 1) * V = 1 := by
    have hae : (fun x ↦ |SobolevH1.toLp u₀ x| ^ (p + 1)) =ᵐ[μ] fun _ ↦ c ^ (p + 1) :=
      hu_ae.mono fun x hx ↦ by simp [hx, hc_eq x, abs_of_pos hc_pos]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm,
      ← riemannianTotalVolume_def] at hu₀_norm
    exact hu₀_norm
  have hlam_eq : lam = s * V ^ ((p - 1) / (p + 1)) := by
    obtain ⟨x₀⟩ := nonempty_unitSphere m E
    have hpde0 := hu_pde x₀
    have hΔ0 : Manifold.laplaceBeltrami (𝓡 m) u_rep x₀ = 0 := by
      have heq : u_rep = fun _ ↦ c := funext hc_eq
      rw [heq]; exact Manifold.laplaceBeltrami_const (𝓡 m) c x₀
    rw [hΔ0, neg_zero, zero_add, hc_eq x₀] at hpde0
    have hsc : s = lam * c ^ (p - 1) := by
      have hcp : c ^ p = c * c ^ (p - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hc_pos.ne' (p - 1)]; congr 1; ring
      rw [hcp] at hpde0
      exact mul_left_cancel₀ hc_pos.ne' (by linarith)
    have hc_val : c = V ^ (-(1 / (p + 1))) := by
      have h1 : c ^ (p + 1) = V⁻¹ := eq_inv_of_mul_eq_one_left hc_pow
      have h2 := congrArg (fun t : ℝ ↦ t ^ (1 / (p + 1))) h1
      rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel (by linarith : p + 1 ≠ 0),
        Real.rpow_one, ← Real.rpow_neg_one V, ← Real.rpow_mul hV_pos.le] at h2
      simpa only [neg_one_mul] using h2
    have hcp1 : c ^ (p - 1) = V ^ (-((p - 1) / (p + 1))) := by
      rw [hc_val, ← Real.rpow_mul hV_pos.le]; congr 1; ring
    rw [hcp1] at hsc
    have hmul : V ^ (-((p - 1) / (p + 1))) * V ^ ((p - 1) / (p + 1)) = 1 := by
      rw [← Real.rpow_add hV_pos, neg_add_cancel, Real.rpow_zero]
    calc lam = lam * (V ^ (-((p - 1) / (p + 1))) * V ^ ((p - 1) / (p + 1))) := by rw [hmul, mul_one]
      _ = (lam * V ^ (-((p - 1) / (p + 1)))) * V ^ ((p - 1) / (p + 1)) := by ring
      _ = s * V ^ ((p - 1) / (p + 1)) := by rw [← hsc]
  rw [← hlam_eq]
  exact hmin u

/-- Critical-endpoint case `2 < m`, `(m - 2) * p = m + 2`, `0 < s ≤ m / (p - 1)` of the sharp
spherical Sobolev inequality on `H¹(Sᵐ)`, deduced directly from `sharpSobolev_sphere_H1_volume`. -/
private theorem sharpSubcriticalSobolev_sphere_H1_volume_critical (hm : 2 < m) {p s : ℝ}
    (hp_crit : ((m : ℝ) - 2) * p = (m : ℝ) + 2) (hs_pos : 0 < s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) (u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
    s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |SobolevH1.toLp u x| ^ (p + 1)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
      SobolevH1.dirichletForm u u +
        s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  have hm2 : (2 : ℝ) < m := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := sub_pos.mpr hm2
  have hm_pos : (0 : ℝ) < m := by linarith
  have hp_val : p = ((m : ℝ) + 2) / ((m : ℝ) - 2) := eq_div_of_mul_eq hm2_pos.ne' (by linarith)
  have hp_add1 : criticalExponent m = p + 1 := by
    rw [criticalExponent_def, hp_val]; field_simp [hm2_pos.ne']; ring
  have hp_sub1 : p - 1 = 4 / ((m : ℝ) - 2) := by
    rw [hp_val]; field_simp [hm2_pos.ne']; ring
  have hs0_pos : 0 < (m : ℝ) * ((m : ℝ) - 2) / 4 := by positivity
  have hmax_s : (m : ℝ) / (p - 1) = (m : ℝ) * ((m : ℝ) - 2) / 4 := by
    rw [hp_sub1]; field_simp [hm2_pos.ne']
  have hs_le' : s ≤ (m : ℝ) * ((m : ℝ) - 2) / 4 := hmax_s ▸ hs_le
  have hexp_V : (p - 1) / (p + 1) = 2 / (m : ℝ) := by
    rw [← hp_add1, criticalExponent_def, hp_sub1]; field_simp [hm2_pos.ne', hm_pos.ne']; ring
  have hsharp := sharpSobolev_sphere_H1_volume (E := E) hm u
  rw [hp_add1, ← riemannianTotalVolume_sphere (E := E) (by omega)] at hsharp
  set s₀ : ℝ := (m : ℝ) * ((m : ℝ) - 2) / 4
  have hratio_nn : 0 ≤ s / s₀ := div_nonneg hs_pos.le hs0_pos.le
  have hratio_le : s / s₀ ≤ 1 := (div_le_one hs0_pos).mpr hs_le'
  have hmul := mul_le_mul_of_nonneg_left hsharp hratio_nn
  have hs_cancel : s / s₀ * s₀ = s := div_mul_cancel₀ s hs0_pos.ne'
  have hD_nn : 0 ≤ SobolevH1.dirichletForm u u := SobolevH1.dirichletForm_self_nonneg u
  rw [hexp_V]
  calc s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (m : ℝ)) *
        (∫ x, |SobolevH1.toLp u x| ^ (p + 1)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1))
      = (s / s₀) * (s₀ * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (m : ℝ)) *
          (∫ x, |SobolevH1.toLp u x| ^ (p + 1)
            ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1))) := by
        rw [← mul_assoc, ← mul_assoc, hs_cancel]
    _ ≤ (s / s₀) * (SobolevH1.dirichletForm u u +
          s₀ * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := hmul
    _ = (s / s₀) * SobolevH1.dirichletForm u u +
          s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
        rw [mul_add, ← mul_assoc, hs_cancel]
    _ ≤ 1 * SobolevH1.dirichletForm u u +
          s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hratio_le hD_nn) _
    _ = SobolevH1.dirichletForm u u +
          s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by ring

/-- **Sharp subcritical & critical-endpoint Sobolev inequality on `H¹(Sᵐ)` (`2 ≤ m`)**
(Bidaut-Véron–Véron):
For `2 ≤ m`, `1 < p`, `(m - 2) * p ≤ m + 2`, and `0 ≤ s ≤ m / (p - 1)`, every `u ∈ H¹(Sᵐ)`
satisfies
`s * |Sᵐ|^((p - 1) / (p + 1)) * (∫ |u|^(p + 1) dV)^(2 / (p + 1)) ≤ D(u, u) + s * ∫ u² dV`. -/
theorem sharpSubcriticalSobolev_sphere_H1_volume (hm : 2 ≤ m) {p s : ℝ}
    (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2) (hs_nn : 0 ≤ s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) (u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
    s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |SobolevH1.toLp u x| ^ (p + 1)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
      SobolevH1.dirichletForm u u +
        s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  rcases eq_or_lt_of_le hs_nn with rfl | hs_pos
  · simp only [zero_mul, add_zero]
    exact SobolevH1.dirichletForm_self_nonneg u
  · rcases lt_or_eq_of_le hp_le with hp_sub | hp_crit
    · exact sharpSubcriticalSobolev_sphere_H1_volume_strict hm hp1 hp_sub hs_pos hs_le u
    · have hm2 : 2 < m := by
        by_contra hle
        have hm_eq : m = 2 := by omega
        subst hm_eq
        norm_num at hp_crit
      exact sharpSubcriticalSobolev_sphere_H1_volume_critical hm2 hp_crit hs_pos hs_le u

/-- **Sharp subcritical & critical-endpoint Sobolev inequality on `H¹(Sᵐ)` (`2 ≤ m`)**
in normalized uniform probability-measure form:
`s * (∫ |u|^(p + 1) dμ)^(2 / (p + 1)) ≤ |Sᵐ|⁻¹ * D(u, u) + s * ∫ u² dμ`. -/
theorem sharpSubcriticalSobolev_sphere_H1_prob (hm : 2 ≤ m) {p s : ℝ}
    (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2) (hs_nn : 0 ≤ s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) (u : SobolevH1 (𝓡 m) (sphere (0 : E) 1)) :
    s * (∫ x, |SobolevH1.toLp u x| ^ (p + 1) ∂sphereProbMeasure m E) ^ (2 / (p + 1)) ≤
      (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1))⁻¹ * SobolevH1.dirichletForm u u +
        s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂sphereProbMeasure m E := by
  have := nonempty_unitSphere m E
  set V := riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  have hvol := sharpSubcriticalSobolev_sphere_H1_volume hm hp1 hp_le hs_nn hs_le u
  rw [integral_sphereProbMeasure, integral_sphereProbMeasure]
  change s * (V⁻¹ * ∫ x, |SobolevH1.toLp u x| ^ (p + 1)
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
    V⁻¹ * SobolevH1.dirichletForm u u +
      s * (V⁻¹ * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
  have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ (p + 1)
      ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hV_id : (V⁻¹) ^ (2 / (p + 1)) = V⁻¹ * V ^ ((p - 1) / (p + 1)) := by
    rw [← Real.rpow_neg_one V, ← Real.rpow_mul hV_pos.le, ← Real.rpow_add hV_pos]
    congr 1; field_simp [(by linarith : p + 1 ≠ 0)]; ring
  rw [Real.mul_rpow (inv_nonneg.mpr hV_pos.le) hnn, hV_id]
  have hmul := mul_le_mul_of_nonneg_left hvol (inv_nonneg.mpr hV_pos.le)
  change V⁻¹ * (s * V ^ ((p - 1) / (p + 1)) *
      (∫ x, |SobolevH1.toLp u x| ^ (p + 1)
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1))) ≤
    V⁻¹ * (SobolevH1.dirichletForm u u +
      s * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) at hmul
  linarith

/-- **Sharp subcritical & critical-endpoint Sobolev inequality on `C^∞(Sᵐ)` (`2 ≤ m`)**
in Riemannian volume form (Bidaut-Véron–Véron). -/
theorem sharpSubcriticalSobolev_sphere_smooth_volume (hm : 2 ≤ m) {p s : ℝ}
    (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2) (hs_nn : 0 ≤ s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u) :
    s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
        s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  let u_sm : C^∞⟮𝓡 m, sphere (0 : E) 1; ℝ⟯ := ⟨u, hu⟩
  have hH1 := sharpSubcriticalSobolev_sphere_H1_volume hm hp1 hp_le hs_nn hs_le
    (SobolevH1.ofSmooth u_sm)
  have hae := SobolevH1.toLp_ofSmooth_ae_eq u_sm
  have h1 : ∫ x, |SobolevH1.toLp (SobolevH1.ofSmooth u_sm) x| ^ (p + 1)
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      ∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_congr_ae (hae.mono fun x hx ↦ by simp [u_sm, hx])
  have h2 : ∫ x, (SobolevH1.toLp (SobolevH1.ofSmooth u_sm) x) ^ 2
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) =
      ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_congr_ae (hae.mono fun x hx ↦ by simp [u_sm, hx])
  have h3 : SobolevH1.dirichletForm (SobolevH1.ofSmooth u_sm) (SobolevH1.ofSmooth u_sm) =
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
    rw [SobolevH1.dirichletForm_ofSmooth]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
  rwa [h1, h2, h3] at hH1

/-- Every `C¹` function `u : Sᵐ → ℝ` can be approximated uniformly in `C¹` by smooth functions
`u_k : Sᵐ → ℝ`: extend `u` radially to a compactly supported `C¹` function on `E` supported in the
annulus `1/2 < ‖x‖ < 3/2`, convolve with a shrinking normalized smooth bump on `E`, and restrict
back to `Sᵐ`. -/
private theorem exists_smooth_c1_approx_sphere {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u) :
    ∃ seq : ℕ → sphere (0 : E) 1 → ℝ,
      (∀ k, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (seq k)) ∧
      TendstoUniformly seq u atTop ∧
      TendstoUniformly (fun k x ↦ ‖Manifold.mgradient (𝓡 m) (seq k) x‖)
        (fun x ↦ ‖Manifold.mgradient (𝓡 m) u x‖) atTop := by
  classical
  let _ : IsManifold (𝓡 m) 1 (sphere (0 : E) 1) := IsManifold.of_le (n := ω) (by simp)
  let _ : IsManifold (𝓡 m) ∞ (sphere (0 : E) 1) := IsManifold.of_le (n := ω) (by simp)
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let U : E → ℝ := fun x ↦
    if hx : x = 0 then 0
    else χ ‖x‖ * u ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2
      (NormedSpace.norm_normalize_eq_one_iff.2 hx)⟩
  have hU_eq_sphere : ∀ x : sphere (0 : E) 1, U (x : E) = u x := fun x ↦ by
    have hnx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hne : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hnorm : NormedSpace.normalize (x : E) = (x : E) := by
      simp [NormedSpace.normalize, hnx]
    dsimp only [U]
    rw [dite_eq_right hne, hnx, χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num)),
      one_mul]
    congr 1
    exact Subtype.ext hnorm
  have hU_zero_ball : ∀ x ∈ ball (0 : E) (1 / 2), U x = 0 := fun x hx ↦ by
    by_cases h0 : x = 0
    · dsimp only [U]; exact dite_eq_left h0
    · dsimp only [U]; rw [dite_eq_right h0]
      have hx' : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx
      have hdist : 1 / 2 ≤ dist ‖x‖ (1 : ℝ) := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      rw [χ.zero_of_le_dist hdist, zero_mul]
  have hU_zero_out : ∀ x, 3 / 2 ≤ ‖x‖ → U x = 0 := fun x hx ↦ by
    have hne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
    dsimp only [U]; rw [dite_eq_right hne]
    have hdist : 1 / 2 ≤ dist ‖x‖ (1 : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    rw [χ.zero_of_le_dist hdist, zero_mul]
  have hU_c1 : ContDiff ℝ 1 U := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx0 : ‖x‖ < 1 / 2
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx0)) hU_zero_ball)
    · have hne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx0; linarith
      let W : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
      let g : W → ℝ := fun y ↦
        χ ‖(y : E)‖ * u ⟨NormedSpace.normalize (y : E), mem_sphere_zero_iff_norm.2
          (NormedSpace.norm_normalize_eq_one_iff.2 y.2)⟩
      have hg_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 g := by
        have hnorm_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y : W ↦ ‖(y : E)‖) := fun y ↦
          ((contDiffAt_norm ℝ y.2).of_le le_top).contMDiffAt.comp y
            (contMDiff_subtype_val.contMDiffAt)
        exact (((χ.contDiff (n := (1 : ℕ∞))).contMDiff).comp hnorm_cd).mul
          (hu.comp (contMDiff_normalize_sphere (E := E) (n := m) (m := 1)))
      have hU_ext : U = Subtype.val.extend g 0 := funext fun z ↦ by
        by_cases hz : z = 0
        · subst hz
          have hnot : (0 : E) ∉ range (Subtype.val : W → E) := by
            rintro ⟨⟨w, hw⟩, hw0⟩; exact hw hw0
          rw [Function.extend_apply' _ _ _ hnot]; dsimp only [U]; exact dite_eq_left rfl
        · have hzW : z ∈ ({0}ᶜ : Set E) := hz
          simpa only [U, g, dite_eq_right hz] using
            (Subtype.val_injective.extend_apply g 0 (⟨z, hzW⟩ : W)).symm
      rw [hU_ext]
      exact ((hg_cd ⟨x, hne⟩).extend_subtypeVal 0).contDiffAt
  have hU_cs : HasCompactSupport U :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (3 / 2))
      fun x hx ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hlt
        exact hx (hU_zero_out x (le_of_not_ge hlt))
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith⟩
  have hρ_tendsto : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let Uk : ℕ → E → ℝ := fun k ↦
    (ρ k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] U
  have hUk_sm : ∀ k, ContDiff ℝ ∞ (Uk k) := fun k ↦
    ((ρ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).contDiff_normed hU_c1.continuous.locallyIntegrable
  have hUk_unif : TendstoUniformly Uk U atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tendsto
      (hU_cs.uniformContinuous_of_continuous hU_c1.continuous)
  have hUk_fderiv_eq : ∀ k (x : E),
      fderiv ℝ (Uk k) x =
        ((ρ k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fderiv ℝ U)) x := fun k x ↦ by
    ext v
    have h1 := hU_cs.fderiv_convolution_right_apply (μ := (volume : Measure E))
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ k).continuous_normed (μ := volume)).locallyIntegrable hU_c1 x v
    have h2 : ((ρ k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y ↦ fderiv ℝ U y v) x =
        (((ρ k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fderiv ℝ U) x) v := by
      have hex := ((ρ k).hasCompactSupport_normed (μ := volume))
        |>.convolutionExists_left_of_continuous_right
          (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).integrable_normed (μ := volume)).locallyIntegrable
          (hU_c1.continuous_fderiv one_ne_zero) x
      rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hex.integrable]
      exact integral_congr_ae (.of_forall fun _ ↦ rfl)
    exact h1.trans h2
  have hUk_fderiv_unif : TendstoUniformly (fun k ↦ fderiv ℝ (Uk k)) (fderiv ℝ U) atTop := by
    have hcs_df : HasCompactSupport (fderiv ℝ U) := hU_cs.fderiv (𝕜 := ℝ)
    have huc_df : UniformContinuous (fderiv ℝ U) :=
      hcs_df.uniformContinuous_of_continuous (hU_c1.continuous_fderiv one_ne_zero)
    have hconv := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tendsto huc_df
    have hfn_eq : (fun k ↦ fderiv ℝ (Uk k)) = fun k ↦
        (ρ k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ U :=
      funext fun k ↦ funext fun x ↦ hUk_fderiv_eq k x
    rwa [hfn_eq]
  let seq : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦ Uk k (x : E)
  refine ⟨seq, fun k ↦ (hUk_sm k).contMDiff.comp (contMDiff_coe_sphere (n := m) (E := E)), ?_, ?_⟩
  · refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hUk_unif ε hε] with k hk x
    simpa only [seq, hU_eq_sphere x] using hk (x : E)
  · refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hUk_fderiv_unif ε hε] with k hk x
    have hdiff_ι : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
      (contMDiff_coe_sphere (n := m) (E := E) (m := 1)).mdifferentiableAt one_ne_zero
    have hmvf_seq : mvfderiv (𝓡 m) (seq k) x =
        (fderiv ℝ (Uk k) (x : E)).comp (mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) x) := by
      ext v
      exact mvfderiv_comp_apply_of_differentiableAt ((hUk_sm k).differentiable (by simp) _)
        hdiff_ι v
    have hmvf_u : mvfderiv (𝓡 m) u x =
        (fderiv ℝ U (x : E)).comp (mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) x) := by
      have heq : u = U ∘ ((↑) : sphere (0 : E) 1 → E) := funext fun y ↦ (hU_eq_sphere y).symm
      rw [heq]; ext v
      exact mvfderiv_comp_apply_of_differentiableAt (hU_c1.differentiable one_ne_zero _) hdiff_ι v
    have hnorm_ι : ‖mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) x‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ← norm_tangentSpace_sphere x v]
    rw [Real.dist_eq, norm_mgradient_eq_norm_mvfderiv, norm_mgradient_eq_norm_mvfderiv]
    have hdiff_le : |‖mvfderiv (𝓡 m) u x‖ - ‖mvfderiv (𝓡 m) (seq k) x‖| ≤
        ‖mvfderiv (𝓡 m) u x - mvfderiv (𝓡 m) (seq k) x‖ := by
      refine abs_sub_le_iff.2 ⟨?_, ?_⟩
      · have h1 := ContinuousLinearMap.opNorm_add_le
          (mvfderiv (𝓡 m) u x - mvfderiv (𝓡 m) (seq k) x) (mvfderiv (𝓡 m) (seq k) x)
        rw [sub_add_cancel] at h1; linarith
      · have h2 := ContinuousLinearMap.opNorm_add_le
          (-(mvfderiv (𝓡 m) u x - mvfderiv (𝓡 m) (seq k) x)) (mvfderiv (𝓡 m) u x)
        rw [ContinuousLinearMap.opNorm_neg, neg_sub, sub_add_cancel] at h2; linarith
    calc |‖mvfderiv (𝓡 m) u x‖ - ‖mvfderiv (𝓡 m) (seq k) x‖|
        ≤ ‖mvfderiv (𝓡 m) u x - mvfderiv (𝓡 m) (seq k) x‖ := hdiff_le
      _ = ‖(fderiv ℝ U (x : E) - fderiv ℝ (Uk k) (x : E)).comp
            (mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) x)‖ := by
          rw [hmvf_u, hmvf_seq, ContinuousLinearMap.sub_comp]
      _ ≤ ‖fderiv ℝ U (x : E) - fderiv ℝ (Uk k) (x : E)‖ *
            ‖mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ U (x : E) - fderiv ℝ (Uk k) (x : E)‖ * 1 :=
          mul_le_mul_of_nonneg_left hnorm_ι (norm_nonneg _)
      _ = dist (fderiv ℝ U (x : E)) (fderiv ℝ (Uk k) (x : E)) := by rw [mul_one, dist_eq_norm]
      _ < ε := hk (x : E)

/-- **Sharp subcritical & critical-endpoint Sobolev inequality on `C¹(Sᵐ)` (`2 ≤ m`)**
in Riemannian volume form. -/
theorem sharpSubcriticalSobolev_sphere_contMDiff_volume (hm : 2 ≤ m) {p s : ℝ}
    (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2) (hs_nn : 0 ≤ s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u) :
    s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
        s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  let _ : IsManifold (𝓡 m) 1 (sphere (0 : E) 1) := IsManifold.of_le (n := ω) (by simp)
  set μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  obtain ⟨seq, hseq_sm, hseq_u, hseq_g⟩ := exists_smooth_c1_approx_sphere hu
  have hstep : ∀ k,
      s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
          (∫ x, |seq k x| ^ (p + 1) ∂μ) ^ (2 / (p + 1)) ≤
        ∫ x, ‖Manifold.mgradient (𝓡 m) (seq k) x‖ ^ 2 ∂μ +
          s * ∫ x, (seq k x) ^ 2 ∂μ :=
    fun k ↦ sharpSubcriticalSobolev_sphere_smooth_volume hm hp1 hp_le hs_nn hs_le (hseq_sm k)
  have hbound_seq : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x : sphere (0 : E) 1,
      |seq k x| ≤ C ∧ ‖Manifold.mgradient (𝓡 m) (seq k) x‖ ≤ C := by
    obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
    obtain ⟨Cg, hCg⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Manifold.continuous_norm_mgradient hu).continuousOn
    refine ⟨max Cu Cg + 1, ?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.1 hseq_u 1 one_pos,
      Metric.tendstoUniformly_iff.1 hseq_g 1 one_pos] with k hku hkg x
    have hux : |u x| ≤ Cu := by simpa only [Real.norm_eq_abs] using hCu x (mem_univ x)
    have hgx : ‖Manifold.mgradient (𝓡 m) u x‖ ≤ Cg :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCg x (mem_univ x))
    have hdu : |u x - seq k x| < 1 := by simpa only [Real.dist_eq] using hku x
    have hdg : |‖Manifold.mgradient (𝓡 m) u x‖ - ‖Manifold.mgradient (𝓡 m) (seq k) x‖| < 1 := by
      simpa only [Real.dist_eq] using hkg x
    refine ⟨?_, ?_⟩
    · have htri : |seq k x| - |u x| ≤ |seq k x - u x| := abs_sub_abs_le_abs_sub (seq k x) (u x)
      rw [abs_sub_comm] at htri
      linarith [le_max_left Cu Cg]
    · linarith [(abs_le.mp hdg.le).1, le_max_right Cu Cg]
  obtain ⟨C, hC⟩ := hbound_seq
  have hlim_p : Tendsto (fun k ↦ ∫ x, |seq k x| ^ (p + 1) ∂μ) atTop
      (𝓝 (∫ x, |u x| ^ (p + 1) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C ^ (p + 1)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦
        ((hseq_sm k).continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
    · filter_upwards [hC] with k hk
      exact Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hk x).1 (by linarith)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x ↦
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).tendsto (u x)).comp
          (hseq_u.tendsto_at x)
  have hlim_2 : Tendsto (fun k ↦ ∫ x, (seq k x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (u x) ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C ^ 2) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ ((hseq_sm k).continuous.pow 2).aestronglyMeasurable
    · filter_upwards [hC] with k hk
      exact Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk x).1 2
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x ↦
        ((continuous_pow 2).tendsto (u x)).comp (hseq_u.tendsto_at x)
  have hlim_g : Tendsto (fun k ↦ ∫ x, ‖Manifold.mgradient (𝓡 m) (seq k) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C ^ 2) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦
        (Manifold.continuous_norm_sq_mgradient ((hseq_sm k).of_le (by simp))).aestronglyMeasurable
    · filter_upwards [hC] with k hk
      exact Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hk x).2 2
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x ↦
        ((continuous_pow 2).tendsto ‖Manifold.mgradient (𝓡 m) u x‖).comp (hseq_g.tendsto_at x)
  have hlim_lhs : Tendsto (fun k ↦
      s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |seq k x| ^ (p + 1) ∂μ) ^ (2 / (p + 1))) atTop
      (𝓝 (s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1) ∂μ) ^ (2 / (p + 1)))) :=
    (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 / (p + 1))).tendsto _).comp
      hlim_p).const_mul _
  have hlim_rhs : Tendsto (fun k ↦
      ∫ x, ‖Manifold.mgradient (𝓡 m) (seq k) x‖ ^ 2 ∂μ + s * ∫ x, (seq k x) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂μ + s * ∫ x, (u x) ^ 2 ∂μ)) :=
    hlim_g.add (hlim_2.const_mul s)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hstep)

/-- **Sharp subcritical & critical-endpoint Sobolev inequality on `C¹(Sᵐ)` (`2 ≤ m`)**
in normalized uniform probability-measure form:
`s * (∫ |u|^(p + 1) dμ)^(2 / (p + 1)) ≤ ∫ ‖∇u‖² dμ + s * ∫ u² dμ`. -/
theorem sharpSubcriticalSobolev_sphere_contMDiff_prob (hm : 2 ≤ m) {p s : ℝ}
    (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2) (hs_nn : 0 ≤ s)
    (hs_le : s ≤ (m : ℝ) / (p - 1)) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u) :
    s * (∫ x, |u x| ^ (p + 1) ∂sphereProbMeasure m E) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂sphereProbMeasure m E +
        s * ∫ x, (u x) ^ 2 ∂sphereProbMeasure m E := by
  have := nonempty_unitSphere m E
  set V := riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  have hvol := sharpSubcriticalSobolev_sphere_contMDiff_volume hm hp1 hp_le hs_nn hs_le hu
  rw [integral_sphereProbMeasure, integral_sphereProbMeasure, integral_sphereProbMeasure]
  change s * (V⁻¹ * ∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^
      (2 / (p + 1)) ≤
    V⁻¹ * ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
      s * (V⁻¹ * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
  have hnn : 0 ≤ ∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hV_id : (V⁻¹) ^ (2 / (p + 1)) = V⁻¹ * V ^ ((p - 1) / (p + 1)) := by
    rw [← Real.rpow_neg_one V, ← Real.rpow_mul hV_pos.le, ← Real.rpow_add hV_pos]
    congr 1; field_simp [(by linarith : p + 1 ≠ 0)]; ring
  rw [Real.mul_rpow (inv_nonneg.mpr hV_pos.le) hnn, hV_id]
  have hmul := mul_le_mul_of_nonneg_left hvol (inv_nonneg.mpr hV_pos.le)
  change V⁻¹ * (s * V ^ ((p - 1) / (p + 1)) *
      (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1))) ≤
    V⁻¹ * (∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
      s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) at hmul
  linarith

/-! ### Section 2: Rescaled Sharp Subcritical Sobolev Inequality on `Sᵐ(r)` (`0 < r`) -/

/-- **Rescaled sharp subcritical & critical-endpoint Sobolev inequality on `Sᵐ(r)` (`2 ≤ m`,
`0 < r`)**:
For `1 < p`, `(m - 2) * p ≤ m + 2`, and `0 ≤ r ^ 2 * s ≤ m / (p - 1)`, every `C¹` function
`u : WithMetric (sphereRoundMetricOfRadius r hr) → ℝ` satisfies
`s * |Sᵐ(r)|^((p - 1)/(p + 1)) * (∫ |u|^(p + 1) dV_r)^(2/(p + 1)) ≤ ∫ ‖∇_r u‖² dV_r + s ∫ u² dV_r`.
-/
theorem sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume (hm : 2 ≤ m) {r p s : ℝ}
    (hr : 0 < r) (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2)
    (hs_nn : 0 ≤ s) (hs_le : r ^ 2 * s ≤ (m : ℝ) / (p - 1))
    {u : WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr) → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u) :
    let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
    s * (riemannianTotalVolume (𝓡 m) (WithMetric gS)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS)) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) +
        s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) := by
  dsimp only
  let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
  set u₀ : sphere (0 : E) 1 → ℝ := u ∘ WithMetric.toWithMetric gS
  have hu₀ : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u₀ :=
    hu.comp (WithMetric.contMDiff_toWithMetric (g := gS) (k := 1))
  have hunit := sharpSubcriticalSobolev_sphere_contMDiff_volume (E := E) hm hp1 hp_le
    (mul_nonneg (sq_nonneg r) hs_nn) hs_le hu₀
  have hV_unit : riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1) = roundSphereVolume m :=
    riemannianTotalVolume_sphere (by omega)
  have hV_r : riemannianTotalVolume (𝓡 m) (WithMetric gS) = r ^ m * roundSphereVolume m :=
    riemannianTotalVolume_sphereRoundMetricOfRadius (by omega) hr
  have hint_p : ∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      r ^ m * ∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_sphereRoundMetricOfRadius hr (fun y ↦ |u₀ y| ^ (p + 1))
  have hint_2 : ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      r ^ m * ∫ y, (u₀ y) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_sphereRoundMetricOfRadius hr (fun y ↦ (u₀ y) ^ 2)
  have hint_g : ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      r ^ m * ((r ^ 2)⁻¹ * ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2
        ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
    have hpt : (fun x : WithMetric gS ↦ ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2) =
        fun x ↦ ((r ^ 2)⁻¹ * ‖Manifold.mgradient (𝓡 m) u₀ x.ofWithMetric‖ ^ 2) := funext fun x ↦ by
      simpa only [WithMetric.toWithMetric_ofWithMetric] using
        norm_sq_mgradient_sphereRoundMetricOfRadius hr u x.ofWithMetric
    rw [hpt, integral_sphereRoundMetricOfRadius hr
        (fun y ↦ (r ^ 2)⁻¹ * ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2),
      integral_const_mul]
  rw [hV_r, hint_p, hint_2, hint_g]
  rw [hV_unit] at hunit
  have hrm_pos : 0 < r ^ m := pow_pos hr m
  have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
  have hI_nn : 0 ≤ ∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hS_pos : 0 < roundSphereVolume m := by
    rw [← hV_unit]; have := nonempty_unitSphere m E; exact riemannianTotalVolume_pos
  rw [Real.mul_rpow hrm_pos.le hS_pos.le, Real.mul_rpow hrm_pos.le hI_nn]
  have hrm_comb : (r ^ m) ^ ((p - 1) / (p + 1)) * (r ^ m) ^ (2 / (p + 1)) = r ^ m := by
    rw [← Real.rpow_add hrm_pos,
      show (p - 1) / (p + 1) + 2 / (p + 1) = 1 by field_simp [(by linarith : p + 1 ≠ 0)]; ring,
      Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg hrm_pos.le (inv_nonneg.mpr hr2_pos.le))
  have hLHS : s * ((r ^ m) ^ ((p - 1) / (p + 1)) * (roundSphereVolume m) ^ ((p - 1) / (p + 1))) *
        ((r ^ m) ^ (2 / (p + 1)) *
          (∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1))) =
      r ^ m * (r ^ 2)⁻¹ * (r ^ 2 * s * (roundSphereVolume m) ^ ((p - 1) / (p + 1)) *
        (∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1))) := by
    have h1 : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ hr2_pos.ne'
    calc s * ((r ^ m) ^ ((p - 1) / (p + 1)) * (roundSphereVolume m) ^ ((p - 1) / (p + 1))) *
          ((r ^ m) ^ (2 / (p + 1)) *
            (∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)))
        = ((r ^ m) ^ ((p - 1) / (p + 1)) * (r ^ m) ^ (2 / (p + 1))) *
            (((r ^ 2)⁻¹ * r ^ 2) * s * (roundSphereVolume m) ^ ((p - 1) / (p + 1)) *
              (∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^
                (2 / (p + 1))) := by
            rw [h1]; ring
      _ = _ := by rw [hrm_comb]; ring
  have hRHS : r ^ m * (r ^ 2)⁻¹ *
        (∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
          r ^ 2 * s * ∫ y, (u₀ y) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) =
      r ^ m * ((r ^ 2)⁻¹ *
          ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) +
        s * (r ^ m * ∫ y, (u₀ y) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) := by
    have h1 : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ hr2_pos.ne'
    calc r ^ m * (r ^ 2)⁻¹ *
          (∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
            r ^ 2 * s * ∫ y, (u₀ y) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))
        = r ^ m * ((r ^ 2)⁻¹ *
            ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) +
          ((r ^ 2)⁻¹ * r ^ 2) *
            (s * (r ^ m * ∫ y, (u₀ y) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1))) := by ring
      _ = _ := by rw [h1, one_mul]
  rw [hLHS, ← hRHS]
  exact hmul

/-- Smooth (`C^∞`) specialization of `sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume`. -/
theorem sharpSubcriticalSobolev_sphereOfRadius_smooth_volume (hm : 2 ≤ m) {r p s : ℝ}
    (hr : 0 < r) (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2)
    (hs_nn : 0 ≤ s) (hs_le : r ^ 2 * s ≤ (m : ℝ) / (p - 1))
    {u : WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr) → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u) :
    let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
    s * (riemannianTotalVolume (𝓡 m) (WithMetric gS)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS)) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) +
        s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) :=
  sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume hm hr hp1 hp_le hs_nn hs_le
    (hu.of_le (by simp))

/-- Radius `0 < r ≤ 1` specialization of `sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume`:
when `0 < r ≤ 1`, the hypothesis `0 ≤ s ≤ m / (p - 1)` automatically implies
`r ^ 2 * s ≤ m / (p - 1)`. -/
theorem sharpSubcriticalSobolev_sphereOfRadius_le_one_contMDiff_volume (hm : 2 ≤ m) {r p s : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2)
    (hs_nn : 0 ≤ s) (hs_le : s ≤ (m : ℝ) / (p - 1))
    {u : WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr) → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) 1 u) :
    let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
    s * (riemannianTotalVolume (𝓡 m) (WithMetric gS)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS)) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) +
        s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) :=
  sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume hm hr hp1 hp_le hs_nn
    (calc r ^ 2 * s ≤ 1 ^ 2 * s := mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hr1) hs_nn
      _ = s := by ring
      _ ≤ (m : ℝ) / (p - 1) := hs_le) hu

/-- Smooth (`C^∞`) specialization of
`sharpSubcriticalSobolev_sphereOfRadius_le_one_contMDiff_volume`. -/
theorem sharpSubcriticalSobolev_sphereOfRadius_le_one_smooth_volume (hm : 2 ≤ m) {r p s : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hp1 : 1 < p) (hp_le : ((m : ℝ) - 2) * p ≤ (m : ℝ) + 2)
    (hs_nn : 0 ≤ s) (hs_le : s ≤ (m : ℝ) / (p - 1))
    {u : WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr) → ℝ}
    (hu : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u) :
    s * (riemannianTotalVolume (𝓡 m)
          (WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr))) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1)
          ∂riemannianVolume (𝓡 m)
            (WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr))) ^ (2 / (p + 1)) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2
          ∂riemannianVolume (𝓡 m) (WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr)) +
        s * ∫ x, (u x) ^ 2
          ∂riemannianVolume (𝓡 m)
            (WithMetric (sphereRoundMetricOfRadius (E := E) (n := m) r hr)) :=
  sharpSubcriticalSobolev_sphereOfRadius_le_one_contMDiff_volume hm hr hr1 hp1 hp_le hs_nn hs_le
    (hu.of_le (by simp))

/-! ### Section 3: Constant Saturation and Sharpness Counterexample (`s > m / ((p - 1) * r ^ 2)`) -/

/-- Every constant function `u ≡ c` attains equality in
`sharpSubcriticalSobolev_sphere_contMDiff_volume`. -/
theorem sharpSubcriticalSobolev_sphere_const_eq {p : ℝ} (hp1 : 1 < p) (s c : ℝ) :
    s * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
        (∫ _ : sphere (0 : E) 1, |c| ^ (p + 1)
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) =
      ∫ x : sphere (0 : E) 1, ‖Manifold.mgradient (𝓡 m) (fun _ ↦ c) x‖ ^ 2
          ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
        s * ∫ _ : sphere (0 : E) 1, c ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) := by
  have := nonempty_unitSphere m E
  set V := riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  have hp1_ne : p + 1 ≠ 0 := by linarith
  simp only [Manifold.mgradient_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
    integral_zero, zero_add, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
  rw [Real.mul_rpow hV_pos.le (Real.rpow_nonneg (abs_nonneg c) _),
    ← Real.rpow_mul (abs_nonneg c),
    show (p + 1) * (2 / (p + 1)) = ((2 : ℕ) : ℝ) by push_cast; field_simp [hp1_ne],
    Real.rpow_natCast, sq_abs]
  have hV_comb : V ^ ((p - 1) / (p + 1)) * V ^ (2 / (p + 1)) = V := by
    rw [← Real.rpow_add hV_pos,
      show (p - 1) / (p + 1) + 2 / (p + 1) = 1 by field_simp [hp1_ne]; ring,
      Real.rpow_one]
  calc s * V ^ ((p - 1) / (p + 1)) * (V ^ (2 / (p + 1)) * c ^ 2)
      = s * (V ^ ((p - 1) / (p + 1)) * V ^ (2 / (p + 1))) * c ^ 2 := by ring
    _ = s * (V * c ^ 2) := by rw [hV_comb]; ring

/-- Every constant function `u ≡ c` attains equality in
`sharpSubcriticalSobolev_sphereOfRadius_contMDiff_volume`. -/
theorem sharpSubcriticalSobolev_sphereOfRadius_const_eq (hm : 0 < m) {r p : ℝ} (hr : 0 < r)
    (hp1 : 1 < p) (s c : ℝ) :
    let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
    s * (riemannianTotalVolume (𝓡 m) (WithMetric gS)) ^ ((p - 1) / (p + 1)) *
        (∫ _ : WithMetric gS, |c| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS)) ^
          (2 / (p + 1)) =
      ∫ x : WithMetric gS, ‖Manifold.mgradient (𝓡 m) (fun _ ↦ c) x‖ ^ 2
          ∂riemannianVolume (𝓡 m) (WithMetric gS) +
        s * ∫ _ : WithMetric gS, c ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) := by
  dsimp only
  let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
  have hV_pos : 0 < riemannianTotalVolume (𝓡 m) (WithMetric gS) := by
    rw [riemannianTotalVolume_sphereRoundMetricOfRadius hm hr]
    have := nonempty_unitSphere m E
    have hS : 0 < roundSphereVolume m := by
      rw [← riemannianTotalVolume_sphere (E := E) hm]; exact riemannianTotalVolume_pos
    exact mul_pos (pow_pos hr m) hS
  have hp1_ne : p + 1 ≠ 0 := by linarith
  simp only [Manifold.mgradient_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
    integral_zero, zero_add, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
  set V := riemannianTotalVolume (𝓡 m) (WithMetric gS)
  rw [Real.mul_rpow hV_pos.le (Real.rpow_nonneg (abs_nonneg c) _),
    ← Real.rpow_mul (abs_nonneg c),
    show (p + 1) * (2 / (p + 1)) = ((2 : ℕ) : ℝ) by push_cast; field_simp [hp1_ne],
    Real.rpow_natCast, sq_abs]
  have hV_comb : V ^ ((p - 1) / (p + 1)) * V ^ (2 / (p + 1)) = V := by
    rw [← Real.rpow_add hV_pos,
      show (p - 1) / (p + 1) + 2 / (p + 1) = 1 by field_simp [hp1_ne]; ring,
      Real.rpow_one]
  calc s * V ^ ((p - 1) / (p + 1)) * (V ^ (2 / (p + 1)) * c ^ 2)
      = s * (V ^ ((p - 1) / (p + 1)) * V ^ (2 / (p + 1))) * c ^ 2 := by ring
    _ = s * (V * c ^ 2) := by rw [hV_comb]; ring

/-- Elementary 1D third-order Taylor lower bound for `(1 + t)^(p + 1)` on `[-1/2, 1/2]`. -/
private theorem exists_taylor_cubic_lb_rpow {p : ℝ} (hp1 : 1 < p) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      1 + (p + 1) * t + (p * (p + 1) / 2) * t ^ 2 - M₃ * |t| ^ 3 ≤ (1 + t) ^ (p + 1) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (p + 1)
  let M : ℝ := |(p + 1) * p * (p - 1)| * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))
  refine ⟨M, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < 1 + y := fun y hy ↦ by linarith [hy.1]
  have h0_mem : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by constructor <;> norm_num
  have hconv : Convex ℝ (Icc (-(1 / 2 : ℝ)) (1 / 2)) := convex_Icc _ _
  let h : ℝ → ℝ := fun y ↦ g y - (1 + (p + 1) * y + (p * (p + 1) / 2) * y ^ 2)
  have hh0 : h 0 = 0 := by simp [h, g]
  have hh' : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt h ((p + 1) * (1 + y) ^ p - ((p + 1) + p * (p + 1) * y)) y := fun y hy ↦ by
    have h1 : HasDerivAt g ((p + 1) * (1 + y) ^ p) y := by
      have hd := ((hasDerivAt_id y).const_add (1 : ℝ)).rpow_const (p := p + 1)
        (Or.inl (ht_pos y hy).ne')
      have hexp : p + 1 - 1 = p := by ring
      simpa [g, hexp, mul_one] using hd
    have h2 : HasDerivAt (fun z ↦ 1 + (p + 1) * z + (p * (p + 1) / 2) * z ^ 2)
        ((p + 1) + p * (p + 1) * y) y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ 1 + (p + 1) * z) (p + 1) y := by
        simpa [mul_one] using ((hasDerivAt_id y).const_mul (p + 1)).const_add (1 : ℝ)
      have hquad : HasDerivAt (fun z : ℝ ↦ (p * (p + 1) / 2) * z ^ 2) (p * (p + 1) * y) y := by
        have hq := (hasDerivAt_pow 2 y).const_mul (p * (p + 1) / 2)
        have hv : p * (p + 1) / 2 * ((2 : ℕ) * y ^ (2 - 1)) = p * (p + 1) * y := by
          norm_num; ring
        simpa only [hv] using hq
      exact hlin.add hquad
    exact h1.sub h2
  have hh'' : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun z ↦ (p + 1) * (1 + z) ^ p - ((p + 1) + p * (p + 1) * z))
        ((p + 1) * p * (1 + y) ^ (p - 1) - (p + 1) * p) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z ↦ (p + 1) * (1 + z) ^ p) ((p + 1) * p * (1 + y) ^ (p - 1)) y := by
      simpa [mul_assoc] using (((hasDerivAt_id y).const_add (1 : ℝ)).rpow_const (p := p)
        (Or.inl (ht_pos y hy).ne')).const_mul (p + 1)
    have h2 : HasDerivAt (fun z ↦ (p + 1) + p * (p + 1) * z) ((p + 1) * p) y := by
      have hd := ((hasDerivAt_id y).const_mul (p * (p + 1))).const_add (p + 1)
      have hv : p * (p + 1) * 1 = (p + 1) * p := by ring
      simpa only [id_eq, hv] using hd
    exact h1.sub h2
  have hh''' : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun z ↦ (p + 1) * p * (1 + z) ^ (p - 1) - (p + 1) * p)
        ((p + 1) * p * (p - 1) * (1 + y) ^ (p - 2)) y := fun y hy ↦ by
    have hd := ((((hasDerivAt_id y).const_add (1 : ℝ)).rpow_const (p := p - 1)
      (Or.inl (ht_pos y hy).ne')).const_mul ((p + 1) * p)).sub_const ((p + 1) * p)
    have hexp : p - 1 - 1 = p - 2 := by ring
    simpa [hexp, mul_assoc] using hd
  have hf2_le : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(p + 1) * p * (1 + y) ^ (p - 1) - (p + 1) * p| ≤ M * |y| := fun y hy ↦ by
    have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
      (fun z hz ↦ (hh''' z hz).hasDerivWithinAt) (fun z hz ↦ by
        have h1z : 0 < 1 + z := ht_pos z hz
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1z _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_or_gt (p - 2) 0 with hp2 | hp2
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hz.1]) hp2).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow h1z.le (by linarith [hz.2]) hp2.le).trans
            (le_max_right _ _)) h0_mem hy
    simpa [Real.norm_eq_abs] using hlip
  have hI_sub : ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → Icc (-a) a ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    fun a _ ha z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hf1_le : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(p + 1) * (1 + y) ^ p - ((p + 1) + p * (p + 1) * y)| ≤ M * |y| ^ 2 := fun y hy ↦ by
    have hsub := hI_sub |y| (abs_nonneg y) (abs_le.mpr hy)
    have hlip := (convex_Icc (-|y|) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * |y|)
      (fun z hz ↦ (hh'' z (hsub hz)).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact (hf2_le z (hsub hz)).trans
          (mul_le_mul_of_nonneg_left (abs_le.mpr hz) (by positivity)))
      (⟨by linarith [abs_nonneg y], abs_nonneg y⟩ : (0 : ℝ) ∈ Icc (-|y|) |y|)
      (abs_le.mp le_rfl)
    have hval : (p + 1) * (1 + (0 : ℝ)) ^ p - (p + 1 + p * (p + 1) * 0) = 0 := by simp
    simpa [Real.norm_eq_abs, hval, sq, mul_assoc] using hlip
  have hsub_t := hI_sub |t| (abs_nonneg t) (abs_le.mpr ht)
  have hlip_h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := M * |t| ^ 2)
    (fun z hz ↦ (hh' z (hsub_t hz)).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      have hzt : |z| ≤ |t| := abs_le.mpr hz
      exact (hf1_le z (hsub_t hz)).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg z]) hzt) (by positivity)))
    (⟨by linarith [abs_nonneg t], abs_nonneg t⟩ : (0 : ℝ) ∈ Icc (-|t|) |t|)
    (abs_le.mp le_rfl)
  have hrem : |h t| ≤ M * |t| ^ 3 := by
    simpa [Real.norm_eq_abs, hh0, pow_succ, mul_assoc] using hlip_h
  dsimp only [h, g] at hrem
  linarith [(abs_le.mp hrem).1]

/-- Elementary 1D quadratic lower bound `1 + α y - α y² ≤ (1 + y)^α` for `α ∈ (0, 1)`
and `y ≥ 0`. -/
private theorem rpow_quad_lb_of_nonneg {α y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hy0 : 0 ≤ y) :
    1 + α * y - α * y ^ 2 ≤ (1 + y) ^ α := by
  have hmono : ∀ z ∈ Icc (0 : ℝ) y,
      HasDerivAt (fun w ↦ (1 + w) ^ α - (1 + α * w - α * w ^ 2))
        (α * (1 + z) ^ (α - 1) - (α - 2 * α * z)) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun w ↦ (1 + w) ^ α) (α * (1 + z) ^ (α - 1)) z := by
      have hne : (1 : ℝ) + id z ≠ 0 := by dsimp; linarith [hz.1]
      simpa [mul_comm] using ((hasDerivAt_id z).const_add (1 : ℝ)).rpow_const (Or.inl hne)
    have h2 : HasDerivAt (fun w ↦ 1 + α * w - α * w ^ 2) (α - 2 * α * z) z := by
      have hlin : HasDerivAt (fun w : ℝ ↦ 1 + α * w) α z := by
        simpa [mul_one] using ((hasDerivAt_id z).const_mul α).const_add (1 : ℝ)
      have hquad : HasDerivAt (fun w : ℝ ↦ α * w ^ 2) (2 * α * z) z := by
        have hq := (hasDerivAt_pow 2 z).const_mul α
        have hv : α * ((2 : ℕ) * z ^ (2 - 1)) = 2 * α * z := by norm_num; ring
        simpa only [hv] using hq
      exact hlin.sub hquad
    exact h1.sub h2
  have hderiv_nn : ∀ z ∈ Icc (0 : ℝ) y, 0 ≤ α * (1 + z) ^ (α - 1) - (α - 2 * α * z) := by
    intro z hz
    have h1z : 1 ≤ 1 + z := by linarith [hz.1]
    have hpow_ge : (1 + z) ^ (-1 : ℝ) ≤ (1 + z) ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_le h1z (by linarith)
    have hinv_ge : 1 - z ≤ (1 + z) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ (by linarith [hz.1])]
      nlinarith
    have h_ge : 1 - 2 * z ≤ (1 + z) ^ (α - 1) := by linarith [hz.1]
    nlinarith
  have hmon := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (fun z hz ↦ (hmono z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hmono z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [(hmono z (interior_subset hz)).deriv]
      exact hderiv_nn z (interior_subset hz))
  have h0 := hmon ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  simp only [add_zero, Real.one_rpow, mul_zero, zero_pow two_ne_zero, sub_zero, sub_self] at h0
  linarith

/-- Pure real-algebraic choice of small amplitude `ε > 0` for the second-order expansion of the
Sobolev quotient around `1`. -/
private theorem exists_eps_counterexample_algebra {mR p s' V I₂ M₃ : ℝ}
    (hp1 : 1 < p) (hs_gt : mR / (p - 1) < s') (hs_pos : 0 < s')
    (hV_pos : 0 < V) (hI₂_pos : 0 < I₂) (hM₃_nn : 0 ≤ M₃) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ Ip : ℝ, V + (p * (p + 1) / 2) * I₂ * ε ^ 2 - M₃ * V * ε ^ 3 ≤ Ip →
        ε ^ 2 * (mR * I₂) + s' * (V + ε ^ 2 * I₂) <
          s' * V ^ ((p - 1) / (p + 1)) * Ip ^ (2 / (p + 1)) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set δ : ℝ := (s' * (p - 1) - mR) * I₂
  have hδ_pos : 0 < δ :=
    mul_pos (by have := (div_lt_iff₀ hp1_pos).mp hs_gt; linarith) hI₂_pos
  set B : ℝ := s' * (2 * M₃ * V + p * (p + 1) * I₂ ^ 2 / V) + 1
  have hB_pos : 0 < B := by positivity
  set ε : ℝ := min (1 / 2) (min (δ / (2 * B)) (min (1 / (p * (p + 1) + 1))
    (if M₃ = 0 then 1 else p * (p + 1) * I₂ / (4 * M₃ * V))))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min (div_pos hδ_pos (by linarith))
      (lt_min (by positivity) ?_))
    split_ifs with h0
    · exact one_pos
    · have hM₃_pos : 0 < M₃ := lt_of_le_of_ne hM₃_nn (Ne.symm h0)
      positivity
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_B : ε ≤ δ / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_y1 : ε ≤ 1 / (p * (p + 1) + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  refine ⟨ε, hε_pos, hε_half, fun Ip hLp_lb ↦ ?_⟩
  set y : ℝ := ((p * (p + 1) / 2) * I₂ * ε ^ 2 - M₃ * V * ε ^ 3) / V
  have hy_nn : 0 ≤ y := by
    refine div_nonneg ?_ hV_pos.le
    have hε_M : M₃ * V * ε ≤ (p * (p + 1) / 2) * I₂ / 2 := by
      have hlast : ε ≤ (if M₃ = 0 then 1 else p * (p + 1) * I₂ / (4 * M₃ * V)) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      by_cases h0 : M₃ = 0
      · rw [h0, zero_mul, zero_mul]; positivity
      · rw [ite_eq_right h0] at hlast
        have hM₃_pos : 0 < M₃ := lt_of_le_of_ne hM₃_nn (Ne.symm h0)
        have h1 := mul_le_mul_of_nonneg_left hlast (mul_nonneg hM₃_pos.le hV_pos.le)
        have h2 : M₃ * V * (p * (p + 1) * I₂ / (4 * M₃ * V)) = (p * (p + 1) / 2) * I₂ / 2 := by
          field_simp [hM₃_pos.ne', hV_pos.ne']; ring
        linarith
    have hε_M2 := mul_le_mul_of_nonneg_right hε_M (sq_nonneg ε)
    have hpos_half : 0 ≤ (p * (p + 1) / 2) * I₂ / 2 * ε ^ 2 := by positivity
    linarith
  have hV1y : V * (1 + y) = V + (p * (p + 1) / 2) * I₂ * ε ^ 2 - M₃ * V * ε ^ 3 := by
    dsimp only [y]; field_simp [hV_pos.ne']; ring
  have hrhs_lb : V * (1 + (2 / (p + 1)) * y - (2 / (p + 1)) * y ^ 2) ≤
      V ^ ((p - 1) / (p + 1)) * Ip ^ (2 / (p + 1)) := by
    have hmono := Real.rpow_le_rpow (mul_nonneg hV_pos.le (by linarith))
      (hV1y.symm ▸ hLp_lb) (by positivity : 0 ≤ 2 / (p + 1))
    rw [Real.mul_rpow hV_pos.le (by linarith)] at hmono
    have hV_comb : V ^ ((p - 1) / (p + 1)) * V ^ (2 / (p + 1)) = V := by
      rw [← Real.rpow_add hV_pos,
        show (p - 1) / (p + 1) + 2 / (p + 1) = 1 by field_simp [(by linarith : p + 1 ≠ 0)]; ring,
        Real.rpow_one]
    have hα0 : 0 < 2 / (p + 1) := by positivity
    have hα1 : 2 / (p + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc V * (1 + (2 / (p + 1)) * y - (2 / (p + 1)) * y ^ 2)
        ≤ V * (1 + y) ^ (2 / (p + 1)) :=
          mul_le_mul_of_nonneg_left (rpow_quad_lb_of_nonneg hα0 hα1 hy_nn) hV_pos.le
      _ = V ^ ((p - 1) / (p + 1)) * (V ^ (2 / (p + 1)) * (1 + y) ^ (2 / (p + 1))) := by
          rw [← mul_assoc, hV_comb]
      _ ≤ V ^ ((p - 1) / (p + 1)) * Ip ^ (2 / (p + 1)) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hV_pos.le _)
  have hy_ub : y ≤ (p * (p + 1) / 2) * I₂ * ε ^ 2 / V := by
    dsimp only [y]
    exact div_le_div_of_nonneg_right
      (by linarith [show 0 ≤ M₃ * V * ε ^ 3 by positivity]) hV_pos.le
  have hy2_ub : (2 / (p + 1)) * V * y ^ 2 ≤ (p * (p + 1) * I₂ ^ 2 / V) * ε ^ 3 := by
    have hsq : y ^ 2 ≤ ((p * (p + 1) / 2) * I₂ * ε ^ 2 / V) ^ 2 :=
      sq_le_sq' (by linarith [hy_nn]) hy_ub
    have h1 : (2 / (p + 1)) * V * y ^ 2 ≤
        (2 / (p + 1)) * V * ((p * (p + 1) / 2) * I₂ * ε ^ 2 / V) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : (2 / (p + 1)) * V * ((p * (p + 1) / 2) * I₂ * ε ^ 2 / V) ^ 2 =
        (p ^ 2 * (p + 1) / 2 * I₂ ^ 2 / V) * ε ^ 4 := by
      field_simp [(by linarith : p + 1 ≠ 0), hV_pos.ne']
    have hεp : p * ε ≤ 1 := by
      have h1_lt : p < p * (p + 1) + 1 := by nlinarith
      have hle1 : p / (p * (p + 1) + 1) ≤ 1 := (div_le_one (by positivity)).mpr h1_lt.le
      have := mul_le_mul_of_nonneg_left hε_y1 (by linarith : 0 ≤ p)
      linarith [mul_one_div p (p * (p + 1) + 1)]
    have h4 : p ^ 2 * (p + 1) / 2 * ε ≤ p * (p + 1) := by
      calc p ^ 2 * (p + 1) / 2 * ε = (p * (p + 1) / 2) * (p * ε) := by ring
        _ ≤ (p * (p + 1) / 2) * 1 := mul_le_mul_of_nonneg_left hεp (by positivity)
        _ ≤ p * (p + 1) := by linarith [mul_pos (by linarith : 0 < p) (by linarith : 0 < p + 1)]
    have h3 : (p ^ 2 * (p + 1) / 2 * I₂ ^ 2 / V) * ε ^ 4 ≤
        (p * (p + 1) * I₂ ^ 2 / V) * ε ^ 3 := by
      have h5 : (p ^ 2 * (p + 1) / 2 * I₂ ^ 2 / V) * ε ^ 4 =
          (p ^ 2 * (p + 1) / 2 * ε) * (I₂ ^ 2 / V * ε ^ 3) := by ring
      have h6 : (p * (p + 1) * I₂ ^ 2 / V) * ε ^ 3 =
          (p * (p + 1)) * (I₂ ^ 2 / V * ε ^ 3) := by ring
      rw [h5, h6]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  have hVy_exp : V * ((2 / (p + 1)) * y) = p * I₂ * ε ^ 2 - (2 / (p + 1)) * M₃ * V * ε ^ 3 := by
    dsimp only [y]; field_simp [(by linarith : p + 1 ≠ 0), hV_pos.ne']
  have h2M₃ : (2 / (p + 1)) * M₃ * V * ε ^ 3 ≤ 2 * M₃ * V * ε ^ 3 := by
    have hle : 2 / (p + 1) ≤ 2 := div_le_self zero_le_two (by linarith)
    have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ M₃ * V * ε ^ 3)
    linarith
  have hRHS_fin :
      s' * (V + p * I₂ * ε ^ 2) - B * ε ^ 3 <
        s' * (V ^ ((p - 1) / (p + 1)) * Ip ^ (2 / (p + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hrhs_lb hs_pos.le
    have hlin : V * (1 + (2 / (p + 1)) * y - (2 / (p + 1)) * y ^ 2) =
        V + V * ((2 / (p + 1)) * y) - (2 / (p + 1)) * V * y ^ 2 := by ring
    rw [hlin, hVy_exp] at hmul
    have hsum_le : s' * ((2 / (p + 1)) * M₃ * V * ε ^ 3 + (2 / (p + 1)) * V * y ^ 2) ≤
        s' * (2 * M₃ * V + p * (p + 1) * I₂ ^ 2 / V) * ε ^ 3 := by
      have hadd := mul_le_mul_of_nonneg_left (add_le_add h2M₃ hy2_ub) hs_pos.le
      linarith
    have hB_lt : s' * (2 * M₃ * V + p * (p + 1) * I₂ ^ 2 / V) * ε ^ 3 < B * ε ^ 3 := by
      dsimp only [B]
      have hε3 : 0 < ε ^ 3 := pow_pos hε_pos 3
      linarith
    linarith
  have hgap : B * ε ^ 3 ≤ δ * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hε_B hB_pos.le
    have h2 : B * (δ / (2 * B)) = δ / 2 := by field_simp [hB_pos.ne']
    have h3 : B * ε ≤ δ / 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ε)
    have h5 : δ / 2 * ε ^ 2 ≤ δ * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
    linarith
  dsimp only [δ] at hgap
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the unit round sphere `Sᵐ ⊂ E`, every linear coordinate function `x ↦ ⟪x, e₀⟫` is a first
spherical harmonic with eigenvalue `-m`: `Δ_{Sᵐ}(x ↦ ⟪x, e₀⟫) = -m ⟪x, e₀⟫`. -/
private theorem laplaceBeltrami_inner_sphere_aux (e₀ : E) (x : sphere (0 : E) 1) :
    Manifold.laplaceBeltrami (𝓡 m) (fun y : sphere (0 : E) 1 ↦ inner ℝ (y : E) e₀) x =
      -((m : ℝ) * inner ℝ (x : E) e₀) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ e₀
  have hF : (fun y : sphere (0 : E) 1 ↦ inner ℝ (y : E) e₀) = L ∘ ((↑) : sphere (0 : E) 1 → E) :=
    funext fun y ↦ real_inner_comm e₀ (y : E)
  rw [hF, laplaceBeltrami_comp_coe_sphere (F := L) (p := x) L.contDiff.contDiffAt]
  have hf1 : ∀ z : E, fderiv ℝ L z = L := fun _ ↦ L.fderiv
  have hf2_eq : fderiv ℝ (fderiv ℝ L) = fun _ : E ↦ (0 : E →L[ℝ] E →L[ℝ] ℝ) := by
    have heq : fderiv ℝ L = fun _ : E ↦ L := funext hf1
    rw [heq]; funext z; exact fderiv_const_apply L
  have hf2 : fderiv ℝ (fderiv ℝ L) (x : E) = 0 := congrFun hf2_eq (x : E)
  have hΔ : Δ (L : E → ℝ) (x : E) = 0 := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, hf2]; simp
  rw [hΔ, hf2, zero_apply, zero_apply, hf1]
  have hLx : L (x : E) = inner ℝ (x : E) e₀ := (real_inner_comm e₀ (x : E)).symm
  rw [hLx]
  ring

/-- **Sharpness counterexample on `Sᵐ` (`1 ≤ m`)**: for `1 < p` and `m / (p - 1) < s'`, there
exists a smooth positive perturbation `u₀(x) = 1 + ε ⟪x, e₀⟫` on `Sᵐ` strictly violating the
Sobolev inequality at parameter `s'`. -/
theorem exists_sharpSubcriticalSobolev_sphere_counterexample (hm : 1 ≤ m) {p s' : ℝ}
    (hp1 : 1 < p) (hs_gt : (m : ℝ) / (p - 1) < s') :
    ∃ u₀ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u₀ ∧ (∀ x, 0 < u₀ x) ∧
      ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) +
          s' * ∫ y, (u₀ y) ^ 2 ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1) <
        s' * (riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)) ^ ((p - 1) / (p + 1)) *
          (∫ y, |u₀ y| ^ (p + 1) ∂riemannianVolume (𝓡 m) (sphere (0 : E) 1)) ^ (2 / (p + 1)) := by
  have := nonempty_unitSphere m E
  set μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  set V := riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  have hs_pos : 0 < s' := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have : (0 : ℝ) < (m : ℝ) / (p - 1) := div_pos hm_pos hp1_pos
    linarith
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, ‖e₀‖ = 1 := by
    obtain ⟨x₀⟩ := nonempty_unitSphere m E
    exact ⟨x₀.1, mem_sphere_zero_iff_norm.mp x₀.2⟩
  let φ : sphere (0 : E) 1 → ℝ := fun x ↦ inner ℝ (x : E) e₀
  have hφ_sm : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ :=
    ((innerSL ℝ e₀).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := m) (E := E))).congr
      fun x ↦ real_inner_comm e₀ x.1
  have hφ_bound : ∀ x : sphere (0 : E) 1, |φ x| ≤ 1 := fun x ↦ by
    calc |inner ℝ (x : E) e₀| ≤ ‖(x : E)‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, he₀, mul_one]
  have hφ_mean : ∫ x, φ x ∂μ = 0 := by
    have hdiv := Manifold.integral_laplaceBeltrami_eq_zero (I := 𝓡 m) (hφ_sm.of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ x, -((m : ℝ) * φ x) ∂μ = 0 := by
      rw [← hdiv]
      exact integral_congr_ae (.of_forall fun x ↦ (laplaceBeltrami_inner_sphere_aux e₀ x).symm)
    rw [integral_neg, integral_const_mul, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast (by omega : m ≠ 0))
  set I₂ : ℝ := ∫ x, (φ x) ^ 2 ∂μ
  have hI₂_pos : 0 < I₂ := by
    have hcont : Continuous (fun x : sphere (0 : E) 1 ↦ (φ x) ^ 2) := hφ_sm.continuous.pow 2
    have hnn : ∀ x, 0 ≤ (φ x) ^ 2 := fun _ ↦ sq_nonneg _
    have hne : I₂ ≠ 0 := by
      intro h0
      have hae : (fun x ↦ (φ x) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hnn hcont.integrable_of_compactSpace).mp h0
      have hpt := congrFun (Measure.eq_of_ae_eq hae hcont continuous_const)
        ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩
      dsimp only [φ, Pi.zero_apply] at hpt
      rw [real_inner_self_eq_norm_sq, he₀] at hpt; norm_num at hpt
    exact lt_of_le_of_ne (integral_nonneg hnn) hne.symm
  have hgrad_φ : ∫ x, ‖Manifold.mgradient (𝓡 m) φ x‖ ^ 2 ∂μ = (m : ℝ) * I₂ := by
    have hgreen := Manifold.integral_mul_laplaceBeltrami (I := 𝓡 m)
      (hφ_sm.of_le (by simp)) (HasCompactSupport.of_compactSpace _) (hφ_sm.of_le (by simp))
    have h1 : ∫ x, ‖Manifold.mgradient (𝓡 m) φ x‖ ^ 2 ∂μ =
        ∫ x, inner ℝ (Manifold.mgradient (𝓡 m) φ x) (Manifold.mgradient (𝓡 m) φ x) ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
    have h2 : ∫ x, φ x * Manifold.laplaceBeltrami (𝓡 m) φ x ∂μ = -((m : ℝ) * I₂) := by
      have hpt : ∀ x, φ x * Manifold.laplaceBeltrami (𝓡 m) φ x = -((m : ℝ) * (φ x) ^ 2) :=
        fun x ↦ by rw [laplaceBeltrami_inner_sphere_aux e₀ x]; dsimp only [φ]; ring
      rw [integral_congr_ae (.of_forall hpt), integral_neg, integral_const_mul]
    rw [h1]; linarith
  obtain ⟨M₃, hM₃_nn, hM₃_le⟩ := exists_taylor_cubic_lb_rpow hp1
  obtain ⟨ε, hε_pos, hε_half, hε_alg⟩ :=
    exists_eps_counterexample_algebra hp1 hs_gt hs_pos hV_pos hI₂_pos hM₃_nn
  let u₀ : sphere (0 : E) 1 → ℝ := fun x ↦ 1 + ε * φ x
  have hu₀_sm : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u₀ := contMDiff_const.add (contMDiff_const.mul hφ_sm)
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ by
    have h1 : |ε * φ x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε * |φ x| ≤ (1 / 2) * 1 := mul_le_mul hε_half (hφ_bound x) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := mul_one _
    linarith [(abs_le.mp h1).1]
  refine ⟨u₀, hu₀_sm, hu₀_pos, ?_⟩
  have hgrad_u₀ : ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂μ = ε ^ 2 * ((m : ℝ) * I₂) := by
    have hpt : ∀ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 =
        ε ^ 2 * ‖Manifold.mgradient (𝓡 m) φ y‖ ^ 2 := fun y ↦ by
      have h1 : mgradient (𝓡 m) u₀ y = ε • mgradient (𝓡 m) φ y := by
        have heq : u₀ = (fun _ ↦ (1 : ℝ)) + ε • φ := funext fun _ ↦ rfl
        have hεφ_md : MDifferentiable (𝓡 m) 𝓘(ℝ) (ε • φ) :=
          (hφ_sm.mdifferentiable (by simp)).const_smul ε
        rw [heq, mgradient_add mdifferentiable_const hεφ_md, mgradient_const, zero_add,
          mgradient_smul]
        rfl
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_pow]
    rw [integral_congr_ae (.of_forall hpt), integral_const_mul, hgrad_φ]
  have hi1 : Integrable (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) μ :=
    continuous_const.integrable_of_compactSpace
  have hiφ : Integrable φ μ := hφ_sm.continuous.integrable_of_compactSpace
  have hiφ2 : Integrable (fun y ↦ (φ y) ^ 2) μ :=
    (hφ_sm.continuous.pow 2).integrable_of_compactSpace
  have hL2_u₀ : ∫ y, (u₀ y) ^ 2 ∂μ = V + ε ^ 2 * I₂ := by
    have hpt : ∀ y, (u₀ y) ^ 2 = (1 : ℝ) + (2 * ε) * φ y + ε ^ 2 * (φ y) ^ 2 := fun y ↦ by
      dsimp only [u₀]; ring
    have hi12 : Integrable (fun y ↦ (1 : ℝ) + (2 * ε) * φ y) μ := hi1.add (hiφ.const_mul _)
    rw [integral_congr_ae (.of_forall hpt), integral_add hi12 (hiφ2.const_mul _),
      integral_add hi1 (hiφ.const_mul _), integral_const, integral_const_mul, integral_const_mul,
      hφ_mean, mul_zero, add_zero, smul_eq_mul, mul_one, ← riemannianTotalVolume_def]
  have hLp_lb : V + (p * (p + 1) / 2) * I₂ * ε ^ 2 - M₃ * V * ε ^ 3 ≤
      ∫ y, |u₀ y| ^ (p + 1) ∂μ := by
    have hpt : ∀ y, 1 + (p + 1) * (ε * φ y) + (p * (p + 1) / 2) * (ε * φ y) ^ 2 -
          M₃ * ε ^ 3 ≤ |u₀ y| ^ (p + 1) := fun y ↦ by
      have hmem : ε * φ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp <| by
        rw [abs_mul, abs_of_pos hε_pos]
        calc ε * |φ y| ≤ (1 / 2) * 1 := mul_le_mul hε_half (hφ_bound y) (abs_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
      have h3 : |ε * φ y| ^ 3 ≤ ε ^ 3 := by
        rw [abs_mul, abs_of_pos hε_pos, mul_pow]
        calc ε ^ 3 * |φ y| ^ 3 ≤ ε ^ 3 * 1 ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hφ_bound y) 3)
                (pow_nonneg hε_pos.le 3)
          _ = ε ^ 3 := by ring
      rw [abs_of_pos (hu₀_pos y)]
      linarith [hM₃_le (ε * φ y) hmem, mul_le_mul_of_nonneg_left h3 hM₃_nn]
    have hi_u : Integrable (fun y ↦ |u₀ y| ^ (p + 1)) μ :=
      ((hu₀_sm.continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_compactSpace
    have hi12 : Integrable (fun y ↦ (1 : ℝ) + ((p + 1) * ε) * φ y) μ := hi1.add (hiφ.const_mul _)
    have hi123 : Integrable (fun y ↦ (1 : ℝ) + ((p + 1) * ε) * φ y +
          ((p * (p + 1) / 2) * ε ^ 2) * (φ y) ^ 2) μ := hi12.add (hiφ2.const_mul _)
    have hi_c : Integrable (fun _ : sphere (0 : E) 1 ↦ M₃ * ε ^ 3) μ :=
      continuous_const.integrable_of_compactSpace
    have hi_lb : Integrable (fun y ↦
        ((1 : ℝ) + ((p + 1) * ε) * φ y + ((p * (p + 1) / 2) * ε ^ 2) * (φ y) ^ 2) -
          M₃ * ε ^ 3) μ := hi123.sub hi_c
    have hint_mono := integral_mono hi_lb hi_u fun y ↦ by
      have := hpt y; dsimp only; linarith
    rw [integral_sub hi123 hi_c, integral_add hi12 (hiφ2.const_mul _),
      integral_add hi1 (hiφ.const_mul _), integral_const, integral_const, integral_const_mul,
      integral_const_mul, hφ_mean, mul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_one,
      ← riemannianTotalVolume_def] at hint_mono
    linarith
  rw [hgrad_u₀, hL2_u₀]
  exact hε_alg _ hLp_lb

/-- **Sharpness counterexample on `Sᵐ(r)` (`1 ≤ m`, `0 < r`)**:
For any `1 < p` and any `s > m / ((p - 1) * r ^ 2)`, there exists a smooth strictly positive
function `u` on `Sᵐ(r)` (namely `u(x) = 1 + ε ⟪x, e₀⟫` for small `ε > 0`) that strictly violates
the sharp Sobolev inequality. -/
theorem exists_sharpSubcriticalSobolev_sphereOfRadius_counterexample (hm : 1 ≤ m) {r p s : ℝ}
    (hr : 0 < r) (hp1 : 1 < p) (hs_gt : (m : ℝ) / ((p - 1) * r ^ 2) < s) :
    let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
    ∃ u : WithMetric gS → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
      ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) +
          s * ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) <
        s * (riemannianTotalVolume (𝓡 m) (WithMetric gS)) ^ ((p - 1) / (p + 1)) *
          (∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS)) ^ (2 / (p + 1)) := by
  dsimp only
  let gS := sphereRoundMetricOfRadius (E := E) (n := m) r hr
  have := nonempty_unitSphere m E
  set μ := riemannianVolume (𝓡 m) (sphere (0 : E) 1)
  set V := riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
  have hrm_pos : 0 < r ^ m := pow_pos hr m
  have hs_scaled : (m : ℝ) / (p - 1) < r ^ 2 * s := by
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    rw [div_lt_iff₀ (mul_pos hp1_pos hr2_pos)] at hs_gt
    rw [div_lt_iff₀ hp1_pos]; nlinarith
  obtain ⟨u₀, hu₀_sm, hu₀_pos, hunit_strict⟩ :=
    exists_sharpSubcriticalSobolev_sphere_counterexample (E := E) hm hp1 hs_scaled
  let u : WithMetric gS → ℝ := u₀ ∘ WithMetric.ofWithMetric
  refine ⟨u, hu₀_sm.comp (WithMetric.contMDiff_ofWithMetric (g := gS) (k := ∞)),
    fun x ↦ hu₀_pos x.ofWithMetric, ?_⟩
  have hV_unit : riemannianTotalVolume (𝓡 m) (sphere (0 : E) 1) = roundSphereVolume m :=
    riemannianTotalVolume_sphere (by omega)
  have hV_r : riemannianTotalVolume (𝓡 m) (WithMetric gS) = r ^ m * V := by
    rw [riemannianTotalVolume_sphereRoundMetricOfRadius (by omega) hr, ← hV_unit]
  have hint_p : ∫ x, |u x| ^ (p + 1) ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      r ^ m * ∫ y, |u₀ y| ^ (p + 1) ∂μ :=
    integral_sphereRoundMetricOfRadius hr (fun y ↦ |u₀ y| ^ (p + 1))
  have hint_2 : ∫ x, (u x) ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      r ^ m * ∫ y, (u₀ y) ^ 2 ∂μ :=
    integral_sphereRoundMetricOfRadius hr (fun y ↦ (u₀ y) ^ 2)
  have hint_g : ∫ x, ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2 ∂riemannianVolume (𝓡 m) (WithMetric gS) =
      r ^ m * ((r ^ 2)⁻¹ * ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂μ) := by
    have hpt : (fun x : WithMetric gS ↦ ‖Manifold.mgradient (𝓡 m) u x‖ ^ 2) =
        fun x ↦ ((r ^ 2)⁻¹ * ‖Manifold.mgradient (𝓡 m) u₀ x.ofWithMetric‖ ^ 2) := funext fun x ↦ by
      have h := norm_sq_mgradient_sphereRoundMetricOfRadius hr u x.ofWithMetric
      dsimp only at h
      have hx : WithMetric.toWithMetric gS x.ofWithMetric = x :=
        WithMetric.toWithMetric_ofWithMetric gS x
      have hu_comp : u ∘ WithMetric.toWithMetric gS = u₀ := funext fun _ ↦ rfl
      rwa [hx, hu_comp] at h
    rw [hpt, integral_sphereRoundMetricOfRadius hr
        (fun y ↦ (r ^ 2)⁻¹ * ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2),
      integral_const_mul]
  rw [hV_r, hint_p, hint_2, hint_g]
  have hI_nn : 0 ≤ ∫ y, |u₀ y| ^ (p + 1) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.mul_rpow hrm_pos.le hV_pos.le, Real.mul_rpow hrm_pos.le hI_nn]
  have hrm_comb : (r ^ m) ^ ((p - 1) / (p + 1)) * (r ^ m) ^ (2 / (p + 1)) = r ^ m := by
    rw [← Real.rpow_add hrm_pos,
      show (p - 1) / (p + 1) + 2 / (p + 1) = 1 by field_simp [(by linarith : p + 1 ≠ 0)]; ring,
      Real.rpow_one]
  have hmul := mul_lt_mul_of_pos_left hunit_strict (mul_pos hrm_pos (inv_pos.mpr hr2_pos))
  have h1 : (r ^ 2)⁻¹ * r ^ 2 = 1 := inv_mul_cancel₀ hr2_pos.ne'
  have hLHS : r ^ m * ((r ^ 2)⁻¹ * ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂μ) +
        s * (r ^ m * ∫ y, (u₀ y) ^ 2 ∂μ) =
      r ^ m * (r ^ 2)⁻¹ *
        (∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂μ + r ^ 2 * s * ∫ y, (u₀ y) ^ 2 ∂μ) := by
    calc r ^ m * ((r ^ 2)⁻¹ * ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂μ) +
          s * (r ^ m * ∫ y, (u₀ y) ^ 2 ∂μ)
        = r ^ m * ((r ^ 2)⁻¹ * ∫ y, ‖Manifold.mgradient (𝓡 m) u₀ y‖ ^ 2 ∂μ) +
          ((r ^ 2)⁻¹ * r ^ 2) * (s * (r ^ m * ∫ y, (u₀ y) ^ 2 ∂μ)) := by rw [h1, one_mul]
      _ = _ := by ring
  have hRHS : s * ((r ^ m) ^ ((p - 1) / (p + 1)) * V ^ ((p - 1) / (p + 1))) *
        ((r ^ m) ^ (2 / (p + 1)) * (∫ y, |u₀ y| ^ (p + 1) ∂μ) ^ (2 / (p + 1))) =
      r ^ m * (r ^ 2)⁻¹ *
        (r ^ 2 * s * V ^ ((p - 1) / (p + 1)) * (∫ y, |u₀ y| ^ (p + 1) ∂μ) ^ (2 / (p + 1))) := by
    calc s * ((r ^ m) ^ ((p - 1) / (p + 1)) * V ^ ((p - 1) / (p + 1))) *
          ((r ^ m) ^ (2 / (p + 1)) * (∫ y, |u₀ y| ^ (p + 1) ∂μ) ^ (2 / (p + 1)))
        = ((r ^ m) ^ ((p - 1) / (p + 1)) * (r ^ m) ^ (2 / (p + 1))) *
            (((r ^ 2)⁻¹ * r ^ 2) * s * V ^ ((p - 1) / (p + 1)) *
              (∫ y, |u₀ y| ^ (p + 1) ∂μ) ^ (2 / (p + 1))) := by rw [h1]; ring
      _ = _ := by rw [hrm_comb]; ring
  rw [hLHS, hRHS]
  exact hmul

end TauCeti.Yamabe

end
