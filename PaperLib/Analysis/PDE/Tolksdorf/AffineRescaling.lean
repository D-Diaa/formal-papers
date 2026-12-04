/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Affine Rescaling and Weak $p$-Laplace Equation on Euclidean Balls

This module records the measure-theoretic and Sobolev rescaling lemmas reducing weak solutions of
$-\Delta_p u = f$ on an arbitrary Euclidean ball $B_R(x_0) \subseteq \mathbb{R}^N$ to the unit
ball $B_1(0)$.

## Main results

* `PaperLib.NonlinearPotentialPDE.setIntegral_comp_affine_ball`: affine change of variables
  for set integrals over concentric balls $B_r(0) \mapsto B_{Rr}(x_0)$.
* `PaperLib.NonlinearPotentialPDE.map_affine_ball_ac`: absolute continuity of the forward affine
  pushforward from $B_1(0)$ to $B_R(x_0)$.
* `PaperLib.NonlinearPotentialPDE.map_inv_affine_ball_ac`: absolute continuity of the inverse
  affine pushforward from $B_{Rr}(x_0)$ to $B_r(0)$.
* `PaperLib.NonlinearPotentialPDE.pLaplace_affine_rescale_ball`: Sobolev rescaling of weak
  solutions of $-\Delta_p u = f$ from $B_R(x_0)$ to $B_1(0)$ with $(p - 1)$-homogeneous source
  scaling.

## References

* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*,
  J. Differential Equations 51 (1984), no. 1, 126--150.
* W. P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics, vol. 120,
  Springer-Verlag, New York, 1989.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace Pointwise

namespace PaperLib.NonlinearPotentialPDE

/-- Affine change of variables for Lebesgue set integrals from $B_r(0)$ to $B_{Rr}(x_0)$. -/
theorem setIntegral_comp_affine_ball {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {R r : ℝ}
    (hR : 0 < R) (_hr : 0 ≤ r) (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, g (x₀ + R • z) =
      (R ^ N)⁻¹ * ∫ x in ball x₀ (R * r), g x := by
  let E := EuclideanSpace ℝ (Fin N)
  have h1 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E))
    (fun y ↦ g (x₀ + y)) (ball (0 : E) r) hR
  simp only [E, finrank_euclideanSpace_fin, smul_eq_mul] at h1
  have hsmul_ball : R • ball (0 : E) r = ball (0 : E) (R * r) := by
    ext y
    simp only [mem_smul_set, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_lt_mul_of_pos_left hz hR
    · intro hy
      refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      exact (inv_mul_lt_iff₀ hR).2 hy
  rw [hsmul_ball] at h1
  have h2 : ∫ y in ball (0 : E) (R * r), g (x₀ + y) = ∫ x in ball x₀ (R * r), g x := by
    have htrans := integral_add_left_eq_self (μ := (volume : Measure E))
      (fun x ↦ Set.indicator (ball x₀ (R * r)) g x) x₀
    have hind_eq : (fun y ↦ Set.indicator (ball x₀ (R * r)) g (x₀ + y)) =
        Set.indicator (ball (0 : E) (R * r)) (fun y ↦ g (x₀ + y)) := by
      ext y
      simp only [Set.indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, ← hind_eq]
    exact htrans
  rw [h2] at h1
  exact h1

/-- Absolute continuity of the pushforward of Lebesgue measure on $B_1(0)$ under the affine map
$z \mapsto x_0 + R z$ into Lebesgue measure on $B_R(x_0)$. -/
theorem map_affine_ball_ac {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R) :
    Measure.map (fun z ↦ x₀ + R • z) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ≪
      volume.restrict (ball x₀ R) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Φ : E → E := fun z ↦ x₀ + R • z
  have hΦ_has : ∀ z : E, HasFDerivAt Φ (R • ContinuousLinearMap.id ℝ E) z := fun z ↦ by
    simpa [Φ] using ((R • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := z)).const_add x₀
  have hΦ_diff : DifferentiableOn ℝ Φ (ball (0 : E) 1) := fun z _ ↦
    (hΦ_has z).differentiableAt.differentiableWithinAt
  have hΦ_inj : InjOn Φ (ball (0 : E) 1) := fun z₁ _ z₂ _ h ↦
    smul_right_injective E hR.ne' (add_left_cancel h)
  have hΦ_maps : MapsTo Φ (ball (0 : E) 1) (ball x₀ R) := fun z hz ↦ by
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [dist_eq_norm]
    simpa [Φ, norm_smul, Real.norm_of_nonneg hR.le] using mul_lt_mul_of_pos_left hz hR
  have hcRN : 0 < R ^ N := pow_pos hR N
  have hΦ_det : ∀ z ∈ ball (0 : E) 1, R ^ N ≤ |(fderiv ℝ Φ z).det| := fun z _ ↦ by
    rw [(hΦ_has z).fderiv]
    change R ^ N ≤ |LinearMap.det (R • LinearMap.id)|
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos hcRN]
  exact Measure.absolutelyContinuous_of_le_smul <|
    MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume isOpen_ball
      hΦ_diff hΦ_inj hΦ_maps hcRN hΦ_det

/-- Absolute continuity of the pushforward of Lebesgue measure on $B_{Rr}(x_0)$ under the inverse
affine map $x \mapsto R^{-1}(x - x_0)$ into Lebesgue measure on $B_r(0)$. -/
theorem map_inv_affine_ball_ac {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {R r : ℝ}
    (hR : 0 < R) (_hr : 0 < r) :
    Measure.map (fun x ↦ R⁻¹ • (x - x₀)) (volume.restrict (ball x₀ (R * r))) ≪
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Ψ : E → E := fun x ↦ R⁻¹ • (x - x₀)
  have hΨ_has : ∀ x : E, HasFDerivAt Ψ (R⁻¹ • ContinuousLinearMap.id ℝ E) x := fun x ↦ by
    have hΨ_eq : Ψ = fun y ↦ (R⁻¹ • ContinuousLinearMap.id ℝ E) y - R⁻¹ • x₀ :=
      funext fun y ↦ by simp [Ψ, smul_sub]
    rw [hΨ_eq]
    exact ((R⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := x)).sub_const (R⁻¹ • x₀)
  have hΨ_diff : DifferentiableOn ℝ Ψ (ball x₀ (R * r)) := fun x _ ↦
    (hΨ_has x).differentiableAt.differentiableWithinAt
  have hΨ_inj : InjOn Ψ (ball x₀ (R * r)) := fun x₁ _ x₂ _ h ↦
    sub_left_inj.mp (smul_right_injective E (inv_ne_zero hR.ne') h)
  have hΨ_maps : MapsTo Ψ (ball x₀ (R * r)) (ball (0 : E) r) := fun x hx ↦ by
    simp only [mem_ball, dist_zero_right] at hx ⊢
    rw [dist_eq_norm] at hx
    simpa [Ψ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)] using
      (inv_mul_lt_iff₀ hR).2 hx
  have hcRN : 0 < (R⁻¹) ^ N := pow_pos (inv_pos.2 hR) N
  have hΨ_det : ∀ x ∈ ball x₀ (R * r), (R⁻¹) ^ N ≤ |(fderiv ℝ Ψ x).det| := fun x _ ↦ by
    rw [(hΨ_has x).fderiv]
    change (R⁻¹) ^ N ≤ |LinearMap.det (R⁻¹ • LinearMap.id)|
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos hcRN]
  exact Measure.absolutelyContinuous_of_le_smul <|
    MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume isOpen_ball
      hΨ_diff hΨ_inj hΨ_maps hcRN hΨ_det

/-- Affine rescaling of weak solutions of $-\Delta_p u = f$ from $B_R(x_0)$ to the unit ball
$B_1(0)$ with amplitude factor $c > 0$. -/
theorem pLaplace_affine_rescale_ball {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R c M_f : ℝ}
    (hR : 0 < R) (hc : 0 < c) (_hMf : 0 ≤ M_f) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball x₀ R)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f)
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hpde : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R,
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in ball x₀ R, f x * φ x) :
    ∃ u₁ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p),
      (W1p.value u₁ =ᵐ[volume.restrict (ball 0 1)]
        fun z ↦ (c * R)⁻¹ * W1p.value u (x₀ + R • z)) ∧
      (W1p.gradient u₁ =ᵐ[volume.restrict (ball 0 1)]
        fun z ↦ c⁻¹ • W1p.gradient u (x₀ + R • z)) ∧
      AEStronglyMeasurable (fun z ↦ (R / c ^ (p - 1)) * f (x₀ + R • z))
        (volume.restrict (ball 0 1)) ∧
      (∀ᵐ z ∂volume.restrict (ball 0 1),
        |(R / c ^ (p - 1)) * f (x₀ + R • z)| ≤ R * M_f / c ^ (p - 1)) ∧
      (∀ ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩, ℝ),
        ∫ z in ball 0 1,
          ⟪pLaplaceVec p (W1p.gradient u₁ z),
            ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) z⟫_ℝ =
        ∫ z in ball 0 1, ((R / c ^ (p - 1)) * f (x₀ + R • z)) * ψ z) := by
  let E := EuclideanSpace ℝ (Fin N)
  let U : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let V : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  let Φ : E → E := fun z ↦ x₀ + R • z
  let Ψ : E → E := fun x ↦ R⁻¹ • (x - x₀)
  have hΦ_has : ∀ z : E, HasFDerivAt Φ (R • ContinuousLinearMap.id ℝ E) z := fun z ↦ by
    simpa [Φ] using ((R • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := z)).const_add x₀
  have hΦ_fderiv : ∀ z : E, fderiv ℝ Φ z = R • ContinuousLinearMap.id ℝ E :=
    fun z ↦ (hΦ_has z).fderiv
  have hΦ_diff : DifferentiableOn ℝ Φ (U : Set E) := fun z _ ↦
    (hΦ_has z).differentiableAt.differentiableWithinAt
  have hΦ_inj : InjOn Φ (U : Set E) := fun z₁ _ z₂ _ h ↦
    smul_right_injective E hR.ne' (add_left_cancel h)
  have hΦ_maps : MapsTo Φ (U : Set E) (V : Set E) := fun z hz ↦ by
    simp only [U, V, Opens.coe_mk, mem_ball, dist_zero_right] at hz ⊢
    rw [dist_eq_norm]
    simpa [Φ, norm_smul, Real.norm_of_nonneg hR.le] using mul_lt_mul_of_pos_left hz hR
  have hΦ_norm : ∀ z ∈ (U : Set E), ‖fderiv ℝ Φ z‖ ≤ R := fun z _ ↦ by
    rw [hΦ_fderiv z, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le
  have hcRN : 0 < R ^ N := pow_pos hR N
  have hΦ_det : ∀ z ∈ (U : Set E), R ^ N ≤ |(fderiv ℝ Φ z).det| := fun z _ ↦ by
    rw [hΦ_fderiv z]
    change R ^ N ≤ |LinearMap.det (R • LinearMap.id)|
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos hcRN]
  let uComp : W1p volume U (ENNReal.ofReal p) :=
    W1p.compL Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm hcRN hΦ_det u
  let u₁ : W1p volume U (ENNReal.ofReal p) := (c * R)⁻¹ • uComp
  have hΦ_cont : Continuous Φ := continuous_const.add (continuous_id.const_smul R)
  have hΨ_cont : Continuous Ψ := (continuous_id.sub continuous_const).const_smul R⁻¹
  have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x ↦ by simp [Φ, Ψ, smul_smul, mul_inv_cancel₀ hR.ne']
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z ↦ by simp [Φ, Ψ, smul_smul, inv_mul_cancel₀ hR.ne']
  have hmap_ac : Measure.map Φ (volume.restrict (ball (0 : E) 1)) ≪ volume.restrict (ball x₀ R) :=
    map_affine_ball_ac hR
  have hu₁_val : W1p.value u₁ =ᵐ[volume.restrict (ball (0 : E) 1)]
      fun z ↦ (c * R)⁻¹ * W1p.value u (Φ z) := by
    have hsm : W1p.value ((c * R)⁻¹ • uComp) = (c * R)⁻¹ • W1p.value uComp := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hcoe : W1p.value u₁ =ᵐ[volume.restrict (ball (0 : E) 1)]
        fun z ↦ (c * R)⁻¹ * W1p.value uComp z := by
      change (W1p.value ((c * R)⁻¹ • uComp) : E → ℝ) =ᵐ[_] _
      rw [hsm]
      filter_upwards [Lp.coeFn_smul (c * R)⁻¹ (W1p.value uComp)] with z hz
      simpa [smul_eq_mul] using hz
    refine hcoe.trans ?_
    filter_upwards [W1p.value_compL_ae Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm
      hcRN hΦ_det u] with z hz
    rw [hz]
  have hu₁_grad : W1p.gradient u₁ =ᵐ[volume.restrict (ball (0 : E) 1)]
      fun z ↦ c⁻¹ • W1p.gradient u (Φ z) := by
    have hsm : W1p.gradient ((c * R)⁻¹ • uComp) = (c * R)⁻¹ • W1p.gradient uComp := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    have hcoe : W1p.gradient u₁ =ᵐ[volume.restrict (ball (0 : E) 1)]
        fun z ↦ (c * R)⁻¹ • W1p.gradient uComp z := by
      change (W1p.gradient ((c * R)⁻¹ • uComp) : E → E) =ᵐ[_] _
      rw [hsm]
      exact Lp.coeFn_smul (c * R)⁻¹ (W1p.gradient uComp)
    filter_upwards [hcoe, W1p.gradient_compL_ae Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps
      hΦ_norm hcRN hΦ_det u] with z hz1 hz2
    rw [hz1, hz2, hΦ_fderiv z, map_smul, ContinuousLinearMap.adjoint_id,
      smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_rev]
    rw [mul_comm R⁻¹ c⁻¹, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
  have hf_comp_meas : AEStronglyMeasurable (fun z ↦ (R / c ^ (p - 1)) * f (Φ z))
      (volume.restrict (ball (0 : E) 1)) :=
    ((hf_meas.mono_ac hmap_ac).comp_aemeasurable hΦ_cont.aemeasurable).const_mul _
  have hf_comp_bdd : ∀ᵐ z ∂volume.restrict (ball (0 : E) 1),
      |(R / c ^ (p - 1)) * f (Φ z)| ≤ R * M_f / c ^ (p - 1) := by
    have hfac_pos : 0 ≤ R / c ^ (p - 1) := div_nonneg hR.le (Real.rpow_nonneg hc.le _)
    filter_upwards [ae_of_ae_map hΦ_cont.aemeasurable (hmap_ac hf_bdd)] with z hz
    rw [abs_mul, abs_of_nonneg hfac_pos]
    exact (mul_le_mul_of_nonneg_left hz hfac_pos).trans_eq (div_mul_eq_mul_div _ _ _)
  refine ⟨u₁, hu₁_val, hu₁_grad, hf_comp_meas, hf_comp_bdd, fun ψ ↦ ?_⟩
  let φ_fun : E → ℝ := fun x ↦ ψ (Ψ x)
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_id.sub contDiff_const).const_smul R⁻¹
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ_fun := ψ.contDiff.comp hΨ_smooth
  let hΦ_homeo : Homeomorph E E :=
    { toFun := Φ, invFun := Ψ, left_inv := hΨΦ, right_inv := hΦΨ,
      continuous_toFun := hΦ_cont, continuous_invFun := hΨ_cont }
  have hφ_tsupp : tsupport φ_fun = Φ '' tsupport (ψ : E → ℝ) := by
    have hsupp : Function.support φ_fun = hΦ_homeo.symm ⁻¹' Function.support (ψ : E → ℝ) := rfl
    rw [tsupport, hsupp, ← hΦ_homeo.symm.preimage_closure, hΦ_homeo.preimage_symm]
    rfl
  have hφ_cpt : HasCompactSupport φ_fun := by
    rw [HasCompactSupport, hφ_tsupp]
    exact ψ.hasCompactSupport.image hΦ_cont
  have hφ_sub : tsupport φ_fun ⊆ (V : Set E) := by
    rw [hφ_tsupp]
    rintro _ ⟨z, hz, rfl⟩
    exact hΦ_maps (ψ.tsupport_subset hz)
  let φ : 𝓓(V, ℝ) := ⟨φ_fun, hφ_smooth, hφ_cpt, hφ_sub⟩
  have hφ_grad : ∀ z : E, ∇ (φ : E → ℝ) (Φ z) = R⁻¹ • ∇ (ψ : E → ℝ) z := fun z ↦ by
    have hψ_diff : DifferentiableAt ℝ (ψ : E → ℝ) z :=
      (ψ.contDiff.differentiable (by simp)).differentiableAt
    have hΨ_has : HasFDerivAt Ψ (R⁻¹ • ContinuousLinearMap.id ℝ E) (Φ z) := by
      have hΨ_eq : Ψ = fun x ↦ (R⁻¹ • ContinuousLinearMap.id ℝ E) x - R⁻¹ • x₀ :=
        funext fun x ↦ by simp [Ψ, smul_sub]
      rw [hΨ_eq]
      exact ((R⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := Φ z)).sub_const (R⁻¹ • x₀)
    have hψ_at : HasFDerivAt (ψ : E → ℝ) (fderiv ℝ (ψ : E → ℝ) z) (Ψ (Φ z)) := by
      rw [hΨΦ z]
      exact hψ_diff.hasFDerivAt
    have hφ_has : HasFDerivAt (φ : E → ℝ)
        ((fderiv ℝ (ψ : E → ℝ) z).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) (Φ z) :=
      hψ_at.comp (Φ z) hΨ_has
    have hgrad_eq : ∇ (φ : E → ℝ) (Φ z) =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (φ : E → ℝ) (Φ z)) := rfl
    rw [hgrad_eq, hφ_has.fderiv]
    have hcomp_eq : (fderiv ℝ (ψ : E → ℝ) z).comp (R⁻¹ • ContinuousLinearMap.id ℝ E) =
        R⁻¹ • fderiv ℝ (ψ : E → ℝ) z := by ext w; simp
    rw [hcomp_eq, map_smul]
    rfl
  have hcov_ball : ∀ g : E → ℝ,
      ∫ z in ball (0 : E) 1, g (Φ z) = (R ^ N)⁻¹ * ∫ x in ball x₀ R, g x := fun g ↦ by
    simpa only [mul_one] using setIntegral_comp_affine_ball hR zero_le_one g
  have hcp_pos : c ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hlhs_ae :
      ∫ z in ball (0 : E) 1, ⟪pLaplaceVec p (W1p.gradient u₁ z), ∇ (ψ : E → ℝ) z⟫_ℝ =
        (R / c ^ (p - 1)) * ∫ z in ball (0 : E) 1,
          ⟪pLaplaceVec p (W1p.gradient u (Φ z)), ∇ (φ : E → ℝ) (Φ z)⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu₁_grad] with z hz
    rw [hz, pLaplaceVec_smul_of_nonneg hp (inv_nonneg.2 hc.le), hφ_grad z,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, Real.inv_rpow hc.le]
    field_simp [hR.ne', hcp_pos]
  have hrhs_eq :
      ∫ z in ball (0 : E) 1, ((R / c ^ (p - 1)) * f (Φ z)) * ψ z =
        (R / c ^ (p - 1)) * ∫ z in ball (0 : E) 1, f (Φ z) * φ (Φ z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    simp [φ, φ_fun, Φ, hΨΦ, mul_assoc]
  rw [hlhs_ae, hrhs_eq,
    hcov_ball (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ),
    hcov_ball (fun x ↦ f x * φ x), hpde φ]

end PaperLib.NonlinearPotentialPDE
