/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesWeak
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import PaperLib.Analysis.StokesOseenExterior.SobolevBridge

/-!
# Weak Solenoidal Rotating Oseen Resolvent via Lax--Milgram

This module establishes the $H_0^1(D)$ skew-symmetry and integration-by-parts identities for
convective and rotational drift terms on bounded open sets $D \subset \mathbb{R}^3$, and solves
the weak solenoidal rotating Oseen resolvent problem via the Lax--Milgram theorem on
$(\ker \mathrm{div}_{H_0^1(D)})^2$.

## Main declarations

* `TauCeti.PDE.mulCrossE1L`, `TauCeti.PDE.mulCrossE1L_apply_ae`: bounded multiplication by
  $(e_1 \times x)_k$ on $L^2(D)$.
* `TauCeti.PDE.inner_w1pPartialDerivL_self_eq_zero`,
  `TauCeti.PDE.inner_mulCrossE1_w1pPartialDerivL_self_eq_zero`,
  `TauCeti.PDE.inner_value_w1pPartialDerivL_eq_neg`,
  `TauCeti.PDE.sum_inner_value_w1pPartialDerivL_eq_zero_of_div_zero`,
  `TauCeti.PDE.inner_value_eq_neg_inner_grad_of_test`: $H_0^1(D)$ integration-by-parts and
  skew-symmetry identities.
* `TauCeti.PDE.exists_weak_oseen_solenoidal`: Lax--Milgram existence and energy identity for
  weak solenoidal rotating Oseen resolvent solutions on bounded open domains
  $D \subset \mathbb{R}^3$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology MeasureTheory Metric PaperLib.Analysis.StokesOseenExterior Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ## Section 1: Bounded Multiplication by `(e₁ × x)_k` and `H¹₀(D)` Skew-Symmetry -/

section RealSkewSymmetry

private lemma contDiff_crossE1Euclid3_coord (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ crossE1Euclid3 x k) := by
  fin_cases k
  · exact contDiff_const
  · exact ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff).neg
  · exact (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff

private lemma partialDerivReal_crossE1Euclid3_self (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y : Euclid3 ↦ crossE1Euclid3 y k) x = 0 := by
  fin_cases k
  · exact congrFun (partialDerivReal_const 0 0) x
  · change (fderiv ℝ (fun y : Euclid3 ↦
      (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y) x)
      (EuclideanSpace.single 1 1) = 0
    rw [ContinuousLinearMap.fderiv]; simp
  · change (fderiv ℝ (fun y : Euclid3 ↦
      (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) y) x)
      (EuclideanSpace.single 2 1) = 0
    rw [ContinuousLinearMap.fderiv]; simp

private lemma norm_crossE1Euclid3_coord_le (k : Fin 3) (x : Euclid3) :
    ‖crossE1Euclid3 x k‖ ≤ ‖x‖ := by
  have h1 : ‖crossE1Euclid3 x k‖ ≤ ‖crossE1Euclid3 x‖ := PiLp.norm_apply_le _ k
  exact h1.trans (norm_crossE1Euclid3_le x)

private lemma memLp_mul_crossE1Euclid3_coord {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (k : Fin 3)
    (f : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :
    MemLp (fun x : Euclid3 ↦ crossE1Euclid3 x k * (f : Euclid3 → ℝ) x) 2
      (volume.restrict (D : Set Euclid3)) := by
  obtain ⟨R, hR_sub⟩ := hD_bdd.subset_ball (0 : Euclid3)
  let R' : ℝ := max R 0
  have hmeas : AEStronglyMeasurable (fun x : Euclid3 ↦ crossE1Euclid3 x k * (f : Euclid3 → ℝ) x)
      (volume.restrict (D : Set Euclid3)) :=
    ((contDiff_crossE1Euclid3_coord k).continuous.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  refine ((Lp.memLp f).norm.const_mul R').mono' hmeas ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hxD
  have hxR : ‖x‖ ≤ R' := (mem_ball_zero_iff.mp (hR_sub hxD)).le.trans (le_max_left R 0)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_crossE1Euclid3_coord_le k x).trans hxR) (norm_nonneg _)

/-- Bounded multiplication by `(e₁ × x)_k` on `L²(D; ℝ)` for any bounded open set `D ⊆ ℝ³`. -/
def mulCrossE1L {D : Opens Euclid3} (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (k : Fin 3) :
    Lp ℝ 2 (volume.restrict (D : Set Euclid3)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (D : Set Euclid3)) :=
  let R : ℝ := max (Classical.choose (hD_bdd.subset_ball (0 : Euclid3))) 0
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_mul_crossE1Euclid3_coord hD_bdd k f).toLp
          (fun x ↦ crossE1Euclid3 x k * (f : Euclid3 → ℝ) x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k (f + g)),
          Lp.coeFn_add ((memLp_mul_crossE1Euclid3_coord hD_bdd k f).toLp _)
            ((memLp_mul_crossE1Euclid3_coord hD_bdd k g).toLp _),
          MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k f),
          MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k g),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k (c • f)),
          Lp.coeFn_smul c ((memLp_mul_crossE1Euclid3_coord hD_bdd k f).toLp _),
          MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k f),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    R fun f ↦ by
      have hR_sub := Classical.choose_spec (hD_bdd.subset_ball (0 : Euclid3))
      have hR_nn : 0 ≤ R := le_max_right _ 0
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k f))]
      have hdom : ∀ᵐ x ∂volume.restrict (D : Set Euclid3),
          ‖crossE1Euclid3 x k * (f : Euclid3 → ℝ) x‖ ≤ R * ‖(f : Euclid3 → ℝ) x‖ := by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hxD
        have hxR : ‖x‖ ≤ R := (mem_ball_zero_iff.mp (hR_sub hxD)).le.trans (le_max_left _ 0)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((norm_crossE1Euclid3_coord_le k x).trans hxR)
          (norm_nonneg _)
      have hle : eLpNorm (fun x ↦ crossE1Euclid3 x k * (f : Euclid3 → ℝ) x) 2
            (volume.restrict (D : Set Euclid3)) ≤
          eLpNorm (R • fun x ↦ ‖(f : Euclid3 → ℝ) x‖) 2 (volume.restrict (D : Set Euclid3)) :=
        eLpNorm_mono_ae_real (memLp_mul_crossE1Euclid3_coord hD_bdd k f).aestronglyMeasurable hdom
      have hsmul : eLpNorm (R • fun x ↦ ‖(f : Euclid3 → ℝ) x‖) 2
            (volume.restrict (D : Set Euclid3)) =
          ENNReal.ofReal R * eLpNorm (f : Euclid3 → ℝ) 2 (volume.restrict (D : Set Euclid3)) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hR_nn, eLpNorm_norm]
        exact Lp.aestronglyMeasurable f
      rw [hsmul] at hle
      calc (eLpNorm (fun x ↦ crossE1Euclid3 x k * (f : Euclid3 → ℝ) x) 2
              (volume.restrict (D : Set Euclid3))).toReal
          ≤ (ENNReal.ofReal R * eLpNorm (f : Euclid3 → ℝ) 2
              (volume.restrict (D : Set Euclid3))).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (Lp.memLp f).eLpNorm_ne_top) hle
        _ = R * (eLpNorm (f : Euclid3 → ℝ) 2 (volume.restrict (D : Set Euclid3))).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_nn]

/-- Almost-everywhere pointwise formula for `mulCrossE1L`. -/
theorem mulCrossE1L_apply_ae {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (k : Fin 3)
    (f : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :
    (mulCrossE1L hD_bdd k f : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ crossE1Euclid3 x k * (f : Euclid3 → ℝ) x :=
  MemLp.coeFn_toLp (memLp_mul_crossE1Euclid3_coord hD_bdd k f)

private lemma w1pPartialDerivL_ofTestFunction_ae {D : Opens Euclid3} (k : Fin 3) (φ : 𝓓(D, ℝ)) :
    (w1pPartialDerivL (Ω := D) k (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (D : Set Euclid3)]
      partialDerivReal k (φ : Euclid3 → ℝ) := by
  filter_upwards [w1pPartialDerivL_apply_ae (Ω := D) k (W1p.ofTestFunctionₗ volume D 2 φ),
    TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := D) 2 φ] with x h1 h2
  rw [h1, W1p.gradient_ofTestFunctionₗ, h2, gradient, InnerProductSpace.toDual_symm_apply,
    partialDerivReal_apply]

private lemma isSmoothCompactSupportedOn_of_testFunction {D : Opens Euclid3} (φ : 𝓓(D, ℝ)) :
    IsSmoothCompactSupportedOn (D : Set Euclid3) (φ : Euclid3 → ℝ) :=
  ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩

private lemma partialDerivReal_sq_eq {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin 3)
    (x : Euclid3) :
    partialDerivReal k (fun y ↦ φ y * φ y) x = 2 * (partialDerivReal k φ x * φ x) := by
  have hd := hφ.differentiable (by simp) x
  rw [partialDerivReal_apply, partialDerivReal_apply, fderiv_fun_mul hd hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma continuous_w1p_value (D : Opens Euclid3) :
    Continuous (W1p.value (mu := volume) (Omega := D) (p := 2)) := by
  have heq : (W1p.value (mu := volume) (Omega := D) (p := 2)) =
      (W1p.valueL (mu := volume) (Omega := D) (p := 2)) :=
    funext fun w ↦ (W1p.valueL_apply w).symm
  rw [heq]; exact (W1p.valueL (mu := volume) (Omega := D) (p := 2)).continuous

/-- Skew-symmetry of partial derivatives on `H¹₀(D)`: `⟪∂_k u, u⟫ = 0`. -/
theorem inner_w1pPartialDerivL_self_eq_zero {D : Opens Euclid3} (k : Fin 3)
    {u : W1p volume D 2} (hu : u ∈ w1p0Submodule volume D 2) :
    ⟪w1pPartialDerivL (Ω := D) k u, W1p.value u⟫_ℝ = 0 := by
  have hcl : IsClosed {w : W1p volume D 2 |
      ⟪w1pPartialDerivL (Ω := D) k w, W1p.value w⟫_ℝ = 0} :=
    isClosed_eq ((w1pPartialDerivL (Ω := D) k).continuous.inner (continuous_w1p_value D))
      continuous_const
  refine w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ ?_) hu
  change ⟪w1pPartialDerivL (Ω := D) k (W1p.ofTestFunctionₗ volume D 2 φ),
    W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ = 0
  rw [inner_lp_eq_setIntegral_real]
  have hae : (fun x ↦
      (w1pPartialDerivL (Ω := D) k (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → ℝ) x *
        (W1p.value (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → ℝ) x)
      =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (1 / 2 : ℝ) * partialDerivReal k (fun y ↦ (φ : Euclid3 → ℝ) y * (φ : Euclid3 → ℝ) y)
        x := by
    filter_upwards [w1pPartialDerivL_ofTestFunction_ae k φ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := D) (p := 2) φ] with x h1 h2
    rw [h1, h2, partialDerivReal_sq_eq φ.contDiff k x]
    ring
  have hsq_supp : IsSmoothCompactSupportedOn (D : Set Euclid3)
      (fun y ↦ (φ : Euclid3 → ℝ) y * (φ : Euclid3 → ℝ) y) :=
    ⟨φ.hasCompactSupport.mul_right, φ.contDiff.mul φ.contDiff,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hsq_supp k, mul_zero]

/-- Skew-symmetry of rotational convection on `H¹₀(D)`: `⟪(e₁ × x)_k ∂_k u, u⟫ = 0`. -/
theorem inner_mulCrossE1_w1pPartialDerivL_self_eq_zero {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (k : Fin 3)
    {u : W1p volume D 2} (hu : u ∈ w1p0Submodule volume D 2) :
    ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k u), W1p.value u⟫_ℝ = 0 := by
  have hcl : IsClosed {w : W1p volume D 2 |
      ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k w), W1p.value w⟫_ℝ = 0} :=
    isClosed_eq (((mulCrossE1L hD_bdd k).comp (w1pPartialDerivL (Ω := D) k)).continuous.inner
      (continuous_w1p_value D)) continuous_const
  refine w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ ?_) hu
  change ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (W1p.ofTestFunctionₗ volume D 2 φ)),
    W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ = 0
  rw [inner_lp_eq_setIntegral_real]
  have hprod_deriv : ∀ x : Euclid3,
      partialDerivReal k (fun y ↦ crossE1Euclid3 y k * ((φ : Euclid3 → ℝ) y * (φ : Euclid3 → ℝ) y))
        x = 2 * (crossE1Euclid3 x k * partialDerivReal k (φ : Euclid3 → ℝ) x *
          (φ : Euclid3 → ℝ) x) := fun x ↦ by
    have hc := (contDiff_crossE1Euclid3_coord k).differentiable (by simp) x
    have hs := (φ.contDiff.mul φ.contDiff).differentiable (by simp) x
    have hc0 := partialDerivReal_crossE1Euclid3_self k x
    rw [partialDerivReal_apply] at hc0
    rw [partialDerivReal_apply, fderiv_fun_mul hc hs]
    simp only [add_apply, smul_apply, smul_eq_mul, hc0, mul_zero, add_zero]
    have hsq := partialDerivReal_sq_eq φ.contDiff k x
    rw [partialDerivReal_apply] at hsq
    rw [hsq]; ring
  have hae : (fun x ↦
      (mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k
        (W1p.ofTestFunctionₗ volume D 2 φ)) : Euclid3 → ℝ) x *
        (W1p.value (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → ℝ) x)
      =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (1 / 2 : ℝ) * partialDerivReal k
        (fun y ↦ crossE1Euclid3 y k * ((φ : Euclid3 → ℝ) y * (φ : Euclid3 → ℝ) y)) x := by
    filter_upwards [mulCrossE1L_apply_ae hD_bdd k _,
      w1pPartialDerivL_ofTestFunction_ae k φ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := D) (p := 2) φ] with x h0 h1 h2
    rw [h0, h1, h2, hprod_deriv x]
    ring
  have hsupp : IsSmoothCompactSupportedOn (D : Set Euclid3)
      (fun y ↦ crossE1Euclid3 y k * ((φ : Euclid3 → ℝ) y * (φ : Euclid3 → ℝ) y)) :=
    ⟨(φ.hasCompactSupport.mul_right).mul_left,
      (contDiff_crossE1Euclid3_coord k).mul (φ.contDiff.mul φ.contDiff),
      (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans φ.tsupport_subset⟩
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hsupp k, mul_zero]

/-- Integration by parts between `u ∈ H¹₀(D)` and `Q ∈ H¹(D)`: `⟪u, ∂_j Q⟫ = -⟪∂_j u, Q⟫`. -/
theorem inner_value_w1pPartialDerivL_eq_neg {D : Opens Euclid3} (j : Fin 3)
    {u : W1p volume D 2} (hu : u ∈ w1p0Submodule volume D 2) (Q : W1p volume D 2) :
    ⟪W1p.value u, w1pPartialDerivL (Ω := D) j Q⟫_ℝ =
      -⟪w1pPartialDerivL (Ω := D) j u, W1p.value Q⟫_ℝ := by
  have hcl : IsClosed {w : W1p volume D 2 |
      ⟪W1p.value w, w1pPartialDerivL (Ω := D) j Q⟫_ℝ =
        -⟪w1pPartialDerivL (Ω := D) j w, W1p.value Q⟫_ℝ} :=
    isClosed_eq ((continuous_w1p_value D).inner continuous_const)
      (((w1pPartialDerivL (Ω := D) j).continuous.inner continuous_const).neg)
  refine w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ ?_) hu
  change ⟪W1p.value (W1p.ofTestFunctionₗ volume D 2 φ), w1pPartialDerivL (Ω := D) j Q⟫_ℝ =
    -⟪w1pPartialDerivL (Ω := D) j (W1p.ofTestFunctionₗ volume D 2 φ), W1p.value Q⟫_ℝ
  rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
  have hw := (hasMultiIndexWeakDeriv_of_w1p Q j).2.2 (φ : Euclid3 → ℝ)
    (isSmoothCompactSupportedOn_of_testFunction φ)
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hw
  have hlhs : ∫ x in (D : Set Euclid3),
      (W1p.value (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → ℝ) x *
        (w1pPartialDerivL (Ω := D) j Q : Euclid3 → ℝ) x =
      ∫ x in (D : Set Euclid3), (W1p.gradient Q x j) * (φ : Euclid3 → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := D) (p := 2) φ,
      w1pPartialDerivL_apply_ae (Ω := D) j Q] with x h1 h2
    rw [h1, h2, EuclideanSpace.inner_single_right, one_mul, mul_comm]; rfl
  have hrhs : ∫ x in (D : Set Euclid3),
      (w1pPartialDerivL (Ω := D) j (W1p.ofTestFunctionₗ volume D 2 φ) : Euclid3 → ℝ) x *
        (W1p.value Q : Euclid3 → ℝ) x =
      ∫ x in (D : Set Euclid3), W1p.value Q x * partialDerivReal j (φ : Euclid3 → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_ofTestFunction_ae j φ] with x h1
    rw [h1, mul_comm]
  rw [hlhs, hrhs, hw, neg_neg]

/-- Solenoidal `H¹₀(D; ℝ³)` fields are `L²`-orthogonal to gradients `∇Q` (`Q ∈ H¹(D)`). -/
theorem sum_inner_value_w1pPartialDerivL_eq_zero_of_div_zero {D : Opens Euclid3}
    {u : SobolevH10Vec D} (hdiv : sobolevDivH10L (Ω := D) u = 0) (Q : W1p volume D 2) :
    ∑ j : Fin 3, ⟪W1p.value (u j : W1p volume D 2), w1pPartialDerivL (Ω := D) j Q⟫_ℝ = 0 := by
  have h1 : ∀ j : Fin 3,
      ⟪W1p.value (u j : W1p volume D 2), w1pPartialDerivL (Ω := D) j Q⟫_ℝ =
        -⟪w1pPartialDerivL (Ω := D) j (u j : W1p volume D 2), W1p.value Q⟫_ℝ :=
    fun j ↦ inner_value_w1pPartialDerivL_eq_neg j (u j).2 Q
  simp_rw [h1, Finset.sum_neg_distrib, ← sum_inner, ← sobolevH10VecInclL_apply,
    ← sobolevDivL_apply, ← sobolevDivH10L_apply, hdiv, inner_zero_left, neg_zero]

/-- Density extension of the weak Laplacian pairing `⟪∇w, ∇u⟫ = -⟪lap, u⟫` from `𝓓(D, ℝ)` to
all `u ∈ H¹₀(D)`. -/
theorem inner_value_eq_neg_inner_grad_of_test {D : Opens Euclid3}
    {w : W1p volume D 2} {lap : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    (htest : ∀ φ : 𝓓(D, ℝ),
      ⟪W1p.gradient w, W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ =
        -⟪lap, W1p.value (W1p.ofTestFunctionₗ volume D 2 φ)⟫_ℝ)
    {u : W1p volume D 2} (hu : u ∈ w1p0Submodule volume D 2) :
    ⟪W1p.gradient w, W1p.gradient u⟫_ℝ = -⟪lap, W1p.value u⟫_ℝ := by
  have hgrad_cont : Continuous (W1p.gradient (mu := volume) (Omega := D) (p := 2)) := by
    have heq : (W1p.gradient (mu := volume) (Omega := D) (p := 2)) =
        (W1p.gradientL (mu := volume) (Omega := D) (p := 2)) :=
      funext fun v ↦ (W1p.gradientL_apply v).symm
    rw [heq]; exact (W1p.gradientL (mu := volume) (Omega := D) (p := 2)).continuous
  have hval_cont : Continuous (W1p.value (mu := volume) (Omega := D) (p := 2)) := by
    have heq : (W1p.value (mu := volume) (Omega := D) (p := 2)) =
        (W1p.valueL (mu := volume) (Omega := D) (p := 2)) :=
      funext fun v ↦ (W1p.valueL_apply v).symm
    rw [heq]; exact (W1p.valueL (mu := volume) (Omega := D) (p := 2)).continuous
  have hcl : IsClosed {v : W1p volume D 2 |
      ⟪W1p.gradient w, W1p.gradient v⟫_ℝ = -⟪lap, W1p.value v⟫_ℝ} :=
    isClosed_eq (continuous_const.inner hgrad_cont) ((continuous_const.inner hval_cont).neg)
  exact w1p0Submodule_subset_of_isClosed hcl htest hu

/-- Componentwise inner-product identity for `sobolevGradL` on `SobolevH1Vec D`. -/
theorem inner_sobolevGradL_eq_sum_inner_gradient {D : Opens Euclid3}
    (u v : SobolevH1Vec D) :
    ⟪sobolevGradL (Ω := D) u, sobolevGradL (Ω := D) v⟫_ℝ =
      ∑ j : Fin 3, ⟪W1p.gradient (u j), W1p.gradient (v j)⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply, L2.inner_def]
  have h1 : ∀ k : Fin 3,
      ⟪sobolevGradL (Ω := D) u j k, sobolevGradL (Ω := D) v j k⟫_ℝ =
        ∫ x in (D : Set Euclid3), (W1p.gradient (u j) x k) * (W1p.gradient (v j) x k) := fun k ↦ by
    rw [sobolevGradL_apply, sobolevGradL_apply, inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := D) k (u j),
      w1pPartialDerivL_apply_ae (Ω := D) k (v j)] with x hu hv
    rw [hu, hv, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
      one_mul, one_mul]; rfl
  simp_rw [h1]
  have hint : ∀ k : Fin 3,
      Integrable (fun x ↦ (W1p.gradient (u j) x k) * (W1p.gradient (v j) x k))
        (volume.restrict (D : Set Euclid3)) := fun k ↦
    ((EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).comp_memLp'
      (Lp.memLp (W1p.gradient (u j)))).integrable_mul
      ((EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).comp_memLp'
        (Lp.memLp (W1p.gradient (v j))))
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

end RealSkewSymmetry

/-! ## Section 2: Lax--Milgram Existence for the Weak Solenoidal Rotating Oseen Resolvent -/

section LaxMilgramOseen

private lemma w1p_value_add {D : Opens Euclid3} (u v : W1p volume D 2) :
    W1p.value (u + v) = W1p.value u + W1p.value v := by
  rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]

private lemma w1p_value_smul {D : Opens Euclid3} (c : ℝ) (u : W1p volume D 2) :
    W1p.value (c • u) = c • W1p.value u := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]

private lemma w1p_gradient_add {D : Opens Euclid3} (u v : W1p volume D 2) :
    W1p.gradient (u + v) = W1p.gradient u + W1p.gradient v := by
  rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]

private lemma w1p_gradient_smul {D : Opens Euclid3} (c : ℝ) (u : W1p volume D 2) :
    W1p.gradient (c • u) = c • W1p.gradient u := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]

private lemma norm_sol_val_le {D : Opens Euclid3} (w : SobolevH10Vec D) (j : Fin 3) :
    ‖W1p.value (w j : W1p volume D 2)‖ ≤ ‖w‖ :=
  (W1p.norm_value_le (w j : W1p volume D 2)).trans (PiLp.norm_apply_le w j)

private lemma norm_sol_grad_le {D : Opens Euclid3} (w : SobolevH10Vec D) (j : Fin 3) :
    ‖W1p.gradient (w j : W1p volume D 2)‖ ≤ ‖w‖ :=
  (W1p.norm_gradient_le (w j : W1p volume D 2)).trans (PiLp.norm_apply_le w j)

private lemma norm_sol_deriv_le {D : Opens Euclid3} (w : SobolevH10Vec D) (j k : Fin 3) :
    ‖w1pPartialDerivL (Ω := D) k (w j : W1p volume D 2)‖ ≤ ‖w‖ :=
  (norm_w1pPartialDerivL_le k _).trans (norm_sol_grad_le w j)

private lemma abs_inner_le_of_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    |⟪a, b⟫_ℝ| ≤ A * B :=
  (abs_real_inner_le_norm a b).trans
    (mul_le_mul ha hb (norm_nonneg b) ((norm_nonneg a).trans ha))

private theorem exists_laxMilgram_prod_ker {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Submodule ℝ E) (hK : IsClosed (K : Set E))
    (b : E → E → E → E → ℝ)
    (hb_add_l : ∀ u0 u1 v0 v1 φ0 φ1,
      b (u0 + v0) (u1 + v1) φ0 φ1 = b u0 u1 φ0 φ1 + b v0 v1 φ0 φ1)
    (hb_smul_l : ∀ (c : ℝ) u0 u1 φ0 φ1,
      b (c • u0) (c • u1) φ0 φ1 = c * b u0 u1 φ0 φ1)
    (hb_add_r : ∀ u0 u1 φ0 φ1 ψ0 ψ1,
      b u0 u1 (φ0 + ψ0) (φ1 + ψ1) = b u0 u1 φ0 φ1 + b u0 u1 ψ0 ψ1)
    (hb_smul_r : ∀ (c : ℝ) u0 u1 φ0 φ1,
      b u0 u1 (c • φ0) (c • φ1) = c * b u0 u1 φ0 φ1)
    (M : ℝ) (hM : 0 ≤ M)
    (hb_bdd : ∀ u0 u1 φ0 φ1, |b u0 u1 φ0 φ1| ≤ M * (‖u0‖ + ‖u1‖) * (‖φ0‖ + ‖φ1‖))
    (C : ℝ) (hC : 0 < C)
    (hb_coerc : ∀ u0 u1, C * (‖u0‖ ^ 2 + ‖u1‖ ^ 2) ≤ b u0 u1 u0 u1)
    (L : E → E → ℝ)
    (hL_add : ∀ φ0 φ1 ψ0 ψ1, L (φ0 + ψ0) (φ1 + ψ1) = L φ0 φ1 + L ψ0 ψ1)
    (hL_smul : ∀ (c : ℝ) φ0 φ1, L (c • φ0) (c • φ1) = c * L φ0 φ1)
    (N : ℝ) (hN : 0 ≤ N)
    (hL_bdd : ∀ φ0 φ1, |L φ0 φ1| ≤ N * (‖φ0‖ + ‖φ1‖)) :
    ∃ u0 u1 : E, u0 ∈ K ∧ u1 ∈ K ∧
      ∀ φ0 φ1 : E, φ0 ∈ K → φ1 ∈ K → b u0 u1 φ0 φ1 = L φ0 φ1 := by
  have : CompleteSpace K := hK.completeSpace_coe
  let H := WithLp 2 (K × K)
  have hfst : ∀ x : H, ‖((WithLp.ofLp x).1 : E)‖ ≤ ‖x‖ := fun x ↦
    le_of_sq_le_sq
      (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
      (norm_nonneg _)
  have hsnd : ∀ x : H, ‖((WithLp.ofLp x).2 : E)‖ ≤ ‖x‖ := fun x ↦
    le_of_sq_le_sq
      (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))
      (norm_nonneg _)
  have hsum : ∀ x : H, ‖((WithLp.ofLp x).1 : E)‖ + ‖((WithLp.ofLp x).2 : E)‖ ≤ 2 * ‖x‖ := fun x ↦ by
    linarith [hfst x, hsnd x]
  let B : H →L[ℝ] H →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ
        (fun x y ↦ b (WithLp.ofLp x).1.1 (WithLp.ofLp x).2.1
          (WithLp.ofLp y).1.1 (WithLp.ofLp y).2.1)
        (fun x y z ↦ hb_add_l _ _ _ _ _ _)
        (fun c x y ↦ hb_smul_l c _ _ _ _)
        (fun x y z ↦ hb_add_r _ _ _ _ _ _)
        (fun c x y ↦ hb_smul_r c _ _ _ _))
      (4 * M)
      (fun x y ↦ by
        rw [Real.norm_eq_abs]
        refine (hb_bdd _ _ _ _).trans ?_
        have h1 : M * (‖((WithLp.ofLp x).1 : E)‖ + ‖((WithLp.ofLp x).2 : E)‖) ≤
            M * (2 * ‖x‖) := mul_le_mul_of_nonneg_left (hsum x) hM
        have h2 : M * (‖((WithLp.ofLp x).1 : E)‖ + ‖((WithLp.ofLp x).2 : E)‖) *
            (‖((WithLp.ofLp y).1 : E)‖ + ‖((WithLp.ofLp y).2 : E)‖) ≤
            M * (2 * ‖x‖) * (2 * ‖y‖) :=
          mul_le_mul h1 (hsum y) (by positivity) (by positivity)
        exact h2.trans (le_of_eq (by ring)))
  have hB : IsCoercive B := ⟨C, hC, fun x ↦ by
    have hsq : ‖x‖ * ‖x‖ =
        ‖((WithLp.ofLp x).1 : E)‖ ^ 2 + ‖((WithLp.ofLp x).2 : E)‖ ^ 2 := by
      rw [← sq, WithLp.prod_norm_sq_eq_of_L2]; rfl
    rw [mul_assoc, hsq]
    exact hb_coerc _ _⟩
  let LF : H →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ L (WithLp.ofLp y).1.1 (WithLp.ofLp y).2.1
        map_add' := fun y z ↦ hL_add _ _ _ _
        map_smul' := fun c y ↦ hL_smul c _ _ }
      (2 * N)
      (fun y ↦ by
        rw [Real.norm_eq_abs]
        refine (hL_bdd _ _).trans ?_
        have h1 : N * (‖((WithLp.ofLp y).1 : E)‖ + ‖((WithLp.ofLp y).2 : E)‖) ≤
            N * (2 * ‖y‖) := mul_le_mul_of_nonneg_left (hsum y) hN
        exact h1.trans (le_of_eq (by ring)))
  let f : H := (InnerProductSpace.toDual ℝ H).symm LF
  let u : H := hB.continuousLinearEquivOfBilin.symm f
  refine ⟨(WithLp.ofLp u).1.1, (WithLp.ofLp u).2.1, (WithLp.ofLp u).1.2, (WithLp.ofLp u).2.2,
    fun φ0 φ1 hφ0 hφ1 ↦ ?_⟩
  let φ : H := WithLp.toLp 2 (⟨φ0, hφ0⟩, ⟨φ1, hφ1⟩)
  have h1 := hB.continuousLinearEquivOfBilin_apply u φ
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  have h2 : B u φ = LF φ := by
    rw [← h1]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := LF) (x := φ)
  exact h2

private def oseenBilinFun {D : Opens Euclid3} (hD_bdd : Bornology.IsBounded (D : Set Euclid3))
    (lam om s : ℝ) (u0 u1 φ0 φ1 : SobolevH10Vec D) : ℝ :=
  (∑ j : Fin 3, ⟪W1p.gradient (u0 j : W1p volume D 2), W1p.gradient (φ0 j : W1p volume D 2)⟫_ℝ) +
  (∑ j : Fin 3, ⟪W1p.gradient (u1 j : W1p volume D 2), W1p.gradient (φ1 j : W1p volume D 2)⟫_ℝ) +
  s * (∑ j : Fin 3,
    (⟪W1p.value (u0 j : W1p volume D 2), W1p.value (φ1 j : W1p volume D 2)⟫_ℝ -
      ⟪W1p.value (u1 j : W1p volume D 2), W1p.value (φ0 j : W1p volume D 2)⟫_ℝ)) +
  om * (⟪W1p.value (u0 1 : W1p volume D 2), W1p.value (φ0 2 : W1p volume D 2)⟫_ℝ -
        ⟪W1p.value (u0 2 : W1p volume D 2), W1p.value (φ0 1 : W1p volume D 2)⟫_ℝ +
        ⟪W1p.value (u1 1 : W1p volume D 2), W1p.value (φ1 2 : W1p volume D 2)⟫_ℝ -
        ⟪W1p.value (u1 2 : W1p volume D 2), W1p.value (φ1 1 : W1p volume D 2)⟫_ℝ) -
  om * (∑ j : Fin 3, ∑ k : Fin 3,
    (⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u0 j : W1p volume D 2)),
        W1p.value (φ0 j : W1p volume D 2)⟫_ℝ +
      ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u1 j : W1p volume D 2)),
        W1p.value (φ1 j : W1p volume D 2)⟫_ℝ)) -
  lam * (∑ j : Fin 3,
    (⟪w1pPartialDerivL (Ω := D) 0 (u0 j : W1p volume D 2), W1p.value (φ0 j : W1p volume D 2)⟫_ℝ +
      ⟪w1pPartialDerivL (Ω := D) 0 (u1 j : W1p volume D 2), W1p.value (φ1 j : W1p volume D 2)⟫_ℝ))

private lemma oseenBilinFun_add_left {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (u0 u1 v0 v1 φ0 φ1 : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s (u0 + v0) (u1 + v1) φ0 φ1 =
      oseenBilinFun hD_bdd lam om s u0 u1 φ0 φ1 +
        oseenBilinFun hD_bdd lam om s v0 v1 φ0 φ1 := by
  simp only [oseenBilinFun, PiLp.add_apply, Submodule.coe_add, w1p_gradient_add, w1p_value_add,
    map_add, inner_add_left, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma oseenBilinFun_smul_left {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s c : ℝ)
    (u0 u1 φ0 φ1 : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s (c • u0) (c • u1) φ0 φ1 =
      c * oseenBilinFun hD_bdd lam om s u0 u1 φ0 φ1 := by
  simp only [oseenBilinFun, PiLp.smul_apply, SetLike.val_smul, w1p_gradient_smul, w1p_value_smul,
    map_smul, real_inner_smul_left, ← Finset.mul_sum, ← mul_add, ← mul_sub]
  ring

private lemma oseenBilinFun_add_right {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (u0 u1 φ0 φ1 ψ0 ψ1 : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s u0 u1 (φ0 + ψ0) (φ1 + ψ1) =
      oseenBilinFun hD_bdd lam om s u0 u1 φ0 φ1 +
        oseenBilinFun hD_bdd lam om s u0 u1 ψ0 ψ1 := by
  simp only [oseenBilinFun, PiLp.add_apply, Submodule.coe_add, w1p_gradient_add, w1p_value_add,
    inner_add_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma oseenBilinFun_smul_right {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s c : ℝ)
    (u0 u1 φ0 φ1 : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s u0 u1 (c • φ0) (c • φ1) =
      c * oseenBilinFun hD_bdd lam om s u0 u1 φ0 φ1 := by
  simp only [oseenBilinFun, PiLp.smul_apply, SetLike.val_smul, w1p_gradient_smul, w1p_value_smul,
    real_inner_smul_right, ← Finset.mul_sum, ← mul_add, ← mul_sub]
  ring

private lemma abs_four_sub_add_sub_le (a b c d : ℝ) :
    |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a - b + c - d| ≤ |a - b + c| + |d| := abs_sub _ _
  have h2 : |a - b + c| ≤ |a - b| + |c| := abs_add_le _ _
  have h3 : |a - b| ≤ |a| + |b| := abs_sub _ _
  linarith

private lemma abs_six_terms_le {g0 g1 ts cr rot tl s om lam A0 A1 As Ac Ar Al : ℝ}
    (hg0 : |g0| ≤ A0) (hg1 : |g1| ≤ A1) (hs : |ts| ≤ As) (hcr : |cr| ≤ Ac)
    (hrot : |rot| ≤ Ar) (hlam : |tl| ≤ Al) :
    |g0 + g1 + s * ts + om * cr - om * rot - lam * tl| ≤
      A0 + A1 + |s| * As + |om| * Ac + |om| * Ar + |lam| * Al := by
  have h1 : |g0 + g1 + s * ts + om * cr - om * rot - lam * tl| ≤
      |g0 + g1 + s * ts + om * cr - om * rot| + |lam * tl| := abs_sub _ _
  have h2 : |g0 + g1 + s * ts + om * cr - om * rot| ≤
      |g0 + g1 + s * ts + om * cr| + |om * rot| := abs_sub _ _
  have h3 : |g0 + g1 + s * ts + om * cr| ≤ |g0 + g1 + s * ts| + |om * cr| := abs_add_le _ _
  have h4 : |g0 + g1 + s * ts| ≤ |g0 + g1| + |s * ts| := abs_add_le _ _
  have h5 : |g0 + g1| ≤ |g0| + |g1| := abs_add_le _ _
  rw [abs_mul] at h1 h2 h3 h4
  have hs' := mul_le_mul_of_nonneg_left hs (abs_nonneg s)
  have hcr' := mul_le_mul_of_nonneg_left hcr (abs_nonneg om)
  have hrot' := mul_le_mul_of_nonneg_left hrot (abs_nonneg om)
  have hlam' := mul_le_mul_of_nonneg_left hlam (abs_nonneg lam)
  linarith

private lemma oseen_self_zero_cancel {g0 g1 ts cr rot tl s om lam : ℝ}
    (hs : ts = 0) (hcr : cr = 0) (hrot : rot = 0) (hlam : tl = 0) :
    g0 + g1 + s * ts + om * cr - om * rot - lam * tl = g0 + g1 := by
  rw [hs, hcr, hrot, hlam]; ring

private lemma abs_oseenBilinFun_le {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (u0 u1 φ0 φ1 : SobolevH10Vec D) :
    |oseenBilinFun hD_bdd lam om s u0 u1 φ0 φ1| ≤
      (6 + 6 * |s| + 4 * |om| + 6 * |om| * (∑ k : Fin 3, ‖mulCrossE1L hD_bdd k‖) + 6 * |lam|) *
        (‖u0‖ + ‖u1‖) * (‖φ0‖ + ‖φ1‖) := by
  set A : ℝ := ‖u0‖ + ‖u1‖
  set B : ℝ := ‖φ0‖ + ‖φ1‖
  have hu0 : ‖u0‖ ≤ A := le_add_of_nonneg_right (norm_nonneg u1)
  have hu1 : ‖u1‖ ≤ A := le_add_of_nonneg_left (norm_nonneg u0)
  have hφ0 : ‖φ0‖ ≤ B := le_add_of_nonneg_right (norm_nonneg φ1)
  have hφ1 : ‖φ1‖ ≤ B := le_add_of_nonneg_left (norm_nonneg φ0)
  have hg0 : |∑ j : Fin 3, ⟪W1p.gradient (u0 j : W1p volume D 2),
      W1p.gradient (φ0 j : W1p volume D 2)⟫_ℝ| ≤ 3 * (A * B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ abs_inner_le_of_bounds
        ((norm_sol_grad_le u0 j).trans hu0) ((norm_sol_grad_le φ0 j).trans hφ0)).trans (by simp)
  have hg1 : |∑ j : Fin 3, ⟪W1p.gradient (u1 j : W1p volume D 2),
      W1p.gradient (φ1 j : W1p volume D 2)⟫_ℝ| ≤ 3 * (A * B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ abs_inner_le_of_bounds
        ((norm_sol_grad_le u1 j).trans hu1) ((norm_sol_grad_le φ1 j).trans hφ1)).trans (by simp)
  have hs : |∑ j : Fin 3,
      (⟪W1p.value (u0 j : W1p volume D 2), W1p.value (φ1 j : W1p volume D 2)⟫_ℝ -
        ⟪W1p.value (u1 j : W1p volume D 2), W1p.value (φ0 j : W1p volume D 2)⟫_ℝ)| ≤
      6 * (A * B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ (abs_sub _ _).trans <| add_le_add
        (abs_inner_le_of_bounds ((norm_sol_val_le u0 j).trans hu0)
          ((norm_sol_val_le φ1 j).trans hφ1))
        (abs_inner_le_of_bounds ((norm_sol_val_le u1 j).trans hu1)
          ((norm_sol_val_le φ0 j).trans hφ0))).trans
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; exact le_of_eq (by ring))
  have hcr : |⟪W1p.value (u0 1 : W1p volume D 2), W1p.value (φ0 2 : W1p volume D 2)⟫_ℝ -
        ⟪W1p.value (u0 2 : W1p volume D 2), W1p.value (φ0 1 : W1p volume D 2)⟫_ℝ +
        ⟪W1p.value (u1 1 : W1p volume D 2), W1p.value (φ1 2 : W1p volume D 2)⟫_ℝ -
        ⟪W1p.value (u1 2 : W1p volume D 2), W1p.value (φ1 1 : W1p volume D 2)⟫_ℝ| ≤
      4 * (A * B) := by
    have h1 := abs_inner_le_of_bounds ((norm_sol_val_le u0 1).trans hu0)
      ((norm_sol_val_le φ0 2).trans hφ0)
    have h2 := abs_inner_le_of_bounds ((norm_sol_val_le u0 2).trans hu0)
      ((norm_sol_val_le φ0 1).trans hφ0)
    have h3 := abs_inner_le_of_bounds ((norm_sol_val_le u1 1).trans hu1)
      ((norm_sol_val_le φ1 2).trans hφ1)
    have h4 := abs_inner_le_of_bounds ((norm_sol_val_le u1 2).trans hu1)
      ((norm_sol_val_le φ1 1).trans hφ1)
    exact (abs_four_sub_add_sub_le _ _ _ _).trans <|
      (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq (by ring))
  have hrot : |∑ j : Fin 3, ∑ k : Fin 3,
      (⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u0 j : W1p volume D 2)),
          W1p.value (φ0 j : W1p volume D 2)⟫_ℝ +
        ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u1 j : W1p volume D 2)),
          W1p.value (φ1 j : W1p volume D 2)⟫_ℝ)| ≤
      6 * (∑ k : Fin 3, ‖mulCrossE1L hD_bdd k‖) * (A * B) := by
    have hinner : ∀ j k : Fin 3,
        |⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u0 j : W1p volume D 2)),
            W1p.value (φ0 j : W1p volume D 2)⟫_ℝ +
          ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u1 j : W1p volume D 2)),
            W1p.value (φ1 j : W1p volume D 2)⟫_ℝ| ≤
          2 * ‖mulCrossE1L hD_bdd k‖ * (A * B) := fun j k ↦ by
      have ha := abs_inner_le_of_bounds
        (((mulCrossE1L hD_bdd k).le_opNorm _).trans <| mul_le_mul_of_nonneg_left
          ((norm_sol_deriv_le u0 j k).trans hu0) (norm_nonneg _))
        ((norm_sol_val_le φ0 j).trans hφ0)
      have hb := abs_inner_le_of_bounds
        (((mulCrossE1L hD_bdd k).le_opNorm _).trans <| mul_le_mul_of_nonneg_left
          ((norm_sol_deriv_le u1 j k).trans hu1) (norm_nonneg _))
        ((norm_sol_val_le φ1 j).trans hφ1)
      exact (abs_add_le _ _).trans <| (add_le_add ha hb).trans (le_of_eq (by ring))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun k _ ↦ hinner j k).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum, ← Finset.sum_mul]
    exact le_of_eq (by ring)
  have hlam : |∑ j : Fin 3,
      (⟪w1pPartialDerivL (Ω := D) 0 (u0 j : W1p volume D 2), W1p.value (φ0 j : W1p volume D 2)⟫_ℝ +
        ⟪w1pPartialDerivL (Ω := D) 0 (u1 j : W1p volume D 2),
          W1p.value (φ1 j : W1p volume D 2)⟫_ℝ)| ≤
      6 * (A * B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans <| add_le_add
        (abs_inner_le_of_bounds ((norm_sol_deriv_le u0 j 0).trans hu0)
          ((norm_sol_val_le φ0 j).trans hφ0))
        (abs_inner_le_of_bounds ((norm_sol_deriv_le u1 j 0).trans hu1)
          ((norm_sol_val_le φ1 j).trans hφ1))).trans
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; exact le_of_eq (by ring))
  exact (abs_six_terms_le hg0 hg1 hs hcr hrot hlam).trans (le_of_eq (by ring))

private lemma oseenBilinFun_self {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (u0 u1 : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s u0 u1 u0 u1 =
      (∑ j : Fin 3, ‖W1p.gradient (u0 j : W1p volume D 2)‖ ^ 2) +
        (∑ j : Fin 3, ‖W1p.gradient (u1 j : W1p volume D 2)‖ ^ 2) := by
  have hs0 : ∑ j : Fin 3,
      (⟪W1p.value (u0 j : W1p volume D 2), W1p.value (u1 j : W1p volume D 2)⟫_ℝ -
        ⟪W1p.value (u1 j : W1p volume D 2), W1p.value (u0 j : W1p volume D 2)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [real_inner_comm (W1p.value (u1 j : W1p volume D 2)), sub_self]
  have hcr0 : ⟪W1p.value (u0 1 : W1p volume D 2), W1p.value (u0 2 : W1p volume D 2)⟫_ℝ -
      ⟪W1p.value (u0 2 : W1p volume D 2), W1p.value (u0 1 : W1p volume D 2)⟫_ℝ +
      ⟪W1p.value (u1 1 : W1p volume D 2), W1p.value (u1 2 : W1p volume D 2)⟫_ℝ -
      ⟪W1p.value (u1 2 : W1p volume D 2), W1p.value (u1 1 : W1p volume D 2)⟫_ℝ = 0 := by
    rw [real_inner_comm (W1p.value (u0 2 : W1p volume D 2)),
      real_inner_comm (W1p.value (u1 2 : W1p volume D 2))]
    ring
  have hrot0 : ∑ j : Fin 3, ∑ k : Fin 3,
      (⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u0 j : W1p volume D 2)),
          W1p.value (u0 j : W1p volume D 2)⟫_ℝ +
        ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u1 j : W1p volume D 2)),
          W1p.value (u1 j : W1p volume D 2)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_mulCrossE1_w1pPartialDerivL_self_eq_zero hD_bdd k (u0 j).2,
        inner_mulCrossE1_w1pPartialDerivL_self_eq_zero hD_bdd k (u1 j).2, add_zero]
  have hlam0 : ∑ j : Fin 3,
      (⟪w1pPartialDerivL (Ω := D) 0 (u0 j : W1p volume D 2), W1p.value (u0 j : W1p volume D 2)⟫_ℝ +
        ⟪w1pPartialDerivL (Ω := D) 0 (u1 j : W1p volume D 2),
          W1p.value (u1 j : W1p volume D 2)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [inner_w1pPartialDerivL_self_eq_zero 0 (u0 j).2,
        inner_w1pPartialDerivL_self_eq_zero 0 (u1 j).2, add_zero]
  refine (oseen_self_zero_cancel hs0 hcr0 hrot0 hlam0).trans ?_
  simp only [real_inner_self_eq_norm_sq]

private lemma exists_poincare_sobolevH10Vec_grad {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec D,
      C * ‖u‖ ^ 2 ≤ ∑ j : Fin 3, ‖W1p.gradient (u j : W1p volume D 2)‖ ^ 2 := by
  obtain ⟨C, hC_pos, hpoinc⟩ := poincare_sobolevH10Vec (d := 3) (Ω := D) hD_bdd
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hp := hpoinc u
  rw [norm_sobolevGradL_sq_eq] at hp
  simpa only [sobolevH10VecInclL_apply] using hp

private lemma exists_oseenBilinFun_sol {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :
    ∃ uRe uIm : SobolevH10Vec D,
      sobolevDivH10L (Ω := D) uRe = 0 ∧
      sobolevDivH10L (Ω := D) uIm = 0 ∧
      ∀ φ0 φ1 : SobolevH10Vec D,
        sobolevDivH10L (Ω := D) φ0 = 0 → sobolevDivH10L (Ω := D) φ1 = 0 →
        oseenBilinFun hD_bdd lam om s uRe uIm φ0 φ1 =
          (∑ j : Fin 3, ⟪gRe j, W1p.value (φ0 j : W1p volume D 2)⟫_ℝ) +
            ∑ j : Fin 3, ⟪gIm j, W1p.value (φ1 j : W1p volume D 2)⟫_ℝ := by
  let K : Submodule ℝ (SobolevH10Vec D) := (sobolevDivH10L (Ω := D)).ker
  have hK : IsClosed (K : Set (SobolevH10Vec D)) :=
    isClosed_eq (sobolevDivH10L (Ω := D)).continuous continuous_const
  refine (exists_poincare_sobolevH10Vec_grad hD_bdd).elim fun C hC ↦ ?_
  have hC_pos : 0 < C := hC.1
  have hpoinc := hC.2
  have hcoerc : ∀ u0 u1 : SobolevH10Vec D,
      C * (‖u0‖ ^ 2 + ‖u1‖ ^ 2) ≤ oseenBilinFun hD_bdd lam om s u0 u1 u0 u1 := fun u0 u1 ↦ by
    rw [oseenBilinFun_self, mul_add]
    exact add_le_add (hpoinc u0) (hpoinc u1)
  let L : SobolevH10Vec D → SobolevH10Vec D → ℝ := fun φ0 φ1 ↦
    (∑ j : Fin 3, ⟪gRe j, W1p.value (φ0 j : W1p volume D 2)⟫_ℝ) +
      ∑ j : Fin 3, ⟪gIm j, W1p.value (φ1 j : W1p volume D 2)⟫_ℝ
  have hL_add : ∀ φ0 φ1 ψ0 ψ1, L (φ0 + ψ0) (φ1 + ψ1) = L φ0 φ1 + L ψ0 ψ1 := fun _ _ _ _ ↦ by
    simp only [L, PiLp.add_apply, Submodule.coe_add, w1p_value_add, inner_add_right,
      Finset.sum_add_distrib]
    ring
  have hL_smul : ∀ (c : ℝ) φ0 φ1, L (c • φ0) (c • φ1) = c * L φ0 φ1 := fun _ _ _ ↦ by
    simp only [L, PiLp.smul_apply, SetLike.val_smul, w1p_value_smul, real_inner_smul_right,
      ← Finset.mul_sum, ← mul_add]
  have hL_bdd : ∀ φ0 φ1,
      |L φ0 φ1| ≤ (∑ j : Fin 3, (‖gRe j‖ + ‖gIm j‖)) * (‖φ0‖ + ‖φ1‖) := fun φ0 φ1 ↦ by
    dsimp only [L]
    rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun j _ ↦ abs_inner_le_of_bounds le_rfl
          ((norm_sol_val_le φ0 j).trans (le_add_of_nonneg_right (norm_nonneg φ1)))
    · exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun j _ ↦ abs_inner_le_of_bounds le_rfl
          ((norm_sol_val_le φ1 j).trans (le_add_of_nonneg_left (norm_nonneg φ0)))
  have hM : 0 ≤ 6 + 6 * |s| + 4 * |om| +
      6 * |om| * (∑ k : Fin 3, ‖mulCrossE1L hD_bdd k‖) + 6 * |lam| := by
    have hsum : 0 ≤ ∑ k : Fin 3, ‖mulCrossE1L hD_bdd k‖ :=
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    positivity
  have hN : 0 ≤ ∑ j : Fin 3, (‖gRe j‖ + ‖gIm j‖) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact exists_laxMilgram_prod_ker (E := SobolevH10Vec D) K hK
    (oseenBilinFun hD_bdd lam om s)
    (oseenBilinFun_add_left hD_bdd lam om s)
    (oseenBilinFun_smul_left hD_bdd lam om s)
    (oseenBilinFun_add_right hD_bdd lam om s)
    (oseenBilinFun_smul_right hD_bdd lam om s)
    _ hM (abs_oseenBilinFun_le hD_bdd lam om s)
    C hC_pos hcoerc L hL_add hL_smul _ hN hL_bdd

private lemma w1p_value_zero {D : Opens Euclid3} :
    W1p.value (0 : W1p volume D 2) = 0 := by
  rw [← W1p.valueL_apply, map_zero]

private lemma w1p_gradient_zero {D : Opens Euclid3} :
    W1p.gradient (0 : W1p volume D 2) = 0 := by
  rw [← W1p.gradientL_apply, map_zero]

/-- Real-component weak rotating Oseen operator pairing on `H¹₀(D; ℝ³)`:
`∫_D ∇u : ∇φ + ω ∫_D (e₁ × u) · φ - ω ∫_D ((e₁ × x) · ∇u) · φ - λ ∫_D (∂₁ u) · φ`. -/
@[expose] def oseenPairReal {D : Opens Euclid3} (hD_bdd : Bornology.IsBounded (D : Set Euclid3))
    (lam om : ℝ) (u φ : SobolevH10Vec D) : ℝ :=
  (∑ j : Fin 3, ⟪W1p.gradient (u j : W1p volume D 2), W1p.gradient (φ j : W1p volume D 2)⟫_ℝ) +
    om * (-⟪W1p.value (u 2 : W1p volume D 2), W1p.value (φ 1 : W1p volume D 2)⟫_ℝ +
          ⟪W1p.value (u 1 : W1p volume D 2), W1p.value (φ 2 : W1p volume D 2)⟫_ℝ) -
    om * (∑ j : Fin 3, ∑ k : Fin 3,
      ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u j : W1p volume D 2)),
        W1p.value (φ j : W1p volume D 2)⟫_ℝ) -
    lam * (∑ j : Fin 3,
      ⟪w1pPartialDerivL (Ω := D) 0 (u j : W1p volume D 2),
        W1p.value (φ j : W1p volume D 2)⟫_ℝ)

/-- Unfolding lemma for `oseenPairReal`. -/
lemma oseenPairReal_eq {D : Opens Euclid3} (hD_bdd : Bornology.IsBounded (D : Set Euclid3))
    (lam om : ℝ) (u φ : SobolevH10Vec D) :
    oseenPairReal hD_bdd lam om u φ =
      (∑ j : Fin 3, ⟪W1p.gradient (u j : W1p volume D 2),
          W1p.gradient (φ j : W1p volume D 2)⟫_ℝ) +
        om * (-⟪W1p.value (u 2 : W1p volume D 2), W1p.value (φ 1 : W1p volume D 2)⟫_ℝ +
              ⟪W1p.value (u 1 : W1p volume D 2), W1p.value (φ 2 : W1p volume D 2)⟫_ℝ) -
        om * (∑ j : Fin 3, ∑ k : Fin 3,
          ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u j : W1p volume D 2)),
            W1p.value (φ j : W1p volume D 2)⟫_ℝ) -
        lam * (∑ j : Fin 3,
          ⟪w1pPartialDerivL (Ω := D) 0 (u j : W1p volume D 2),
            W1p.value (φ j : W1p volume D 2)⟫_ℝ) :=
  rfl

private lemma oseenBilinFun_zero_snd {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (uRe uIm φ : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s uRe uIm φ 0 =
      oseenPairReal hD_bdd lam om uRe φ -
        s * (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) := by
  dsimp only [oseenBilinFun, oseenPairReal]
  simp only [PiLp.zero_apply, Submodule.coe_zero, w1p_gradient_zero, w1p_value_zero,
    inner_zero_right, add_zero, zero_sub, sub_zero, Finset.sum_const_zero, Finset.sum_neg_distrib]
  ring

private lemma oseenBilinFun_zero_fst {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (uRe uIm φ : SobolevH10Vec D) :
    oseenBilinFun hD_bdd lam om s uRe uIm 0 φ =
      oseenPairReal hD_bdd lam om uIm φ +
        s * (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) := by
  dsimp only [oseenBilinFun, oseenPairReal]
  simp only [PiLp.zero_apply, Submodule.coe_zero, w1p_gradient_zero, w1p_value_zero,
    inner_zero_right, zero_add, sub_zero, Finset.sum_const_zero]
  ring

/-- **Weak Solenoidal Rotating Oseen Resolvent Existence**: on every bounded open domain
`D ⊆ ℝ³`, for all parameters `lam om s : ℝ` and real/imaginary forcing `gRe, gIm ∈ L²(D; ℝ³)`,
Lax--Milgram produces a solenoidal weak solution `(uRe, uIm) ∈ H¹₀(D; ℝ³)²` satisfying the real
and imaginary solenoidal variational identities and the Dirichlet energy equality. -/
theorem exists_weak_oseen_solenoidal {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :
    ∃ uRe uIm : SobolevH10Vec D,
      sobolevDivH10L (Ω := D) uRe = 0 ∧
      sobolevDivH10L (Ω := D) uIm = 0 ∧
      (∀ φ : SobolevH10Vec D, sobolevDivH10L (Ω := D) φ = 0 →
        oseenPairReal hD_bdd lam om uRe φ -
          s * (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2),
            W1p.value (φ j : W1p volume D 2)⟫_ℝ) =
          ∑ j : Fin 3, ⟪gRe j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) ∧
      (∀ φ : SobolevH10Vec D, sobolevDivH10L (Ω := D) φ = 0 →
        oseenPairReal hD_bdd lam om uIm φ +
          s * (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2),
            W1p.value (φ j : W1p volume D 2)⟫_ℝ) =
          ∑ j : Fin 3, ⟪gIm j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) ∧
      ((∑ j : Fin 3, ‖W1p.gradient (uRe j : W1p volume D 2)‖ ^ 2) +
        (∑ j : Fin 3, ‖W1p.gradient (uIm j : W1p volume D 2)‖ ^ 2) =
        (∑ j : Fin 3, ⟪gRe j, W1p.value (uRe j : W1p volume D 2)⟫_ℝ) +
          (∑ j : Fin 3, ⟪gIm j, W1p.value (uIm j : W1p volume D 2)⟫_ℝ)) := by
  refine (exists_oseenBilinFun_sol hD_bdd lam om s gRe gIm).elim fun uRe h1 ↦
    h1.elim fun uIm h2 ↦ ?_
  have huRe : sobolevDivH10L (Ω := D) uRe = 0 := h2.1
  have huIm : sobolevDivH10L (Ω := D) uIm = 0 := h2.2.1
  have hsol := h2.2.2
  refine ⟨uRe, uIm, huRe, huIm, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, ?_⟩
  · have h := hsol φ 0 hφ (map_zero _)
    rw [oseenBilinFun_zero_snd] at h
    simpa only [PiLp.zero_apply, Submodule.coe_zero, w1p_value_zero, inner_zero_right,
      Finset.sum_const_zero, add_zero] using h
  · have h := hsol 0 φ (map_zero _) hφ
    rw [oseenBilinFun_zero_fst] at h
    simpa only [PiLp.zero_apply, Submodule.coe_zero, w1p_value_zero, inner_zero_right,
      Finset.sum_const_zero, zero_add] using h
  · have h := hsol uRe uIm huRe huIm
    rw [oseenBilinFun_self] at h
    exact h

end LaxMilgramOseen

end TauCeti.PDE
