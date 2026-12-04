/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.PDE.PLaplaceHarnack.MoserIteration
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Serrin's Harnack Inequality for Nonnegative Weak `p`-Laplace Solutions

This module proves Serrin's full interior Harnack inequality (`serrin_harnack_inequality`) for
continuous nonnegative weak solutions `u ∈ W^{1,p}(B_R(x₀))` (`1 < p < ∞`) of the inhomogeneous
`p`-Laplace equation `-Δ_p u = f` with bounded right-hand side `|f| ≤ M_f` almost everywhere on
`B_R(x₀) ⊆ ℝ^N` (`N ≥ 1`), together with standard corollary formulations on unit balls
(`serrin_harnack_ball_one`), for homogeneous `p`-harmonic functions (`serrin_harnack_homogeneous`),
and in `sSup`/`sInf` oscillation form (`serrin_harnack_sSup_sInf`).

The full inequality is deduced under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) from the normalized unit-ball Harnack inequality in
`PaperLib.Analysis.PDE.PLaplaceHarnack.MoserIteration` via affine ball rescaling, vertical
shifting and scaling by `k = (R^p M_f)^{1/(p - 1)} + ε`, and taking `ε → 0⁺`.

It also provides explicit base-case witnesses and hypothesis-sharpness counterexamples: exact
constant nonnegative solutions (`serrin_harnack_const`), one-dimensional nonnegative affine
harmonic functions at `p = 2` with explicit Harnack constant `3` (`serrin_harnack_oneDim_affine`),
failure of the Harnack bound without the nonnegativity hypothesis
(`not_serrin_harnack_without_nonneg`), and failure of the homogeneous `v x ≤ C * v y` bound
without the inhomogeneous `(R ^ p * M_f) ^ (1 / (p - 1))` source term
(`not_serrin_harnack_without_rhs_term`).

## Main declarations

* Main theorem: `NonlinearPotentialPDE.serrin_harnack_inequality`.
* Corollaries: `NonlinearPotentialPDE.serrin_harnack_ball_one`,
  `NonlinearPotentialPDE.serrin_harnack_homogeneous`,
  `NonlinearPotentialPDE.serrin_harnack_sSup_sInf`.
* Base-case witnesses and sharpness counterexamples:
  `NonlinearPotentialPDE.serrin_harnack_const`,
  `NonlinearPotentialPDE.serrin_harnack_oneDim_affine`,
  `NonlinearPotentialPDE.not_serrin_harnack_without_nonneg`,
  `NonlinearPotentialPDE.not_serrin_harnack_without_rhs_term`.

## References

* J. Serrin, "Local behavior of solutions of quasi-linear equations," *Acta Math.* **111** (1964),
  247–302, Theorems 6 and 9.
* N. S. Trudinger, "On Harnack type inequalities and their application to quasilinear elliptic
  equations," *Comm. Pure Appl. Math.* **20** (1967), 721–743.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace

namespace NonlinearPotentialPDE

open PaperLib.NonlinearPotentialPDE

/-! ### 1. Serrin's Harnack Inequality and Corollaries -/

section SerrinHarnackTheorems

/-- **Serrin's Harnack inequality (1964)**: for every dimension `N ≥ 1` and every exponent
`1 < p < ∞`, there exists `C(N, p) > 0` such that every continuous nonnegative weak solution
`v =ᵐ u ∈ W^{1,p}(B_R(x₀))` of `-Δ_p u = f` on `B_R(x₀)` with `f` strongly measurable and
`|f| ≤ M_f` almost everywhere satisfies
`v(x) ≤ C * (v(y) + (R^p M_f)^{1/(p - 1)})` for all `x, y ∈ B_{R/2}(x₀)`.

Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
via Moser iteration, power Caccioppoli estimates, and the John–Nirenberg crossover bound.
Reference: J. Serrin, *Acta Math.* **111** (1964), 247–302, Theorems 6 and 9; see also
N. S. Trudinger, *Comm. Pure Appl. Math.* **20** (1967), 721–743. -/
theorem serrin_harnack_inequality {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_f : ℝ},
        0 < R → 0 ≤ M_f →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ},
          ContinuousOn v (ball x₀ R) →
          W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v →
          (∀ x ∈ ball x₀ R, 0 ≤ v x) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball x₀ R, f x * φ x) →
          ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
            v x ≤ C * (v y + (R ^ p * M_f) ^ (1 / (p - 1))) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C, hC_ge1, hnorm⟩ := serrin_harnack_normalized_ball_one (N := N) hp
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨C, hC_pos, fun {hFact} {x₀ R M_f} hR hMf {f} hf_meas hf_bdd {u v} hv_cont huv hv_nn
      hpde x hx y hy ↦ ?_⟩
  obtain ⟨u₁, hv₁_cont, hu₁v, hg₁_meas, hg₁_bdd, hpde₁⟩ :=
    pLaplace_affine_rescale hp hR hMf hf_meas hf_bdd hv_cont huv hpde
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hRpMf_nn : 0 ≤ R ^ p * M_f := mul_nonneg (Real.rpow_nonneg hR.le p) hMf
  set s : ℝ := (R ^ p * M_f) ^ (1 / (p - 1))
  have hs_nn : 0 ≤ s := Real.rpow_nonneg hRpMf_nn _
  have hstep : ∀ ε : ℝ, 0 < ε → v x ≤ C * (v y + s + ε) := by
    intro ε hε
    set k : ℝ := s + ε
    have hk_pos : 0 < k := by linarith
    have hk_inv_pos : 0 < k⁻¹ := inv_pos.mpr hk_pos
    have _ : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) :=
      ⟨by simpa using measure_ball_lt_top (x := (0 : E)) (r := 1)⟩
    let Ω₁ : TopologicalSpace.Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
    let u₂ : W1p volume Ω₁ (ENNReal.ofReal p) := k⁻¹ • u₁ + W1p.const 1
    let v₂ : E → ℝ := fun z ↦ k⁻¹ * v (x₀ + R • z) + 1
    let g₂ : E → ℝ := fun z ↦ (k⁻¹) ^ (p - 1) * (R ^ p * f (x₀ + R • z))
    have hv₂_cont : ContinuousOn v₂ (ball (0 : E) 1) :=
      (continuousOn_const.mul hv₁_cont).add continuousOn_const
    have hu₂v : W1p.value u₂ =ᵐ[volume.restrict (ball (0 : E) 1)] v₂ := by
      filter_upwards [W1p.value_add_const_ae (k⁻¹ • u₁) (1 : ℝ),
        W1p.value_smul_ae k⁻¹ u₁, hu₁v] with z hadd hsmul hv1
      dsimp only [u₂, v₂]
      rw [hadd, hsmul, Pi.smul_apply, smul_eq_mul, hv1]
    have hv₂_lo : ∀ z ∈ ball (0 : E) 1, 1 ≤ v₂ z := by
      intro z hz
      have hmaps : x₀ + R • z ∈ ball x₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
        have hz' : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
        nlinarith
      have hvn : 0 ≤ v (x₀ + R • z) := hv_nn _ hmaps
      dsimp only [v₂]
      nlinarith
    have hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (ball (0 : E) 1)) :=
      hg₁_meas.const_mul _
    have hg₂_bdd : ∀ᵐ z ∂volume.restrict (ball (0 : E) 1), |g₂ z| ≤ 1 := by
      have hs_le_k : s ≤ k := by linarith
      have hpow_le : R ^ p * M_f ≤ k ^ (p - 1) := by
        calc R ^ p * M_f
            = s ^ (p - 1) := by
                rw [← Real.rpow_mul hRpMf_nn, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
          _ ≤ k ^ (p - 1) := Real.rpow_le_rpow hs_nn hs_le_k hp1_pos.le
      have hkinv_pow : (k⁻¹) ^ (p - 1) * k ^ (p - 1) = 1 := by
        rw [← Real.mul_rpow hk_inv_pos.le hk_pos.le, inv_mul_cancel₀ hk_pos.ne', Real.one_rpow]
      filter_upwards [hg₁_bdd] with z hz
      dsimp only [g₂]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_inv_pos _)]
      calc (k⁻¹) ^ (p - 1) * |R ^ p * f (x₀ + R • z)|
          ≤ (k⁻¹) ^ (p - 1) * (R ^ p * M_f) :=
            mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hk_inv_pos.le _)
        _ ≤ (k⁻¹) ^ (p - 1) * k ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hk_inv_pos.le _)
        _ = 1 := hkinv_pow
    have hu₂_grad : W1p.gradient u₂ =ᵐ[volume.restrict (ball (0 : E) 1)]
        fun z ↦ k⁻¹ • W1p.gradient u₁ z := by
      have hgrad_eq : W1p.gradient u₂ = k⁻¹ • W1p.gradient u₁ := by
        dsimp only [u₂]
        rw [W1p.gradient_add_const, W1p.gradient_smul]
      rw [hgrad_eq]
      exact Lp.coeFn_smul k⁻¹ (W1p.gradient u₁)
    have hpde₂ : ∀ φ : 𝓓(Ω₁, ℝ),
        ∫ z in ball (0 : E) 1,
          ⟪pLaplaceVec p (W1p.gradient u₂ z), ∇ (φ : E → ℝ) z⟫_ℝ =
        ∫ z in ball (0 : E) 1, g₂ z * φ z := by
      intro φ
      have hlhs : ∫ z in ball (0 : E) 1,
            ⟪pLaplaceVec p (W1p.gradient u₂ z), ∇ (φ : E → ℝ) z⟫_ℝ =
          (k⁻¹) ^ (p - 1) * ∫ z in ball (0 : E) 1,
            ⟪pLaplaceVec p (W1p.gradient u₁ z), ∇ (φ : E → ℝ) z⟫_ℝ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hu₂_grad] with z hz
        rw [hz, pLaplaceVec_smul_of_nonneg hp hk_inv_pos.le, inner_smul_left, RCLike.conj_to_real]
      have hrhs : ∫ z in ball (0 : E) 1, g₂ z * φ z =
          (k⁻¹) ^ (p - 1) * ∫ z in ball (0 : E) 1, (R ^ p * f (x₀ + R • z)) * φ z := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
        simp only [g₂, mul_assoc]
      rw [hlhs, hrhs, hpde₁ φ]
    set x' : E := R⁻¹ • (x - x₀)
    set y' : E := R⁻¹ • (y - x₀)
    have hx'_mem : x' ∈ ball (0 : E) (1 / 2) := by
      rw [mem_ball, dist_zero_right]
      simp only [x', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      have hx' : ‖x - x₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hx
      have hmul := mul_lt_mul_of_pos_left hx' (inv_pos.2 hR)
      rwa [show R⁻¹ * (R / 2) = 1 / 2 by field_simp [hR.ne']] at hmul
    have hy'_mem : y' ∈ ball (0 : E) (1 / 2) := by
      rw [mem_ball, dist_zero_right]
      simp only [y', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      have hy' : ‖y - x₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hy
      have hmul := mul_lt_mul_of_pos_left hy' (inv_pos.2 hR)
      rwa [show R⁻¹ * (R / 2) = 1 / 2 by field_simp [hR.ne']] at hmul
    have hcomp := hnorm hg₂_meas hg₂_bdd hv₂_cont hu₂v hv₂_lo hpde₂ x' hx'_mem y' hy'_mem
    have hx_eq : x₀ + R • x' = x := by
      simp only [x', smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
    have hy_eq : x₀ + R • y' = y := by
      simp only [y', smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
    dsimp only [v₂] at hcomp
    rw [hx_eq, hy_eq] at hcomp
    have hmul := mul_le_mul_of_nonneg_left hcomp hk_pos.le
    have hl : k * (k⁻¹ * v x + 1) = v x + k := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul, mul_one]
    have hr : k * (C * (k⁻¹ * v y + 1)) = C * (v y + k) := by
      have : k * (C * (k⁻¹ * v y + 1)) = C * (k * (k⁻¹ * v y + 1)) := by ring
      rw [this, mul_add, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul, mul_one]
    rw [hl, hr] at hmul
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h := hstep (δ / C) (div_pos hδ hC_pos)
  have hrew : C * (v y + s + δ / C) = C * (v y + s) + δ := by
    rw [mul_add, mul_div_cancel₀ _ hC_pos.ne']
  linarith

/-- **Unit-ball specialization of Serrin's Harnack inequality**: on `B₁(x₀)`, every continuous
nonnegative weak solution `v` of `-Δ_p u = f` with `|f| ≤ M_f` a.e. satisfies
`v(x) ≤ C * (v(y) + M_f^{1/(p - 1)})` for all `x, y ∈ B_{1/2}(x₀)`. -/
theorem serrin_harnack_ball_one {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {M_f : ℝ},
        0 ≤ M_f →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          AEStronglyMeasurable f (volume.restrict (ball x₀ 1)) →
          (∀ᵐ x ∂volume.restrict (ball x₀ 1), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ 1, isOpen_ball⟩ (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ},
          ContinuousOn v (ball x₀ 1) →
          W1p.value u =ᵐ[volume.restrict (ball x₀ 1)] v →
          (∀ x ∈ ball x₀ 1, 0 ≤ v x) →
          (∀ φ : 𝓓(⟨ball x₀ 1, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ 1,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball x₀ 1, f x * φ x) →
          ∀ x ∈ ball x₀ (1 / 2), ∀ y ∈ ball x₀ (1 / 2),
            v x ≤ C * (v y + M_f ^ (1 / (p - 1))) := by
  obtain ⟨C, hC, hH⟩ := serrin_harnack_inequality (N := N) hp
  refine ⟨C, hC, fun {hFact} {x₀ M_f} hMf {f} hf_meas hf_bdd {u v} hv_cont huv hv_nn hpde
      x hx y hy ↦ ?_⟩
  simpa [Real.one_rpow, one_mul] using
    hH (x₀ := x₀) (R := 1) (M_f := M_f) one_pos hMf hf_meas hf_bdd hv_cont huv hv_nn hpde x hx y hy

/-- **Homogeneous Harnack inequality for nonnegative `p`-harmonic functions**: when `-Δ_p u = 0`
weakly on `B_R(x₀)`, every continuous nonnegative representative `v` satisfies
`v(x) ≤ C * v(y)` for all `x, y ∈ B_{R/2}(x₀)`. -/
theorem serrin_harnack_homogeneous {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ},
        0 < R →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ},
          ContinuousOn v (ball x₀ R) →
          W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v →
          (∀ x ∈ ball x₀ R, 0 ≤ v x) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0) →
          ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
            v x ≤ C * v y := by
  obtain ⟨C, hC, hH⟩ := serrin_harnack_inequality (N := N) hp
  have hexp : 1 / (p - 1) ≠ 0 := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    exact (one_div_pos.mpr hp1).ne'
  refine ⟨C, hC, fun {hFact} {x₀ R} hR {u v} hv_cont huv hv_nn hpde x hx y hy ↦ ?_⟩
  have h0 : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R,
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in ball x₀ R, (0 : ℝ) * φ x := fun φ ↦ by
    simpa only [zero_mul, integral_zero] using hpde φ
  have hres := hH (x₀ := x₀) (R := R) (M_f := 0) hR le_rfl (f := 0)
    aestronglyMeasurable_zero (Filter.Eventually.of_forall fun _ ↦ by simp)
    hv_cont huv hv_nn h0 x hx y hy
  simpa only [mul_zero, Real.zero_rpow hexp, add_zero] using hres

/-- **Supremum–infimum formulation of Serrin's Harnack inequality**: on the half ball
`B_{R/2}(x₀)`, the image `v '' B_{R/2}(x₀)` is bounded above and below with nonnegative infimum,
and `sup_{B_{R/2}(x₀)} v ≤ C * (inf_{B_{R/2}(x₀)} v + (R^p M_f)^{1/(p - 1)})`. -/
theorem serrin_harnack_sSup_sInf {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_f : ℝ},
        0 < R → 0 ≤ M_f →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
          AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
          (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
          {v : EuclideanSpace ℝ (Fin N) → ℝ},
          ContinuousOn v (ball x₀ R) →
          W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v →
          (∀ x ∈ ball x₀ R, 0 ≤ v x) →
          (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
            ∫ x in ball x₀ R,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball x₀ R, f x * φ x) →
          BddAbove (v '' ball x₀ (R / 2)) ∧
            BddBelow (v '' ball x₀ (R / 2)) ∧
            0 ≤ sInf (v '' ball x₀ (R / 2)) ∧
            sSup (v '' ball x₀ (R / 2)) ≤
              C * (sInf (v '' ball x₀ (R / 2)) + (R ^ p * M_f) ^ (1 / (p - 1))) := by
  obtain ⟨C, hC, hH⟩ := serrin_harnack_inequality (N := N) hp
  refine ⟨C, hC, fun {hFact} {x₀ R M_f} hR hMf {f} hf_meas hf_bdd {u v} hv_cont huv hv_nn
      hpde ↦ ?_⟩
  have hR2 : 0 < R / 2 := half_pos hR
  have hx₀_mem : x₀ ∈ ball x₀ (R / 2) := mem_ball_self hR2
  have hne : (v '' ball x₀ (R / 2)).Nonempty := ⟨v x₀, x₀, hx₀_mem, rfl⟩
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hbdd_below : BddBelow (v '' ball x₀ (R / 2)) :=
    ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hv_nn y (hsub hy)⟩
  have hsInf_nn : 0 ≤ sInf (v '' ball x₀ (R / 2)) :=
    le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact hv_nn y (hsub hy))
  have hpt : ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
      v x ≤ C * (v y + (R ^ p * M_f) ^ (1 / (p - 1))) :=
    hH hR hMf hf_meas hf_bdd hv_cont huv hv_nn hpde
  have hbdd_above : BddAbove (v '' ball x₀ (R / 2)) :=
    ⟨C * (v x₀ + (R ^ p * M_f) ^ (1 / (p - 1))),
      by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx x₀ hx₀_mem⟩
  refine ⟨hbdd_above, hbdd_below, hsInf_nn, csSup_le hne ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hlow : v x / C - (R ^ p * M_f) ^ (1 / (p - 1)) ≤ sInf (v '' ball x₀ (R / 2)) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hxy := hpt x hx y hy
    rw [sub_le_iff_le_add, div_le_iff₀ hC]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlow hC.le
  rw [mul_sub, mul_div_cancel₀ _ hC.ne'] at hmul
  linarith

end SerrinHarnackTheorems

/-! ### 2. Base-Case Witnesses and Sharpness Counterexamples (Standard Lean Axioms) -/

section StandardAxiomsWitnesses

private lemma integral_inner_pLaplaceVec_gradient_eq_zero_of_const {N : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    {g₀ : EuclideanSpace ℝ (Fin N)}
    (hg : W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] fun _ ↦ g₀)
    (φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) :
    ∫ x in ball x₀ R,
      ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0 := by
  have hae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x),
        ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (ball x₀ R)]
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x (pLaplaceVec p g₀) := by
    filter_upwards [hg] with x hx
    rw [hx, real_inner_comm, inner_gradient_left]
  rw [integral_congr_ae hae]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (φ.tsupport_subset h), zero_apply]]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (pLaplaceVec p g₀)

/-- **Constant-solution base case (under standard Lean axioms)**: for every `N`, `p > 1`,
`x₀ ∈ ℝ^N`, `R > 0`, `M_f ≥ 0`, and `c ≥ 0`, the constant Sobolev function `u ≡ c` solves
`-Δ_p u = 0` weakly on `B_R(x₀)` and satisfies Serrin's Harnack bound with explicit constant
`C = 1`. -/
theorem serrin_harnack_const {N : ℕ} {p : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {R M_f c : ℝ} (hR : 0 < R) (hMf : 0 ≤ M_f) (hc : 0 ≤ c) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    ∃ u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
      ContinuousOn (fun _ ↦ c) (ball x₀ R) ∧
      W1p.value u =ᵐ[volume.restrict (ball x₀ R)] (fun _ ↦ c) ∧
      (∀ x ∈ ball x₀ R, 0 ≤ (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x) ∧
      (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
        ∫ x in ball x₀ R,
          ⟪pLaplaceVec p (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x in ball x₀ R, (0 : ℝ) * φ x) ∧
      (∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
        c ≤ 1 * (c + (R ^ p * M_f) ^ (1 / (p - 1)))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  have _ : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by simpa using measure_ball_lt_top (x := x₀) (r := R)⟩
  let u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p) := W1p.const c
  have hu_val : W1p.value u =ᵐ[volume.restrict (ball x₀ R)] (fun _ ↦ c) := by
    rw [show W1p.value u = Lp.const (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) c from
      W1p.value_const c]
    exact Lp.coeFn_const (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) c
  have hu_grad : W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)]
      fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) := by
    have hg0 : W1p.gradient u = 0 := W1p.gradient_const c
    rw [hg0]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (volume.restrict (ball x₀ R))
  have hterm : 0 ≤ (R ^ p * M_f) ^ (1 / (p - 1)) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hR.le p) hMf) _
  refine ⟨u, continuousOn_const, hu_val, fun _ _ ↦ hc, fun φ ↦ ?_,
    fun _ _ _ _ ↦ by linarith⟩
  rw [integral_inner_pLaplaceVec_gradient_eq_zero_of_const hu_grad φ]
  simp

private lemma oneDim_dist_single (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    dist (x₀ + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x₀ = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

private lemma oneDim_affine_hasGradientAt (x₀ : EuclideanSpace ℝ (Fin 1)) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * (z 0 - x₀ 0) + b)
      (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g₀ : EuclideanSpace ℝ (Fin 1) := a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * (z 0 - x₀ 0) + b) =
      fun z ↦ (innerSL ℝ g₀) z + (b - a * x₀ 0) := by
    funext z
    simp only [innerSL_apply_apply, g₀, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    ring
  rw [hfun]
  convert (innerSL ℝ g₀).hasFDerivAt.add_const (b - a * x₀ 0) using 1
  ext y
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, g₀]

private lemma oneDim_affine_slope_le {x₀ : EuclideanSpace ℝ (Fin 1)} {R a b : ℝ} (hR : 0 < R)
    (hv_nonneg : ∀ x ∈ ball x₀ R, 0 ≤ a * (x 0 - x₀ 0) + b) :
    |a| * R ≤ b := by
  have hb : 0 ≤ b := by
    have h0 := hv_nonneg x₀ (mem_ball_self hR)
    simpa using h0
  by_contra hlt
  push Not at hlt
  have ha_pos : 0 < |a| := by nlinarith
  let r : ℝ := (R + b / |a|) / 2
  have hdiv_lt : b / |a| < R := (div_lt_iff₀ ha_pos).mpr (by linarith)
  have hr_nonneg : 0 ≤ r := by
    have : 0 ≤ b / |a| := div_nonneg hb ha_pos.le
    dsimp only [r]
    linarith
  have hr_lt_R : r < R := by
    dsimp only [r]
    linarith
  have hbr : b < |a| * r := by
    have hdiv_r : b / |a| < r := by
      dsimp only [r]
      linarith
    calc b = |a| * (b / |a|) := by field_simp [ha_pos.ne']
      _ < |a| * r := mul_lt_mul_of_pos_left hdiv_r ha_pos
  let t : ℝ := if 0 ≤ a then -r else r
  have ht_abs : |t| = r := by
    by_cases ha : 0 ≤ a <;> simp [t, ha, abs_of_nonneg hr_nonneg]
  let z : EuclideanSpace ℝ (Fin 1) := x₀ + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hz_ball : z ∈ ball x₀ R := by
    rw [mem_ball, oneDim_dist_single, ht_abs]
    exact hr_lt_R
  have hz_coord : z 0 - x₀ 0 = t := by
    simp [z]
  have hval := hv_nonneg z hz_ball
  rw [hz_coord] at hval
  by_cases ha : 0 ≤ a
  · simp only [t, ha, ↓reduceIte, abs_of_nonneg ha] at hval hbr
    linarith
  · simp only [t, ha, ↓reduceIte] at hval
    rw [abs_of_neg (lt_of_not_ge ha)] at hbr
    linarith

private lemma oneDim_norm_coord_le (x y : EuclideanSpace ℝ (Fin 1)) :
    |x 0 - y 0| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le (x - y) 0

/-- **One-dimensional `p = 2` affine harmonic base case (under standard Lean axioms)**: every
affine function `v(x) = a * (x 0 - x₀ 0) + b` that is nonnegative on `B_R(x₀) ⊂ ℝ¹` defines a
weak `2`-harmonic function in `W^{1,2}(B_R(x₀))` and satisfies the sharp Harnack inequality
`v(x) ≤ 3 * v(y)` for all `x, y ∈ B_{R/2}(x₀)`. -/
theorem serrin_harnack_oneDim_affine (x₀ : EuclideanSpace ℝ (Fin 1)) {R a b : ℝ} (hR : 0 < R)
    (hv_nonneg : ∀ x ∈ ball x₀ R, 0 ≤ a * (x 0 - x₀ 0) + b) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ a * (x 0 - x₀ 0) + b
    ∃ u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal 2),
      ContinuousOn v (ball x₀ R) ∧
      W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v ∧
      (∀ x ∈ ball x₀ R, 0 ≤ v x) ∧
      (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
        ∫ x in ball x₀ R,
          ⟪pLaplaceVec 2 (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x in ball x₀ R, (0 : ℝ) * φ x) ∧
      (∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2), v x ≤ 3 * v y) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ a * (x 0 - x₀ 0) + b
  let g₀ : EuclideanSpace ℝ (Fin 1) := a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ v x = g₀ := fun x ↦
    (oneDim_affine_hasGradientAt x₀ a b x).gradient
  have hcd : ContDiff ℝ 1 v := by
    let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ g₀
    have hv_eq : v = fun z ↦ ℓ z + (b - a * x₀ 0) := by
      funext z
      simp only [v, ℓ, innerSL_apply_apply, g₀, real_inner_smul_left,
        EuclideanSpace.inner_single_left, map_one, one_mul]
      ring
    rw [hv_eq]
    exact ℓ.contDiff.add contDiff_const
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨ball x₀ R, isOpen_ball⟩) (p := ENNReal.ofReal 2)
      isOpen_univ hcd.contDiffOn (isCompact_closedBall x₀ R)
      ball_subset_closedBall (subset_univ _)
  have hu_grad_const : W1p.gradient u =ᵐ[volume.restrict (ball x₀ R)] fun _ ↦ g₀ := by
    filter_upwards [hu_grad] with x hx
    rw [hx, hgrad x]
  have hslope : |a| * R ≤ b := oneDim_affine_slope_le hR hv_nonneg
  refine ⟨u, hcd.continuous.continuousOn, hu_val, hv_nonneg, fun φ ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [integral_inner_pLaplaceVec_gradient_eq_zero_of_const hu_grad_const φ]
    simp
  · have hx_dist : |x 0 - x₀ 0| ≤ R / 2 :=
      (oneDim_norm_coord_le x x₀).trans (mem_ball.mp hx).le
    have hy_dist : |y 0 - x₀ 0| ≤ R / 2 :=
      (oneDim_norm_coord_le y x₀).trans (mem_ball.mp hy).le
    have hx_bound : v x ≤ (3 / 2 : ℝ) * b := by
      have h1 : a * (x 0 - x₀ 0) ≤ |a| * (R / 2) :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hx_dist (abs_nonneg a))
      dsimp only [v]
      linarith
    have hy_bound : (1 / 2 : ℝ) * b ≤ v y := by
      have h1 : -(|a| * (R / 2)) ≤ a * (y 0 - x₀ 0) := by
        have h2 : |a * (y 0 - x₀ 0)| ≤ |a| * (R / 2) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hy_dist (abs_nonneg a)
        linarith [(abs_le.mp h2).1]
      dsimp only [v]
      linarith
    linarith

/-- **Sharpness of the nonnegativity hypothesis (under standard Lean axioms)**: on
`B₁(0) ⊂ ℝ¹` at `p = 2`, the sign-changing harmonic function `v(x) = x 0` satisfies all
hypotheses of `serrin_harnack_inequality` (with `f = 0`, `M_f = 0`) except nonnegativity on
`B₁(0)`, yet `v(1/4) = 1/4` and `v(-1/4) = -1/4` violate `v x ≤ C * (v y + 0)` for every
`C > 0`. -/
theorem not_serrin_harnack_without_nonneg :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    ∃ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ (ENNReal.ofReal 2),
      ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)] v ∧
      (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩, ℝ),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ⟪pLaplaceVec 2 (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (0 : ℝ) * φ x) ∧
      ∀ C : ℝ, 0 < C →
        ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
          ¬ (v x ≤ C * (v y + ((1 : ℝ) ^ (2 : ℝ) * 0) ^ (1 / ((2 : ℝ) - 1)))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hv_eq : v = fun x ↦ 1 * (x 0 - (0 : EuclideanSpace ℝ (Fin 1)) 0) + 0 := by
    funext x; simp [v]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ v x = e₀ := fun x ↦ by
    have h := oneDim_affine_hasGradientAt (0 : EuclideanSpace ℝ (Fin 1)) 1 0 x
    rw [one_smul] at h
    simpa only [hv_eq] using h.gradient
  have hcd : ContDiff ℝ 1 v := by
    let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
    have hv_inner : v = ℓ := by
      funext x
      simp [v, ℓ, e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hv_inner]
    exact ℓ.contDiff
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩)
      (p := ENNReal.ofReal 2) isOpen_univ hcd.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      ball_subset_closedBall (subset_univ _)
  have hu_grad_const :
      W1p.gradient u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)] fun _ ↦ e₀ := by
    filter_upwards [hu_grad] with x hx
    rw [hx, hgrad x]
  refine ⟨u, hcd.continuous.continuousOn, hu_val, fun φ ↦ ?_, fun C hC ↦ ?_⟩
  · rw [integral_inner_pLaplaceVec_gradient_eq_zero_of_const hu_grad_const φ]
    simp
  · let x : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • e₀
    let y : EuclideanSpace ℝ (Fin 1) := (-1 / 4 : ℝ) • e₀
    have hnorm_e₀ : ‖e₀‖ = 1 := by
      simp [e₀, EuclideanSpace.single, PiLp.norm_single]
    have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hnorm_e₀, mul_one]
      norm_num
    have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hnorm_e₀, mul_one]
      norm_num
    refine ⟨x, hx_ball, y, hy_ball, ?_⟩
    have hvx : x 0 = 1 / 4 := by simp [x, e₀]
    have hvy : y 0 = -1 / 4 := by simp [y, e₀]
    rw [hvx, hvy, mul_zero, show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num,
      Real.zero_rpow one_ne_zero, add_zero]
    linarith

/-- **Sharpness of the inhomogeneous source term (under standard Lean axioms)**: on `B₁(0) ⊂ ℝ¹`
at `p = 2`, the nonnegative quadratic function `v(x) = (x 0)²` solves `-Δ_2 v = -2` weakly on
`B₁(0)` (so `M_f = 2`), yet `v(0) = 0` and `v(1/4) = 1/16 > 0`, refuting any pure homogeneous
bound `v x ≤ C * v y` on `B_{1/2}(0)`. -/
theorem not_serrin_harnack_without_rhs_term :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
    ∃ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ (ENNReal.ofReal 2),
      ContinuousOn v (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)] v ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, 0 ≤ v x) ∧
      (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩, ℝ),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ⟪pLaplaceVec 2 (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (-2 : ℝ) * φ x) ∧
      ∀ C : ℝ, 0 < C →
        ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
          ¬ (v x ≤ C * v y) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
  have hℓ : ∀ x : EuclideanSpace ℝ (Fin 1), ℓ x = x 0 := fun x ↦ by
    simp [ℓ, e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hv_eq : v = fun x ↦ (ℓ x) ^ 2 := funext fun x ↦ by simp only [v, hℓ]
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt v ((2 * x 0) • ℓ) x := fun x ↦ by
    rw [hv_eq]
    have hsq : HasFDerivAt (fun z ↦ ℓ z * ℓ z) (ℓ x • ℓ + ℓ x • ℓ) x :=
      ℓ.hasFDerivAt.mul ℓ.hasFDerivAt
    have hsq' : HasFDerivAt (fun z ↦ (ℓ z) ^ 2) ((2 * x 0) • ℓ) x := by
      convert hsq using 1
      · funext z; ring
      · ext y; simp [hℓ]; ring
    exact hsq'
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ v x = (2 * x 0) • e₀ := fun x ↦ by
    have hg : HasGradientAt v ((2 * x 0) • e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfderiv x using 1
      ext y
      simp [ℓ, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    exact hg.gradient
  have hcd : ContDiff ℝ 1 v := by
    rw [hv_eq]
    exact ℓ.contDiff.pow 2
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩)
      (p := ENNReal.ofReal 2) isOpen_univ hcd.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      ball_subset_closedBall (subset_univ _)
  refine ⟨u, hcd.continuous.continuousOn, hu_val, fun x _ ↦ sq_nonneg (x 0), fun φ ↦ ?_,
    fun C _ ↦ ?_⟩
  · have hae : (fun x ↦ ⟪pLaplaceVec 2 (W1p.gradient u x),
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)]
        fun x ↦ (2 * x 0) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ := by
      filter_upwards [hu_grad] with x hx
      rw [hx, pLaplaceVec_two, hgrad x, real_inner_smul_left, real_inner_comm,
        inner_gradient_left]
    rw [integral_congr_ae hae]
    have hsetL : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          (2 * x 0) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ =
        ∫ x, (2 * x 0) * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (φ.tsupport_subset h), zero_apply, mul_zero]
    have hsetR : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (-2 : ℝ) * φ x =
        -∫ x, (2 : ℝ) * φ x := by
      rw [← integral_neg]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans
        (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]
    rw [hsetL, hsetR]
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * x 0
    have hg_eq : g = fun x ↦ 2 * ℓ x := funext fun x ↦ by simp only [g, hℓ]
    have hg_deriv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt g ((2 : ℝ) • ℓ) x := fun x ↦ by
      rw [hg_eq]
      exact ℓ.hasFDerivAt.const_mul (2 : ℝ)
    have hg_fderiv_e₀ : ∀ x : EuclideanSpace ℝ (Fin 1), fderiv ℝ g x e₀ = 2 := fun x ↦ by
      rw [(hg_deriv x).fderiv]
      simp [ℓ, e₀, innerSL_apply_apply]
    have hsupp_prod : HasCompactSupport (fun x ↦ g x * φ x) :=
      φ.hasCompactSupport.mul_left
    have hsupp_dphi :
        HasCompactSupport (fun x ↦ g x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀) :=
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) e₀).mul_left
    have hsupp_dg : HasCompactSupport (fun x ↦ fderiv ℝ g x e₀ * φ x) :=
      φ.hasCompactSupport.mul_left
    have hint1 : Integrable (fun x ↦ g x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀)
        volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hsupp_dphi
      exact (continuous_const.mul (ℓ.continuous.congr fun x ↦ hℓ x)).mul
        (((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hint2 : Integrable (fun x ↦ fderiv ℝ g x e₀ * φ x) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hsupp_dg
      simp_rw [hg_fderiv_e₀]
      exact continuous_const.mul φ.continuous
    have hint3 : Integrable (fun x ↦ g x * φ x) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hsupp_prod
      exact (continuous_const.mul (ℓ.continuous.congr fun x ↦ hℓ x)).mul φ.continuous
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := g) (g := (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) (v := e₀)
      hint2 hint1 hint3
      (fun x _ ↦ (hg_deriv x).differentiableAt)
      (fun x _ ↦ (φ.contDiff.of_le (by simp)).differentiable one_ne_zero x)
    simpa only [hg_fderiv_e₀] using hibp
  · let x : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • e₀
    have hnorm_e₀ : ‖e₀‖ = 1 := by
      simp [e₀, EuclideanSpace.single, PiLp.norm_single]
    have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hnorm_e₀, mul_one]
      norm_num
    have hy_ball : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
      mem_ball_self (by norm_num)
    refine ⟨x, hx_ball, 0, hy_ball, ?_⟩
    have hvx : x 0 = 1 / 4 := by simp [x, e₀]
    rw [hvx]
    norm_num

end StandardAxiomsWitnesses

end NonlinearPotentialPDE
