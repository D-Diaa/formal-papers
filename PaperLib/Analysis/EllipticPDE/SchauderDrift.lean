/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption

/-!
# Scaled Interior `C^{2,α}` Schauder Bounds with Drift and `C²` Compactness

This module extends the scaled interior `C^{2,α}` Schauder estimate of
`TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled` to second-order non-divergence-form
elliptic operators with a Hölder-continuous first-order drift term `b · ∇u`, requiring only a
supremum bound on `u` and a Hölder bound on `L u` (with no a priori bounds on `Du` or `D²u`), and
establishes the companion Arzelà–Ascoli `C²` subsequential compactness theorem on closed Euclidean
balls.

## Main declarations

* `TauCeti.PDE.exists_c2alpha_interior_bounds_of_sum_smul_fderiv_fderiv_add_fderiv`: interior
  `C^{2,α}` Schauder estimate with lower-order drift on `closedBall x₀ r` from `|u| ≤ Mu` and
  `[L u]_{α; ball x₀ (2r)} ≤ K`, yielding uniform bounds on `[D²u]_α`, `‖Du‖`, and `‖D²u‖`.
* `TauCeti.PDE.exists_c2_subseq_of_uniform_c2alpha_ball`: Arzelà–Ascoli `C²` subsequential
  compactness on `closedBall x₀ r` for a sequence of `C²` functions with uniform `C^{2,α}` bounds.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Scaled interior `C^{2,α}` Schauder estimate with drift -/

/-- Arithmetic for one covering step with first-order drift: bounds the principal-part Schauder
constant plus the distant-point contribution in terms of `K`, `δ^{-(2+α)} Mu`, and `κ^α H`. -/
private theorem covering_step_drift_le {Cs Mb Kb K Mu H r δ κ α : ℝ}
    (hCs : 0 ≤ Cs) (hMb : 0 ≤ Mb) (hKb : 0 ≤ Kb) (hMu : 0 ≤ Mu) (hH : 0 ≤ H)
    (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hα0 : 0 ≤ α) :
    let N₁ := Mu / (κ * δ) + H * (κ * δ) ^ (1 + α)
    let N₂ := 2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ α
    Cs * ((δ / 4) ^ (-(2 + α)) * Mu + (K + (N₁ * Kb + Mb * (N₂ * (4 * r) ^ (1 - α))))) +
      2 * N₂ * (δ / 4) ^ (-α) ≤
    Cs * K +
      (Cs * (4 : ℝ) ^ (2 + α) + Cs * Kb * κ⁻¹ * r ^ (1 + α) +
        2 * Cs * Mb * (4 * r) ^ (1 - α) * κ⁻¹ ^ 2 * r ^ α +
        4 * (4 : ℝ) ^ α * κ⁻¹ ^ 2) * δ ^ (-(2 + α)) * Mu +
      (Cs * Kb * r ^ (1 + α) + 3 * Cs * Mb * (4 * r) ^ (1 - α) * r ^ α +
        6 * (4 : ℝ) ^ α) * κ ^ α * H := by
  intro N₁ N₂
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hδα : (δ / 4) ^ (-α) = (4 : ℝ) ^ α * δ ^ (-α) := by
    rw [Real.div_rpow hδ.le h4pos.le, Real.rpow_neg h4pos.le, div_inv_eq_mul, mul_comm]
  have hδ2α : (δ / 4) ^ (-(2 + α)) = (4 : ℝ) ^ (2 + α) * δ ^ (-(2 + α)) := by
    rw [Real.div_rpow hδ.le h4pos.le, Real.rpow_neg h4pos.le, div_inv_eq_mul, mul_comm]
  have hκδα : (κ * δ) ^ α = κ ^ α * δ ^ α := Real.mul_rpow hκ.le hδ.le
  have hκδ1α : (κ * δ) ^ (1 + α) = κ * κ ^ α * δ ^ (1 + α) := by
    rw [Real.mul_rpow hκ.le hδ.le, Real.rpow_add hκ, Real.rpow_one]
  have hδ1 : (δ : ℝ)⁻¹ = δ ^ (1 + α) * δ ^ (-(2 + α)) := by
    rw [← Real.rpow_add hδ, show 1 + α + -(2 + α) = -1 by ring, Real.rpow_neg_one]
  have hδ2 : (δ ^ 2)⁻¹ = δ ^ α * δ ^ (-(2 + α)) := by
    rw [← Real.rpow_add hδ, show α + -(2 + α) = -(2 : ℝ) by ring, Real.rpow_neg hδ.le,
      Real.rpow_two]
  have hδ2α' : (δ ^ 2)⁻¹ * δ ^ (-α) = δ ^ (-(2 + α)) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ,
      show -(2 : ℝ) + -α = -(2 + α) by ring]
  have hδα_cancel : δ ^ α * δ ^ (-α) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  have hδrα : δ ^ α ≤ r ^ α := Real.rpow_le_rpow hδ.le hδr hα0
  have hδr1α : δ ^ (1 + α) ≤ r ^ (1 + α) := Real.rpow_le_rpow hδ.le hδr (by linarith)
  have hN₁ : N₁ ≤ κ⁻¹ * r ^ (1 + α) * δ ^ (-(2 + α)) * Mu + r ^ (1 + α) * κ ^ α * H := by
    have h1 : Mu / (κ * δ) ≤ κ⁻¹ * r ^ (1 + α) * δ ^ (-(2 + α)) * Mu := by
      have heq : Mu / (κ * δ) = κ⁻¹ * δ ^ (1 + α) * δ ^ (-(2 + α)) * Mu := by
        rw [div_eq_mul_inv, mul_inv, hδ1]
        ring
      rw [heq]
      gcongr
    have h2 : H * (κ * δ) ^ (1 + α) ≤ r ^ (1 + α) * κ ^ α * H := by
      rw [hκδ1α]
      have hκle : κ * κ ^ α ≤ κ ^ α := mul_le_of_le_one_left (by positivity) hκ1
      calc H * (κ * κ ^ α * δ ^ (1 + α))
          = (κ * κ ^ α) * δ ^ (1 + α) * H := by ring
        _ ≤ κ ^ α * r ^ (1 + α) * H := by gcongr
        _ = r ^ (1 + α) * κ ^ α * H := by ring
    exact add_le_add h1 h2
  have hN₂ : N₂ ≤ 2 * κ⁻¹ ^ 2 * r ^ α * δ ^ (-(2 + α)) * Mu + 3 * r ^ α * κ ^ α * H := by
    have h1 : 2 * Mu / (κ * δ) ^ 2 ≤ 2 * κ⁻¹ ^ 2 * r ^ α * δ ^ (-(2 + α)) * Mu := by
      have heq : 2 * Mu / (κ * δ) ^ 2 = 2 * κ⁻¹ ^ 2 * δ ^ α * δ ^ (-(2 + α)) * Mu := by
        rw [mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow, hδ2]
        ring
      rw [heq]
      gcongr
    have h2 : 3 * H * (κ * δ) ^ α ≤ 3 * r ^ α * κ ^ α * H := by
      rw [hκδα]
      calc 3 * H * (κ ^ α * δ ^ α) = 3 * δ ^ α * κ ^ α * H := by ring
        _ ≤ 3 * r ^ α * κ ^ α * H := by gcongr
    exact add_le_add h1 h2
  have hfar : 2 * N₂ * (δ / 4) ^ (-α) =
      4 * (4 : ℝ) ^ α * κ⁻¹ ^ 2 * δ ^ (-(2 + α)) * Mu + 6 * (4 : ℝ) ^ α * κ ^ α * H := by
    simp only [N₂]
    rw [hδα, hκδα]
    have h1 : 2 * (2 * Mu / (κ * δ) ^ 2) * ((4 : ℝ) ^ α * δ ^ (-α)) =
        4 * (4 : ℝ) ^ α * κ⁻¹ ^ 2 * δ ^ (-(2 + α)) * Mu := by
      rw [mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← hδ2α']
      ring
    have h2 : 2 * (3 * H * (κ ^ α * δ ^ α)) * ((4 : ℝ) ^ α * δ ^ (-α)) =
        6 * (4 : ℝ) ^ α * κ ^ α * H := by
      calc 2 * (3 * H * (κ ^ α * δ ^ α)) * ((4 : ℝ) ^ α * δ ^ (-α))
          = 6 * (4 : ℝ) ^ α * κ ^ α * H * (δ ^ α * δ ^ (-α)) := by ring
        _ = 6 * (4 : ℝ) ^ α * κ ^ α * H := by rw [hδα_cancel, mul_one]
    linarith
  have h4r : 0 ≤ (4 * r) ^ (1 - α) := by positivity
  have hterm1 : Cs * (N₁ * Kb) ≤
      Cs * Kb * κ⁻¹ * r ^ (1 + α) * δ ^ (-(2 + α)) * Mu + Cs * Kb * r ^ (1 + α) * κ ^ α * H := by
    calc Cs * (N₁ * Kb) ≤ Cs * ((κ⁻¹ * r ^ (1 + α) * δ ^ (-(2 + α)) * Mu +
            r ^ (1 + α) * κ ^ α * H) * Kb) := by gcongr
      _ = _ := by ring
  have hterm2 : Cs * (Mb * (N₂ * (4 * r) ^ (1 - α))) ≤
      2 * Cs * Mb * (4 * r) ^ (1 - α) * κ⁻¹ ^ 2 * r ^ α * δ ^ (-(2 + α)) * Mu +
        3 * Cs * Mb * (4 * r) ^ (1 - α) * r ^ α * κ ^ α * H := by
    calc Cs * (Mb * (N₂ * (4 * r) ^ (1 - α)))
        ≤ Cs * (Mb * ((2 * κ⁻¹ ^ 2 * r ^ α * δ ^ (-(2 + α)) * Mu +
            3 * r ^ α * κ ^ α * H) * (4 * r) ^ (1 - α))) := by gcongr
      _ = _ := by ring
  rw [hδ2α, hfar]
  linarith

/-- One covering step for the interior `C^{2,α}` Schauder estimate with drift: bounds the Hölder
seminorm of `D²u` on `closedBall x₀ s` by half its value on `closedBall x₀ t` plus a singular
`Mu` term and `Cs * K`. -/
private theorem nnHolderNorm_closedBall_le_of_lt_drift
    {α : ℝ≥0} (hα1 : α < 1) {lam Lam r Cs κ : ℝ}
    (hr : 0 < r) (hCs : 0 ≤ Cs) (hκ : 0 < κ) (hκ4 : 4 * κ ≤ 1)
    {Ka Mb Kb : ℝ≥0}
    (hCs_est : ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {y : E} {ρ : ℝ}
      {Ka' Mu' K' : ℝ≥0} {u : E → ℝ}, 0 < ρ → UniformlyEllipticOn (ball y (2 * ρ)) a lam Lam →
      (∀ i j, HolderOnWith Ka' α (fun x ↦ a x i j) (ball y (2 * ρ))) →
      Ka' * ρ ^ (α : ℝ) ≤ (Ka * r.toNNReal ^ (α : ℝ) : ℝ≥0) →
      ContDiffOn ℝ 2 u (ball y (2 * ρ)) → (∀ x ∈ ball y (2 * ρ), |u x| ≤ Mu') →
      (∀ σ < 2 * ρ, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall y σ)) →
      HolderOnWith K' α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball y (2 * ρ)) →
      HolderOnWith (Cs * (ρ ^ (-(2 + (α : ℝ))) * Mu' + K')).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall y ρ))
    (hκα : (Cs * Kb * r ^ (1 + (α : ℝ)) + 3 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * r ^ (α : ℝ) +
      6 * (4 : ℝ) ^ (α : ℝ)) * κ ^ (α : ℝ) ≤ 1 / 2)
    {x₀ : E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {u : E → ℝ}
    {Mu K H : ℝ≥0} {s t : ℝ}
    (hA : UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam)
    (hKa : ∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (ball x₀ (2 * r)))
    (hMb : ∀ x ∈ ball x₀ (2 * r), ‖b x‖ ≤ Mb) (hKb : HolderOnWith Kb α b (ball x₀ (2 * r)))
    (hu : ContDiffOn ℝ 2 u (ball x₀ (2 * r))) (hMu : ∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu)
    (hK : HolderOnWith K α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
      (ball x₀ (2 * r)))
    (hst : s < t) (ht : t < 2 * r) (hts : t - s ≤ 2 * r)
    (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall x₀ t)) :
    (nnHolderNorm α ((closedBall x₀ s).domRestrict (iteratedFDeriv ℝ 2 u)) : ℝ) ≤
      1 / 2 * H +
        (Cs * (4 : ℝ) ^ (2 + (α : ℝ)) + Cs * Kb * κ⁻¹ * r ^ (1 + (α : ℝ)) +
          2 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * κ⁻¹ ^ 2 * r ^ (α : ℝ) +
          4 * (4 : ℝ) ^ (α : ℝ) * κ⁻¹ ^ 2) * (2 : ℝ) ^ (2 + (α : ℝ)) * Mu *
          (t - s) ^ (-(2 + (α : ℝ))) +
        Cs * K := by
  have hα1' : (α : ℝ) ≤ 1 := hα1.le
  set δ : ℝ := (t - s) / 2 with hδ_def
  set m : ℝ := (s + t) / 2 with hm_def
  have hδ0 : 0 < δ := by linarith [hδ_def]
  have hδr : δ ≤ r := by linarith [hδ_def]
  have hm2r : m < 2 * r := by linarith [hm_def]
  have hm_sub : ball x₀ m ⊆ ball x₀ (2 * r) := ball_subset_ball hm2r.le
  have hε : 0 < κ * δ := by positivity
  -- Interpolation on `ball x₀ m`: for `z ∈ ball x₀ m`, `closedBall z (2 κ δ) ⊆ closedBall x₀ t`.
  have hint : ∀ z ∈ ball x₀ m,
      ‖fderiv ℝ u z‖ ≤ Mu / (κ * δ) + H * (κ * δ) ^ (1 + (α : ℝ)) ∧
        ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ) := by
    intro z hz
    rw [mem_ball] at hz
    have hsub : closedBall z (2 * (κ * δ)) ⊆ closedBall x₀ t := fun w hw ↦ by
      rw [mem_closedBall] at hw ⊢
      have : 2 * (κ * δ) ≤ δ / 2 := by nlinarith
      linarith [dist_triangle w z x₀, hδ_def, hm_def]
    have hM' : ∀ y ∈ closedBall x₀ t, ‖u y‖ ≤ Mu := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact hMu y (closedBall_subset_ball ht hy)
    exact ⟨hH.norm_fderiv_le_of_contDiffOn isOpen_ball hu (closedBall_subset_ball ht) hM' hε
        ((closedBall_subset_closedBall (by linarith)).trans hsub),
      hH.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu (closedBall_subset_ball ht)
        hM' hε hsub⟩
  set N₁ : ℝ≥0 := (Mu / (κ * δ) + H * (κ * δ) ^ (1 + (α : ℝ))).toNNReal
  set N₂ : ℝ≥0 := (2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ)).toNNReal
  have hN₁ : (N₁ : ℝ) = Mu / (κ * δ) + H * (κ * δ) ^ (1 + (α : ℝ)) :=
    Real.coe_toNNReal _ (by positivity)
  have hN₂ : (N₂ : ℝ) = 2 * Mu / (κ * δ) ^ 2 + 3 * H * (κ * δ) ^ (α : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  -- `Du` is `N₂`-Lipschitz on the convex ball `ball x₀ m`, hence `α`-Hölder there.
  set H₁ : ℝ≥0 := (N₂ * (4 * r) ^ (1 - (α : ℝ))).toNNReal
  have hH₁ : (H₁ : ℝ) = N₂ * (4 * r) ^ (1 - (α : ℝ)) := Real.coe_toNNReal _ (by positivity)
  have hDu_hol : HolderOnWith H₁ α (fderiv ℝ u) (ball x₀ m) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hdiff : ∀ z ∈ ball x₀ m, DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz ↦
      ((hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hm_sub hz))
    have hD2 : ∀ z ∈ ball x₀ m, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ (N₂ : ℝ) := fun z hz ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hN₂]
      exact (hint z hz).2
    have hlip : dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ (N₂ : ℝ) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_ball x₀ m).norm_image_sub_le_of_norm_fderiv_le hdiff hD2 hy hx
    have hdiam : dist x y ≤ 4 * r := by
      rw [mem_ball] at hx hy
      linarith [dist_triangle_right x y x₀]
    rw [hH₁]
    calc dist (fderiv ℝ u x) (fderiv ℝ u y)
        ≤ (N₂ : ℝ) * dist x y := hlip
      _ = (N₂ : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          rw [← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 hα1') α.coe_nonneg,
            sub_add_cancel, Real.rpow_one]
      _ ≤ (N₂ : ℝ) * ((4 * r) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = (N₂ : ℝ) * (4 * r) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring
  -- Hölder bound on the drift term `b · ∇u`, hence on the principal part `L₀ u = L u - b · ∇u`.
  have hdrift : HolderOnWith (N₁ * Kb + Mb * H₁) α (fun x ↦ fderiv ℝ u x (b x)) (ball x₀ m) := by
    have h := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).holderOnWith_comp₂ hDu_hol (hKb.mono hm_sub)
      (fun x hx ↦ hN₁ ▸ (hint x hx).1) (fun x hx ↦ hMb x (hm_sub hx))
    simp only [ContinuousLinearMap.id_apply] at h
    exact h.mono_const (mul_le_of_le_one_left zero_le (by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.norm_id_le))
  set K₀ : ℝ≥0 := K + (N₁ * Kb + Mb * H₁)
  have hprin : HolderOnWith K₀ α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ m) := by
    have h := (hK.mono hm_sub).sub hdrift
    simp only [Pi.sub_def, add_sub_cancel_right] at h
    exact h
  -- Apply the scaled principal-part estimate on each ball `closedBall y (δ / 4)`.
  set Kloc : ℝ≥0 := (Cs * ((δ / 4) ^ (-(2 + (α : ℝ))) * Mu + K₀)).toNNReal
  have hKloc : (Kloc : ℝ) = Cs * ((δ / 4) ^ (-(2 + (α : ℝ))) * Mu + K₀) :=
    Real.coe_toNNReal _ (by positivity)
  have hloc : ∀ y ∈ closedBall x₀ s,
      HolderOnWith Kloc α (iteratedFDeriv ℝ 2 u) (closedBall y (δ / 4)) := fun y hy ↦ by
    have hsubm : ball y (2 * (δ / 4)) ⊆ ball x₀ m := fun w hw ↦ by
      rw [mem_ball] at hw ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle w y x₀, hδ_def, hm_def]
    have hsub2r : ball y (2 * (δ / 4)) ⊆ ball x₀ (2 * r) := hsubm.trans hm_sub
    have hscale : (Ka : ℝ) * (δ / 4) ^ (α : ℝ) ≤ (Ka * r.toNNReal ^ (α : ℝ) : ℝ≥0) := by
      push_cast
      rw [Real.coe_toNNReal r hr.le]
      gcongr
      linarith
    refine hCs_est (by linarith) (hA.mono_set hsub2r) (fun i j ↦ (hKa i j).mono hsub2r) hscale
      (hu.mono hsub2r) (fun w hw ↦ hMu w (hsub2r hw)) (fun σ hσ ↦ ⟨H, hH.mono fun w hw ↦ ?_⟩)
      (hprin.mono hsubm)
    rw [mem_closedBall] at hw hy ⊢
    linarith [dist_triangle w y x₀, hδ_def]
  -- Combine nearby and distant points on `closedBall x₀ s`.
  have hs_sub : closedBall x₀ s ⊆ ball x₀ m := closedBall_subset_ball (by linarith [hm_def])
  have hfar : ∀ x ∈ closedBall x₀ s, ∀ y ∈ closedBall x₀ s,
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ ((2 * N₂ : ℝ≥0) : ℝ) :=
    fun x hx y hy ↦ by
      refine (dist_le_norm_add_norm _ _).trans ?_
      have hx' := (hint x (hs_sub hx)).2
      have hy' := (hint y (hs_sub hy)).2
      push_cast
      rw [hN₂]
      linarith
  set δ₄ : ℝ≥0 := ⟨δ / 4, by linarith⟩
  have hδ₄ : 0 < δ₄ := by rw [← NNReal.coe_pos]; change 0 < δ / 4; linarith
  have hcov := HolderOnWith.of_dist_lt_of_dist_le hδ₄
    (fun x hx y hy hxy ↦ (hloc x hx).dist_le (mem_closedBall_self (by positivity))
      (by rw [mem_closedBall, dist_comm]; exact_mod_cast hxy.le)) hfar
  have hΦs := NNReal.coe_le_coe.2 hcov.holderWith.nnholderNorm_le
  push_cast at hΦs
  rw [hKloc] at hΦs
  simp only [K₀, NNReal.coe_add, NNReal.coe_mul, hH₁, hN₁, hN₂] at hΦs
  have hδ₄_coe : (δ₄ : ℝ) = δ / 4 := rfl
  rw [hδ₄_coe] at hΦs
  have harith := covering_step_drift_le (K := K) (H := H) hCs Mb.coe_nonneg Kb.coe_nonneg
    Mu.coe_nonneg H.coe_nonneg hr hδ0 hδr hκ (by linarith) α.coe_nonneg
  have hδp : δ ^ (-(2 + (α : ℝ))) = (2 : ℝ) ^ (2 + (α : ℝ)) * (t - s) ^ (-(2 + (α : ℝ))) := by
    simp only [hδ_def]
    rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  calc (nnHolderNorm α ((closedBall x₀ s).domRestrict (iteratedFDeriv ℝ 2 u)) : ℝ)
      ≤ Cs * K +
          (Cs * (4 : ℝ) ^ (2 + (α : ℝ)) + Cs * Kb * κ⁻¹ * r ^ (1 + (α : ℝ)) +
            2 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * κ⁻¹ ^ 2 * r ^ (α : ℝ) +
            4 * (4 : ℝ) ^ (α : ℝ) * κ⁻¹ ^ 2) * δ ^ (-(2 + (α : ℝ))) * Mu +
          (Cs * Kb * r ^ (1 + (α : ℝ)) + 3 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * r ^ (α : ℝ) +
            6 * (4 : ℝ) ^ (α : ℝ)) * κ ^ (α : ℝ) * H := hΦs.trans harith
    _ ≤ Cs * K +
          (Cs * (4 : ℝ) ^ (2 + (α : ℝ)) + Cs * Kb * κ⁻¹ * r ^ (1 + (α : ℝ)) +
            2 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * κ⁻¹ ^ 2 * r ^ (α : ℝ) +
            4 * (4 : ℝ) ^ (α : ℝ) * κ⁻¹ ^ 2) * δ ^ (-(2 + (α : ℝ))) * Mu +
          1 / 2 * H := by gcongr
    _ = _ := by rw [hδp]; ring

/-- **Interior scaled `C^{2,α}` Schauder estimate with lower-order drift.** Let `0 < α < 1`,
`r > 0`, and let ellipticity bounds `λ, Λ` and coefficient bounds `K_a, M_b, K_b` be given.
There exists `C > 0` (depending only on `n, α, λ, Λ, r, K_a, M_b, K_b`) such that for every ball
`ball x₀ (2r)`, every uniformly elliptic coefficient field `a` with entrywise `α`-Hölder constant
`K_a`, every drift `b` bounded by `M_b` and `α`-Hölder with constant `K_b`, and every `C²`
function `u` on `ball x₀ (2r)` with `|u| ≤ M_u`, `D²u` qualitatively `α`-Hölder on every smaller
closed ball, and `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u` `α`-Hölder with constant `K` on `ball x₀ (2r)`,
both `[D²u]_{α; closedBall x₀ r}` and the suprema of `‖Du‖` and `‖D²u‖` on `closedBall x₀ r` are
bounded by `C (M_u + K)`. -/
theorem exists_c2alpha_interior_bounds_of_sum_smul_fderiv_fderiv_add_fderiv
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) {r : ℝ} (hr : 0 < r)
    (Ka Mb Kb : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E}
        {u : E → ℝ} {Mu K : ℝ≥0},
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
        (∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (ball x₀ (2 * r))) →
        (∀ x ∈ ball x₀ (2 * r), ‖b x‖ ≤ Mb) →
        HolderOnWith Kb α b (ball x₀ (2 * r)) →
        ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
          (ball x₀ (2 * r)) →
        HolderOnWith (C * (Mu + K)).toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) ∧
          (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ u x‖ ≤ C * (Mu + K)) ∧
          ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mu + K) := by
  set M : ℝ≥0 := Ka * r.toNNReal ^ (α : ℝ)
  obtain ⟨Cs, hCs, hCs_est⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := n) hα hα1 lam Lam M
  have hα' : (0 : ℝ) < α := hα
  set B_H : ℝ := Cs * Kb * r ^ (1 + (α : ℝ)) +
    3 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * r ^ (α : ℝ) + 6 * (4 : ℝ) ^ (α : ℝ)
  obtain ⟨κ₀, hκ₀, hκ₀1, hκ₀C⟩ :=
    Real.exists_pos_le_one_mul_rpow_le B_H hα' (by norm_num : (0 : ℝ) < 1 / 2)
  set κ : ℝ := κ₀ / 4
  have hκ : 0 < κ := by positivity
  have hκ4 : 4 * κ ≤ 1 := by simp only [κ]; linarith
  have hκα : B_H * κ ^ (α : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ.le (by simp only [κ]; linarith) α.coe_nonneg)
      (by positivity)).trans hκ₀C
  obtain ⟨C₃, hC₃, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2)
    (by norm_num) (by norm_num) (2 + (α : ℝ))
  set A₀ : ℝ := (Cs * (4 : ℝ) ^ (2 + (α : ℝ)) + Cs * Kb * κ⁻¹ * r ^ (1 + (α : ℝ)) +
    2 * Cs * Mb * (4 * r) ^ (1 - (α : ℝ)) * κ⁻¹ ^ 2 * r ^ (α : ℝ) +
    4 * (4 : ℝ) ^ (α : ℝ) * κ⁻¹ ^ 2) * (2 : ℝ) ^ (2 + (α : ℝ))
  have hA₀ : 0 ≤ A₀ := by positivity
  set C_H : ℝ := C₃ * (A₀ * (r / 2) ^ (-(2 + (α : ℝ))) + Cs)
  have hC_H : 0 ≤ C_H := by positivity
  set C₁ : ℝ := 8 / r + C_H * (r / 8) ^ (1 + (α : ℝ))
  set C₂ : ℝ := 128 / r ^ 2 + 3 * C_H * (r / 8) ^ (α : ℝ)
  set C : ℝ := 1 + C_H + C₁ + C₂
  have hC_pos : 0 < C := by positivity
  have hCH_le : C_H ≤ C := by
    simp only [C]
    linarith [show 0 ≤ C₁ by positivity, show 0 ≤ C₂ by positivity]
  have hC1_le : C₁ ≤ C := by simp only [C]; linarith [show 0 ≤ C₂ by positivity]
  have hC2_le : C₂ ≤ C := by simp only [C]; linarith [show 0 ≤ C₁ by positivity]
  refine ⟨C, hC_pos, fun {x₀ a b u Mu K} hA hKa hMb hKb hu hMu hV hK ↦ ?_⟩
  set ΦN : ℝ → ℝ≥0 := fun s ↦ nnHolderNorm α ((closedBall x₀ s).domRestrict (iteratedFDeriv ℝ 2 u))
  have hΦhol : ∀ s < 2 * r, HolderOnWith (ΦN s) α (iteratedFDeriv ℝ 2 u) (closedBall x₀ s) :=
    fun s hs ↦ by
      obtain ⟨V, hV'⟩ := hV s hs
      exact HolderWith.restrict_iff.1 hV'.holderWith.memHolder.holderWith
  have hΦle : ∀ s (V : ℝ≥0), HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ s) →
      (ΦN s : ℝ) ≤ V := fun s V h ↦ NNReal.coe_le_coe.2 h.holderWith.nnholderNorm_le
  -- Absorption on `[5r/4, 7r/4]` yields a bound on `ΦN (5r/4)`.
  have hstep : ∀ s t, 5 * r / 4 ≤ s → s < t → t ≤ 7 * r / 4 →
      (ΦN s : ℝ) ≤ 1 / 2 * ΦN t + (A₀ * Mu) * (t - s) ^ (-(2 + (α : ℝ))) + Cs * K := by
    intro s t hrs hst ht
    have ht2 : t < 2 * r := by linarith
    have hres := nnHolderNorm_closedBall_le_of_lt_drift hα1 hr hCs hκ hκ4 hCs_est hκα
      hA hKa hMb hKb hu hMu hK hst ht2 (by linarith) (hΦhol t ht2)
    simpa only [A₀, mul_assoc] using hres
  have hbdd : BddAbove ((fun s ↦ (ΦN s : ℝ)) '' Icc (5 * r / 4) (7 * r / 4)) := by
    refine ⟨ΦN (7 * r / 4), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hΦle s _ ((hΦhol (7 * r / 4) (by linarith)).mono (closedBall_subset_closedBall hs.2))
  have hΦabs := habs (f := fun s ↦ (ΦN s : ℝ)) (by linarith : 5 * r / 4 < 7 * r / 4)
    (by positivity) (by positivity) hbdd hstep
  rw [show 7 * r / 4 - 5 * r / 4 = r / 2 by ring] at hΦabs
  have hΦ54 : (ΦN (5 * r / 4) : ℝ) ≤ C_H * ((Mu : ℝ) + K) := by
    refine hΦabs.trans ?_
    simp only [C_H]
    have h1 : 0 ≤ C₃ * (A₀ * (r / 2) ^ (-(2 + (α : ℝ))) * K) := by positivity
    have h2 : 0 ≤ C₃ * (Cs * Mu) := by positivity
    nlinarith
  have h54_lt : 5 * r / 4 < 2 * r := by linarith
  have hM54 : ∀ y ∈ closedBall x₀ (5 * r / 4), ‖u y‖ ≤ Mu := fun y hy ↦ by
    rw [Real.norm_eq_abs]
    exact hMu y (closedBall_subset_ball h54_lt hy)
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- Hölder bound on `closedBall x₀ r ⊆ closedBall x₀ (5r/4)`.
    refine ((hΦhol (5 * r / 4) h54_lt).mono
      (closedBall_subset_closedBall (by linarith))).mono_const ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity)]
    exact hΦ54.trans (mul_le_mul_of_nonneg_right hCH_le (by positivity))
  · -- Gradient bound on `closedBall x₀ r` by local interpolation at scale `r / 8`.
    have hsub : closedBall x (r / 8) ⊆ closedBall x₀ (5 * r / 4) := fun w hw ↦ by
      rw [mem_closedBall] at hx hw ⊢
      linarith [dist_triangle w x x₀]
    have h1 := (hΦhol (5 * r / 4) h54_lt).norm_fderiv_le_of_contDiffOn isOpen_ball hu
      (closedBall_subset_ball h54_lt) hM54 (by linarith : 0 < r / 8) hsub
    have hMuK : (Mu : ℝ) ≤ (Mu : ℝ) + K := le_add_of_nonneg_right K.coe_nonneg
    calc ‖fderiv ℝ u x‖
        ≤ (Mu : ℝ) / (r / 8) + (ΦN (5 * r / 4) : ℝ) * (r / 8) ^ (1 + (α : ℝ)) := h1
      _ = 8 / r * (Mu : ℝ) + (ΦN (5 * r / 4) : ℝ) * (r / 8) ^ (1 + (α : ℝ)) := by ring
      _ ≤ 8 / r * ((Mu : ℝ) + K) +
            C_H * ((Mu : ℝ) + K) * (r / 8) ^ (1 + (α : ℝ)) := by gcongr
      _ = C₁ * ((Mu : ℝ) + K) := by simp only [C₁]; ring
      _ ≤ C * ((Mu : ℝ) + K) := mul_le_mul_of_nonneg_right hC1_le (by positivity)
  · -- Hessian bound on `closedBall x₀ r` by local interpolation at scale `r / 8`.
    have hsub : closedBall x (2 * (r / 8)) ⊆ closedBall x₀ (5 * r / 4) := fun w hw ↦ by
      rw [mem_closedBall] at hx hw ⊢
      linarith [dist_triangle w x x₀]
    have h2 := (hΦhol (5 * r / 4) h54_lt).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu
      (closedBall_subset_ball h54_lt) hM54 (by linarith : 0 < r / 8) hsub
    have hMuK : (Mu : ℝ) ≤ (Mu : ℝ) + K := le_add_of_nonneg_right K.coe_nonneg
    calc ‖iteratedFDeriv ℝ 2 u x‖
        ≤ 2 * (Mu : ℝ) / (r / 8) ^ 2 + 3 * (ΦN (5 * r / 4) : ℝ) * (r / 8) ^ (α : ℝ) := h2
      _ = 128 / r ^ 2 * (Mu : ℝ) + 3 * (ΦN (5 * r / 4) : ℝ) * (r / 8) ^ (α : ℝ) := by ring
      _ ≤ 128 / r ^ 2 * ((Mu : ℝ) + K) +
            3 * (C_H * ((Mu : ℝ) + K)) * (r / 8) ^ (α : ℝ) := by gcongr
      _ = C₂ * ((Mu : ℝ) + K) := by simp only [C₂]; ring
      _ ≤ C * ((Mu : ℝ) + K) := mul_le_mul_of_nonneg_right hC2_le (by positivity)

/-! ### Arzelà–Ascoli `C²` subsequential compactness on closed balls -/

/-- A uniformly bounded, uniformly `β`-Hölder (`β > 0`) sequence of continuous maps from a closed
ball in `E` into a proper normed space admits a uniformly convergent subsequence with continuous
limit. -/
private theorem exists_tendstoUniformlyOn_subseq_of_holderOnWith
    {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {x₀ : E} {r : ℝ} {β B : ℝ≥0} (hβ : 0 < β) {f : ℕ → E → F}
    (hcont : ∀ k, ContinuousOn (f k) (closedBall x₀ r))
    (hnorm : ∀ k, ∀ x ∈ closedBall x₀ r, ‖f k x‖ ≤ B)
    (hhol : ∀ k, HolderOnWith B β (f k) (closedBall x₀ r)) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ContinuousOn g (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop (closedBall x₀ r) := by
  classical
  let K : Set E := closedBall x₀ r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ r)
  let V (k : ℕ) : BoundedContinuousFunction K F := BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ f k x, (hcont k).comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  have hEqui : Equicontinuous ((↑) : range V → K → F) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (B : ℝ) * t ^ (β : ℝ))
    · have hc : Continuous (fun t : ℝ ↦ (B : ℝ) * t ^ (β : ℝ)) :=
        continuous_const.mul (Real.continuous_rpow_const β.coe_nonneg)
      simpa only [Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne', mul_zero] using hc.tendsto 0
    · intro x y q
      rcases q with ⟨_, k, rfl⟩
      exact (hhol k).dist_le x.property y.property
  have hCompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : F) B) (isCompact_closedBall _ _) (range V)
    (fun q x hq ↦ by
      rcases hq with ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hnorm k x x.property)) hEqui
  obtain ⟨q, -, φ, hφ, hVlim⟩ := hCompact.tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  have hUnif : TendstoUniformly (fun k ↦ (V (φ k) : K → F)) q atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hVlim
  let g (x : E) : F := if hx : x ∈ K then q ⟨x, hx⟩ else 0
  have hg : ∀ x (hx : x ∈ K), g x = q ⟨x, hx⟩ := fun x hx ↦ by
    dsimp only [g]
    rw [dite_eq_left hx]
  have hUnifOn : TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    convert hUnif using 1
    · funext k x
      rfl
    · funext x
      exact hg x x.property
  have hg_cont : ContinuousOn g K :=
    hUnifOn.continuousOn (Eventually.of_forall fun k ↦ hcont (φ k)).frequently
  exact ⟨φ, g, hφ, hg_cont, hUnifOn⟩

/-- **Arzelà–Ascoli `C²` subsequential compactness on closed balls.** If a sequence of `C²`
functions on `ball x₀ (2r)` satisfies uniform `C^{2,α}` bounds on `closedBall x₀ r` (`α > 0`),
then a subsequence converges uniformly together with its first and second Fréchet derivatives on
`closedBall x₀ r` to a function `v` that is continuous on `closedBall x₀ r` and `C²` on
`ball x₀ r`, with the limits of the derivatives agreeing with `fderiv ℝ v` and
`fderiv ℝ (fderiv ℝ v)` on `ball x₀ r`. -/
theorem exists_c2_subseq_of_uniform_c2alpha_ball
    {α : ℝ≥0} (hα : 0 < α) {x₀ : E} {r : ℝ} (hr : 0 < r) {u : ℕ → E → ℝ} {M : ℝ≥0}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) (ball x₀ (2 * r)))
    (h0 : ∀ k, ∀ x ∈ closedBall x₀ r, |u k x| ≤ M)
    (h1 : ∀ k, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (u k) x‖ ≤ M)
    (h2 : ∀ k, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ M)
    (hhol : ∀ k, HolderOnWith M α (iteratedFDeriv ℝ 2 (u k)) (closedBall x₀ r)) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ) (v₁ : E → E →L[ℝ] ℝ) (v₂ : E → E →L[ℝ] E →L[ℝ] ℝ),
      StrictMono φ ∧
      ContinuousOn v (closedBall x₀ r) ∧
      ContDiffOn ℝ 2 v (ball x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) v₁ atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) v₂ atTop (closedBall x₀ r) ∧
      ∀ x ∈ ball x₀ r, fderiv ℝ v x = v₁ x ∧ fderiv ℝ (fderiv ℝ v) x = v₂ x := by
  have hKsub : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hBsub : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  -- Uniform continuity and Hölder/Lipschitz bounds for `u`, `Du`, and `D²u` on `closedBall x₀ r`.
  have hu_cont : ∀ k, ContinuousOn (u k) (closedBall x₀ r) := fun k ↦
    (hu k).continuousOn.mono hKsub
  have hu_hol : ∀ k, HolderOnWith M 1 (u k) (closedBall x₀ r) := fun k ↦
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hu k).differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hKsub hz)))
        (fun z hz ↦ h1 k z hz) hy hx
  have hu1_cont : ∀ k, ContinuousOn (fderiv ℝ (u k)) (closedBall x₀ r) := fun k ↦
    ((hu k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.mono hKsub
  have hu1_hol : ∀ k, HolderOnWith M 1 (fderiv ℝ (u k)) (closedBall x₀ r) := fun k ↦
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (((hu k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
          (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hKsub hz)))
        (fun z hz ↦ by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact h2 k z hz) hy hx
  have hu2_hol : ∀ k, HolderOnWith M α (fderiv ℝ (fderiv ℝ (u k))) (closedBall x₀ r) := fun k ↦
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (u k)).2 (hhol k)
  have hu2_cont : ∀ k, ContinuousOn (fderiv ℝ (fderiv ℝ (u k))) (closedBall x₀ r) := fun k ↦
    (hu2_hol k).continuousOn hα
  have hu2_norm : ∀ k, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M := fun k x hx ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h2 k x hx
  -- Extract three nested subsequences converging uniformly on `closedBall x₀ r`.
  obtain ⟨φ₀, v, hφ₀, hv_cont, hv_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_holderOnWith (F := ℝ) (β := 1) (B := M) one_pos
      hu_cont (fun k x hx ↦ by simpa only [Real.norm_eq_abs] using h0 k x hx) hu_hol
  obtain ⟨φ₁, v₁, hφ₁, -, hv₁_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_holderOnWith (F := E →L[ℝ] ℝ) (β := 1) (B := M) one_pos
      (fun k ↦ hu1_cont (φ₀ k)) (fun k ↦ h1 (φ₀ k)) (fun k ↦ hu1_hol (φ₀ k))
  obtain ⟨φ₂, v₂, hφ₂, hv₂_cont, hv₂_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_holderOnWith (F := E →L[ℝ] E →L[ℝ] ℝ) (β := α) (B := M) hα
      (fun k ↦ hu2_cont (φ₀ (φ₁ k))) (fun k ↦ hu2_norm (φ₀ (φ₁ k))) (fun k ↦ hu2_hol (φ₀ (φ₁ k)))
  set φ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp hφ₂)
  have hU0 : TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall x₀ r) :=
    fun U hU ↦ (hφ₁.comp hφ₂).tendsto_atTop.eventually (hv_unif U hU)
  have hU1 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) v₁ atTop (closedBall x₀ r) :=
    fun U hU ↦ hφ₂.tendsto_atTop.eventually (hv₁_unif U hU)
  have hU2 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) v₂ atTop
      (closedBall x₀ r) := hv₂_unif
  -- Identify the first and second Fréchet derivatives of `v` on `ball x₀ r`.
  have hDv : ∀ x ∈ ball x₀ r, HasFDerivAt v (v₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hU1.mono ball_subset_closedBall)
      (fun k y hy ↦ (((hu (φ k)).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hBsub hy))).hasFDerivAt)
      (fun y hy ↦ hU0.tendsto_at (ball_subset_closedBall hy)) hx
  have hfderiv_v : ∀ x ∈ ball x₀ r, fderiv ℝ v x = v₁ x := fun x hx ↦ (hDv x hx).fderiv
  have hDv₁ : ∀ x ∈ ball x₀ r, HasFDerivAt v₁ (v₂ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hU2.mono ball_subset_closedBall)
      (fun k y hy ↦ ((((hu (φ k)).fderiv_of_isOpen isOpen_ball (m := 1)
        (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hBsub hy))).hasFDerivAt)
      (fun y hy ↦ hU1.tendsto_at (ball_subset_closedBall hy)) hx
  have hD2v : ∀ x ∈ ball x₀ r, HasFDerivAt (fderiv ℝ v) (v₂ x) x := fun x hx ↦
    (hDv₁ x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hfderiv_v)
  have hfderiv2_v : ∀ x ∈ ball x₀ r, fderiv ℝ (fderiv ℝ v) x = v₂ x :=
    fun x hx ↦ (hD2v x hx).fderiv
  -- Deduce `ContDiffOn ℝ 2 v (ball x₀ r)` from continuity of `v₂`.
  have hv_c2 : ContDiffOn ℝ 2 v (ball x₀ r) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hDv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hD2v x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hv₂_cont.mono ball_subset_closedBall).congr hfderiv2_v
  exact ⟨φ, v, v₁, v₂, hφ, hv_cont, hv_c2, hU0, hU1, hU2,
    fun x hx ↦ ⟨hfderiv_v x hx, hfderiv2_v x hx⟩⟩

end TauCeti.PDE
