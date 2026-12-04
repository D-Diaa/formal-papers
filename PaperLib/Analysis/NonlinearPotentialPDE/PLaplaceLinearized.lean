/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linearized Metric `p`-Laplace Operator, Ellipticity, and Hölder Bounds

On regions where `∇v` stays uniformly bounded away from `0`, the nonlinear metric `p`-Laplace
flux `ξ ↦ ρ • metricPLaplaceVec p G ξ` is smooth with uniformly elliptic symmetric derivative
`metricPLaplaceDeriv p G ξ`. We establish its Fréchet and metric directional derivatives, FTC
secant monotonicity and Lipschitz bounds, quantitative Lipschitz/Hölder continuity, and the
uniform ellipticity of the attached coefficient matrix `metricPLaplaceMatrix`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### 1. Pointwise Linearization, Ellipticity, and FTC Secant Bounds -/

section LinearizedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of `ξ ↦ metricPLaplaceVec p T ξ` at `ξ` as a continuous linear operator. -/
def metricPLaplaceDeriv (p : ℝ) (T : E →L[ℝ] E) (ξ : E) : E →L[ℝ] E :=
  ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • T +
    ((p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T ξ)).smulRight (T ξ)

theorem metricPLaplaceDeriv_apply (p : ℝ) (T : E →L[ℝ] E) (ξ η : E) :
    metricPLaplaceDeriv p T ξ η =
      ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • T η +
        ((p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, η⟫_ℝ) • T ξ := by
  simp [metricPLaplaceDeriv, ContinuousLinearMap.smulRight_apply, mul_smul]

/-- Directional derivative of `T ↦ metricPLaplaceVec p T ξ` in direction `S`. -/
def metricPLaplaceMetricDeriv (p : ℝ) (T S : E →L[ℝ] E) (ξ : E) : E :=
  ((p - 2) / 2 * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪S ξ, ξ⟫_ℝ) • T ξ +
    ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • S ξ

theorem metricPLaplaceMetricDeriv_def (p : ℝ) (T S : E →L[ℝ] E) (ξ : E) :
    metricPLaplaceMetricDeriv p T S ξ =
      ((p - 2) / 2 * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪S ξ, ξ⟫_ℝ) • T ξ +
        ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • S ξ := by
  rfl

/-- Cauchy–Schwarz for a symmetric positive-semidefinite operator. -/
theorem sq_inner_le_mul_of_isSymmetric {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ) (ξ η : E) :
    ⟪T ξ, η⟫_ℝ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ * ⟪T η, η⟫_ℝ := by
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * ⟪T ξ, ξ⟫_ℝ + 2 * t * ⟪T ξ, η⟫_ℝ + ⟪T η, η⟫_ℝ := fun t ↦ by
    have h0 := hpos (t • ξ + η)
    have hsym : ⟪T η, ξ⟫_ℝ = ⟪T ξ, η⟫_ℝ := (real_inner_comm _ _).trans (hSym ξ η).symm
    have hexp : ⟪T (t • ξ + η), t • ξ + η⟫_ℝ =
        t ^ 2 * ⟪T ξ, ξ⟫_ℝ + 2 * t * ⟪T ξ, η⟫_ℝ + ⟪T η, η⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial, hsym]
      ring
    linarith
  rcases (hpos ξ).eq_or_lt with h0 | ha
  · have hb : ⟪T ξ, η⟫_ℝ = 0 := by
      by_contra hne
      have hneg := hquad (-(⟪T η, η⟫_ℝ + 1) / (2 * ⟪T ξ, η⟫_ℝ))
      rw [← h0] at hneg
      have h2 : 2 * (-(⟪T η, η⟫_ℝ + 1) / (2 * ⟪T ξ, η⟫_ℝ)) * ⟪T ξ, η⟫_ℝ =
          -(⟪T η, η⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    rw [hb, ← h0]
    simp
  · have hmin := hquad (-⟪T ξ, η⟫_ℝ / ⟪T ξ, ξ⟫_ℝ)
    have hmul : 0 ≤ ⟪T ξ, ξ⟫_ℝ *
        ((-⟪T ξ, η⟫_ℝ / ⟪T ξ, ξ⟫_ℝ) ^ 2 * ⟪T ξ, ξ⟫_ℝ +
          2 * (-⟪T ξ, η⟫_ℝ / ⟪T ξ, ξ⟫_ℝ) * ⟪T ξ, η⟫_ℝ + ⟪T η, η⟫_ℝ) :=
      mul_nonneg ha.le hmin
    have hsimp : ⟪T ξ, ξ⟫_ℝ *
        ((-⟪T ξ, η⟫_ℝ / ⟪T ξ, ξ⟫_ℝ) ^ 2 * ⟪T ξ, ξ⟫_ℝ +
          2 * (-⟪T ξ, η⟫_ℝ / ⟪T ξ, ξ⟫_ℝ) * ⟪T ξ, η⟫_ℝ + ⟪T η, η⟫_ℝ) =
        ⟪T ξ, ξ⟫_ℝ * ⟪T η, η⟫_ℝ - ⟪T ξ, η⟫_ℝ ^ 2 := by
      field_simp [ha.ne']
      ring
    linarith

/-- Symmetry of `metricPLaplaceDeriv p T ξ` when `T` is symmetric. -/
theorem metricPLaplaceDeriv_isSymmetric {p : ℝ} {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (ξ : E) : (metricPLaplaceDeriv p T ξ).toLinearMap.IsSymmetric := by
  intro η ζ
  change ⟪metricPLaplaceDeriv p T ξ η, ζ⟫_ℝ = ⟪η, metricPLaplaceDeriv p T ξ ζ⟫_ℝ
  simp only [metricPLaplaceDeriv_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  have h1 : ⟪T η, ζ⟫_ℝ = ⟪η, T ζ⟫_ℝ := hSym η ζ
  have h3 : ⟪η, T ξ⟫_ℝ = ⟪T ξ, η⟫_ℝ := real_inner_comm _ _
  rw [h1, h3]
  ring

/-- Pointwise quadratic lower bound for `metricPLaplaceDeriv p T ξ`. -/
theorem inner_metricPLaplaceDeriv_self_ge {p m_G : ℝ} (hp : 1 < p) (hm : 0 < m_G)
    {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) {ξ : E} (hξ : ξ ≠ 0) (η : E) :
    min 1 (p - 1) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * (m_G * ‖η‖ ^ 2) ≤
      ⟪metricPLaplaceDeriv p T ξ η, η⟫_ℝ := by
  have hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ := fun v ↦ (mul_nonneg hm.le (sq_nonneg _)).trans (hlo v)
  have hq : 0 < ⟪T ξ, ξ⟫_ℝ :=
    lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hξ))) (hlo ξ)
  have hqp : 0 < ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) := Real.rpow_pos_of_pos hq _
  have hqp4 : 0 < ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) := Real.rpow_pos_of_pos hq _
  have hrpow : ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) := by
    calc ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ
        = ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2 + 1) := (Real.rpow_add hq _ _).symm
      _ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) := by congr 1; ring
  have hexp : ⟪metricPLaplaceDeriv p T ξ η, η⟫_ℝ =
      ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T η, η⟫_ℝ +
        (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, η⟫_ℝ ^ 2 := by
    simp only [metricPLaplaceDeriv_apply, inner_add_left, inner_smul_left, conj_trivial]
    ring
  rw [hexp]
  have hcs := sq_inner_le_mul_of_isSymmetric hSym hpos ξ η
  have hmid : min 1 (p - 1) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T η, η⟫_ℝ ≤
      ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T η, η⟫_ℝ +
        (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, η⟫_ℝ ^ 2 := by
    by_cases hp2 : 2 ≤ p
    · have hnonneg : 0 ≤ (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, η⟫_ℝ ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hp2) hqp4.le) (sq_nonneg _)
      have hmin : min 1 (p - 1) ≤ 1 := min_le_left _ _
      nlinarith [mul_nonneg hqp.le (hpos η)]
    · push Not at hp2
      have hneg : p - 2 ≤ 0 := by linarith
      have h1 : (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * (⟪T ξ, ξ⟫_ℝ * ⟪T η, η⟫_ℝ) ≤
          (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, η⟫_ℝ ^ 2 := by
        have hfac : (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hqp4.le
        exact mul_le_mul_of_nonpos_left hcs hfac
      have h2 : (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * (⟪T ξ, ξ⟫_ℝ * ⟪T η, η⟫_ℝ) =
          (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T η, η⟫_ℝ := by
        calc (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * (⟪T ξ, ξ⟫_ℝ * ⟪T η, η⟫_ℝ)
            = (p - 2) * (⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ) * ⟪T η, η⟫_ℝ := by ring
          _ = (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T η, η⟫_ℝ := by rw [hrpow]
      have hmin : min 1 (p - 1) ≤ p - 1 := min_le_right _ _
      nlinarith [mul_nonneg hqp.le (hpos η)]
  have hmin_pos : 0 < min 1 (p - 1) := lt_min zero_lt_one (sub_pos.mpr hp)
  exact (mul_le_mul_of_nonneg_left (hlo η) (mul_pos hmin_pos hqp).le).trans hmid

/-- Pointwise bilinear upper bound for `metricPLaplaceDeriv p T ξ`. -/
theorem abs_inner_metricPLaplaceDeriv_le {p m_G M_G : ℝ} (hm : 0 < m_G)
    {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (hhi : ∀ v, ⟪T v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    {ξ : E} (hξ : ξ ≠ 0) (ζ η : E) :
    |⟪metricPLaplaceDeriv p T ξ ζ, η⟫_ℝ| ≤
      (1 + |p - 2|) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * M_G * ‖ζ‖ * ‖η‖ := by
  have hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ := fun v ↦ (mul_nonneg hm.le (sq_nonneg _)).trans (hlo v)
  have hq : 0 < ⟪T ξ, ξ⟫_ℝ :=
    lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hξ))) (hlo ξ)
  have hMG0 : 0 ≤ M_G := by
    have h1 := (hlo ξ).trans (hhi ξ)
    have h2 : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    nlinarith
  have hqp : 0 < ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) := Real.rpow_pos_of_pos hq _
  have hqp4 : 0 < ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) := Real.rpow_pos_of_pos hq _
  have hrpow : ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) := by
    calc ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ
        = ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2 + 1) := (Real.rpow_add hq _ _).symm
      _ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) := by congr 1; ring
  have hbil : ∀ u v, |⟪T u, v⟫_ℝ| ≤ M_G * ‖u‖ * ‖v‖ := fun u v ↦ by
    have hsq : |⟪T u, v⟫_ℝ| ^ 2 ≤ (M_G * ‖u‖ * ‖v‖) ^ 2 := by
      rw [sq_abs]
      calc ⟪T u, v⟫_ℝ ^ 2 ≤ ⟪T u, u⟫_ℝ * ⟪T v, v⟫_ℝ :=
            sq_inner_le_mul_of_isSymmetric hSym hpos u v
        _ ≤ (M_G * ‖u‖ ^ 2) * (M_G * ‖v‖ ^ 2) :=
            mul_le_mul (hhi u) (hhi v) (hpos v) (mul_nonneg hMG0 (sq_nonneg _))
        _ = (M_G * ‖u‖ * ‖v‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hcross : |⟪T ξ, ζ⟫_ℝ * ⟪T ξ, η⟫_ℝ| ≤ ⟪T ξ, ξ⟫_ℝ * (M_G * ‖ζ‖ * ‖η‖) := by
    have hsq : |⟪T ξ, ζ⟫_ℝ * ⟪T ξ, η⟫_ℝ| ^ 2 ≤ (⟪T ξ, ξ⟫_ℝ * (M_G * ‖ζ‖ * ‖η‖)) ^ 2 := by
      rw [sq_abs, mul_pow]
      calc ⟪T ξ, ζ⟫_ℝ ^ 2 * ⟪T ξ, η⟫_ℝ ^ 2
          ≤ (⟪T ξ, ξ⟫_ℝ * ⟪T ζ, ζ⟫_ℝ) * (⟪T ξ, ξ⟫_ℝ * ⟪T η, η⟫_ℝ) :=
            mul_le_mul (sq_inner_le_mul_of_isSymmetric hSym hpos ξ ζ)
              (sq_inner_le_mul_of_isSymmetric hSym hpos ξ η) (sq_nonneg _)
              (mul_nonneg hq.le (hpos ζ))
        _ ≤ (⟪T ξ, ξ⟫_ℝ * (M_G * ‖ζ‖ ^ 2)) * (⟪T ξ, ξ⟫_ℝ * (M_G * ‖η‖ ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hhi ζ) hq.le)
              (mul_le_mul_of_nonneg_left (hhi η) hq.le)
              (mul_nonneg hq.le (hpos η))
              (mul_nonneg hq.le (mul_nonneg hMG0 (sq_nonneg _)))
        _ = (⟪T ξ, ξ⟫_ℝ * (M_G * ‖ζ‖ * ‖η‖)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hexp : ⟪metricPLaplaceDeriv p T ξ ζ, η⟫_ℝ =
      ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T ζ, η⟫_ℝ +
        ((p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2)) * (⟪T ξ, ζ⟫_ℝ * ⟪T ξ, η⟫_ℝ) := by
    simp only [metricPLaplaceDeriv_apply, inner_add_left, inner_smul_left, conj_trivial]
    ring
  rw [hexp]
  calc |⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T ζ, η⟫_ℝ +
          (p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * (⟪T ξ, ζ⟫_ℝ * ⟪T ξ, η⟫_ℝ)|
      ≤ |⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ⟪T ζ, η⟫_ℝ| +
          |(p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * (⟪T ξ, ζ⟫_ℝ * ⟪T ξ, η⟫_ℝ)| :=
        abs_add_le _ _
    _ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * |⟪T ζ, η⟫_ℝ| +
          |p - 2| * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * |⟪T ξ, ζ⟫_ℝ * ⟪T ξ, η⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hqp, abs_of_pos hqp4]
    _ ≤ ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * (M_G * ‖ζ‖ * ‖η‖) +
          |p - 2| * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * (⟪T ξ, ξ⟫_ℝ * (M_G * ‖ζ‖ * ‖η‖)) := by
        gcongr
        exact hbil ζ η
    _ = (1 + |p - 2|) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * M_G * ‖ζ‖ * ‖η‖ := by
        have hrew : |p - 2| * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) *
              (⟪T ξ, ξ⟫_ℝ * (M_G * ‖ζ‖ * ‖η‖)) =
            |p - 2| * (⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪T ξ, ξ⟫_ℝ) * M_G * ‖ζ‖ * ‖η‖ := by ring
        rw [hrew, hrpow]
        ring

/-- Operator norm bound for a symmetric operator from its quadratic upper bound. -/
theorem opNorm_le_of_isSymmetric_quadratic_le {T : E →L[ℝ] E} {m_G M_G : ℝ}
    (hm : 0 < m_G) (hmM : m_G ≤ M_G) (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (hhi : ∀ v, ⟪T v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2) :
    ‖T‖ ≤ M_G := by
  have hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ := fun v ↦ (mul_nonneg hm.le (sq_nonneg _)).trans (hlo v)
  have hMG0 : 0 ≤ M_G := hm.le.trans hmM
  refine ContinuousLinearMap.opNorm_le_bound T hMG0 fun v ↦ ?_
  rcases eq_or_ne (T v) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · have hsq : ‖T v‖ ^ 2 ≤ M_G * ‖v‖ * ‖T v‖ := by
      have h1 : (‖T v‖ ^ 2) ^ 2 ≤ (M_G * ‖v‖ * ‖T v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (T v)]
        calc ⟪T v, T v⟫_ℝ ^ 2 ≤ ⟪T v, v⟫_ℝ * ⟪T (T v), T v⟫_ℝ :=
              sq_inner_le_mul_of_isSymmetric hSym hpos v (T v)
          _ ≤ (M_G * ‖v‖ ^ 2) * (M_G * ‖T v‖ ^ 2) :=
              mul_le_mul (hhi v) (hhi (T v)) (hpos (T v)) (mul_nonneg hMG0 (sq_nonneg _))
          _ = (M_G * ‖v‖ * ‖T v‖) ^ 2 := by ring
      exact le_of_sq_le_sq h1 (by positivity)
    have hpos_Tv : 0 < ‖T v‖ := norm_pos_iff.mpr hne
    nlinarith

/-- Fréchet derivative of `ξ ↦ metricPLaplaceVec p T ξ` at a nondegenerate vector `ξ`. -/
theorem hasFDerivAt_metricPLaplaceVec {p : ℝ} {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    {ξ : E} (hq : 0 < ⟪T ξ, ξ⟫_ℝ) :
    HasFDerivAt (metricPLaplaceVec p T) (metricPLaplaceDeriv p T ξ) ξ := by
  have hquad : HasFDerivAt (fun y : E ↦ ⟪T y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ (T ξ)) ξ := by
    have h1 := T.hasFDerivAt.inner ℝ (hasFDerivAt_id ξ)
    refine h1.congr_fderiv ?_
    ext h
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, id_eq]
    have hs : ⟪T h, ξ⟫_ℝ = ⟪T ξ, h⟫_ℝ := (real_inner_comm _ _).trans (hSym ξ h).symm
    rw [hs]; ring
  have hrpow : HasFDerivAt (fun y : E ↦ ⟪T y, y⟫_ℝ ^ ((p - 2) / 2))
      (((p - 2) * ⟪T ξ, ξ⟫_ℝ ^ ((p - 4) / 2)) • innerSL ℝ (T ξ)) ξ := by
    have hd := HasDerivAt.comp_hasFDerivAt (f := fun y : E ↦ ⟪T y, y⟫_ℝ) ξ
      (Real.hasDerivAt_rpow_const (x := ⟪T ξ, ξ⟫_ℝ) (p := (p - 2) / 2) (Or.inl hq.ne')) hquad
    refine hd.congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
    rw [hexp]; ring
  have hsmul := hrpow.smul (T.hasFDerivAt (x := ξ))
  refine (hsmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    metricPLaplaceVec_def p T y)).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    metricPLaplaceDeriv_apply, innerSL_apply_apply, smul_eq_mul, mul_smul]

/-- Directional derivative of `t ↦ ρ_t t • metricPLaplaceVec p (G_t t) ξ` at `t = 0`. -/
theorem hasDerivAt_metricPLaplaceVec_metric {p : ℝ} {ρ_t : ℝ → ℝ} {dρ : ℝ}
    {G_t : ℝ → (E →L[ℝ] E)} {dG : E →L[ℝ] E} {ξ : E}
    (hρ : HasDerivAt ρ_t dρ 0) (hG : HasDerivAt G_t dG 0) (hq : 0 < ⟪G_t 0 ξ, ξ⟫_ℝ) :
    HasDerivAt (fun t ↦ ρ_t t • metricPLaplaceVec p (G_t t) ξ)
      (dρ • metricPLaplaceVec p (G_t 0) ξ +
        ρ_t 0 • metricPLaplaceMetricDeriv p (G_t 0) dG ξ) 0 := by
  have hGξ : HasDerivAt (fun t ↦ G_t t ξ) (dG ξ) 0 :=
    (ContinuousLinearMap.apply ℝ E ξ).hasFDerivAt.comp_hasDerivAt 0 hG
  have hq_d : HasDerivAt (fun t ↦ ⟪G_t t ξ, ξ⟫_ℝ) ⟪dG ξ, ξ⟫_ℝ 0 := by
    have h := hGξ.inner ℝ (hasDerivAt_const 0 ξ)
    simpa only [inner_zero_right, zero_add] using h
  have hrpow : HasDerivAt (fun t ↦ ⟪G_t t ξ, ξ⟫_ℝ ^ ((p - 2) / 2))
      ((p - 2) / 2 * ⟪G_t 0 ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪dG ξ, ξ⟫_ℝ) 0 := by
    have h := (Real.hasDerivAt_rpow_const (x := ⟪G_t 0 ξ, ξ⟫_ℝ) (p := (p - 2) / 2)
      (Or.inl hq.ne')).comp 0 hq_d
    have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
    rwa [hexp] at h
  have hvec : HasDerivAt (fun t ↦ metricPLaplaceVec p (G_t t) ξ)
      (metricPLaplaceMetricDeriv p (G_t 0) dG ξ) 0 := by
    have h := hrpow.smul hGξ
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      metricPLaplaceVec_def p (G_t t) ξ)).congr_deriv ?_
    rw [metricPLaplaceMetricDeriv_def, add_comm]
  refine ((hρ.smul hvec).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [add_comm]

/-- FTC secant representation for `metricPLaplaceVec p T ξ₂ - metricPLaplaceVec p T ξ₁`. -/
theorem metricPLaplaceVec_sub_eq_integral [CompleteSpace E] {p m_G : ℝ} (hm : 0 < m_G)
    {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) {ξ₁ ξ₂ : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ξ₁ + t • ξ₂ ≠ 0) :
    metricPLaplaceVec p T ξ₂ - metricPLaplaceVec p T ξ₁ =
      ∫ t in (0 : ℝ)..1,
        metricPLaplaceDeriv p T ((1 - t) • ξ₁ + t • ξ₂) (ξ₂ - ξ₁) := by
  let γ : ℝ → E := fun t ↦ (1 - t) • ξ₁ + t • ξ₂
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (ξ₂ - ξ₁) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • ξ₁) ((-1 : ℝ) • ξ₁) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const ξ₁
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ξ₂) ((1 : ℝ) • ξ₂) t :=
      (hasDerivAt_id t).smul_const ξ₂
    convert h1.add h2 using 1
    simp [sub_eq_add_neg, add_comm]
  have hq_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ⟪T (γ t), γ t⟫_ℝ := fun t ht ↦
    lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr (hseg t ht)))) (hlo (γ t))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ metricPLaplaceVec p T (γ s))
        (metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (hasFDerivAt_metricPLaplaceVec hSym (hq_pos t ht)).comp_hasDerivAt t (hγ_d t)
  have hcont_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont_q : Continuous (fun t ↦ ⟪T (γ t), γ t⟫_ℝ) :=
    (T.continuous.comp hcont_γ).inner hcont_γ
  have hcont_deriv : ContinuousOn
      (fun t ↦ metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t ↦ ⟪T (γ t), γ t⟫_ℝ ^ ((p - 2) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (hq_pos t ht).ne')).continuousWithinAt
    have h2 : ContinuousOn (fun t ↦ ⟪T (γ t), γ t⟫_ℝ ^ ((p - 4) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (hq_pos t ht).ne')).continuousWithinAt
    have h3 : ContinuousOn (fun t ↦ ⟪T (γ t), ξ₂ - ξ₁⟫_ℝ) (Icc 0 1) :=
      ((T.continuous.comp hcont_γ).inner continuous_const).continuousOn
    have h4 : ContinuousOn (fun t ↦ T (γ t)) (Icc 0 1) := (T.continuous.comp hcont_γ).continuousOn
    have hsum : ContinuousOn
        (fun t ↦ ⟪T (γ t), γ t⟫_ℝ ^ ((p - 2) / 2) • T (ξ₂ - ξ₁) +
          ((p - 2) * ⟪T (γ t), γ t⟫_ℝ ^ ((p - 4) / 2) * ⟪T (γ t), ξ₂ - ξ₁⟫_ℝ) • T (γ t))
        (Icc 0 1) :=
      (h1.smul continuousOn_const).add (((continuousOn_const.mul h2).mul h3).smul h4)
    exact hsum.congr fun t _ ↦ metricPLaplaceDeriv_apply p T (γ t) (ξ₂ - ξ₁)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_deriv.intervalIntegrable
  simpa [γ] using hftc.symm

/-- Elementary `rpow` lower and upper bounds on `[a, b]` with `0 < a ≤ b`. -/
theorem rpow_bounds_on_Icc {a b q : ℝ} (ha : 0 < a) (_hab : a ≤ b) (s : ℝ)
    (hlo : a ≤ q) (hhi : q ≤ b) :
    min (a ^ s) (b ^ s) ≤ q ^ s ∧ q ^ s ≤ max (a ^ s) (b ^ s) := by
  by_cases hs : 0 ≤ s
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hlo hs),
      (Real.rpow_le_rpow (ha.le.trans hlo) hhi hs).trans (le_max_right _ _)⟩
  · push Not at hs
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hlo) hhi hs.le),
      (Real.rpow_le_rpow_of_nonpos ha hlo hs.le).trans (le_max_left _ _)⟩

/-- Mean-value Lipschitz bound for `x ↦ x ^ s` on `[a, b]` with `0 < a ≤ b`. -/
theorem abs_rpow_sub_rpow_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x ^ s - y ^ s| ≤ |s| * max (a ^ (s - 1)) (b ^ (s - 1)) * |x - y| := by
  have hM : 0 ≤ |s| * max (a ^ (s - 1)) (b ^ (s - 1)) :=
    mul_nonneg (abs_nonneg _) (le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _))
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have haux : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v →
        |v ^ s - u ^ s| ≤ |s| * max (a ^ (s - 1)) (b ^ (s - 1)) * |v - u| := by
      intro u v hu hv huv
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ s) (Icc u v) := fun t ht ↦
        (ContinuousAt.rpow_const continuousAt_id
          (Or.inl (lt_of_lt_of_le ha (hu.1.trans ht.1)).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo u v, HasDerivAt (fun t : ℝ ↦ t ^ s) (s * t ^ (s - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha (hu.1.trans ht.1.le)).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s)
        (fun t ↦ s * t ^ (s - 1)) huv hcont hderiv
      have hvu : 0 < v - u := sub_pos.mpr huv
      have hdiff : v ^ s - u ^ s = s * c ^ (s - 1) * (v - u) := by
        rw [hslope, div_mul_cancel₀ _ hvu.ne']
      rw [hdiff, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos
        (lt_of_lt_of_le ha (hu.1.trans hc.1.le)) _)]
      have hcb := (rpow_bounds_on_Icc ha hab (s - 1) (hu.1.trans hc.1.le)
        (hc.2.le.trans hv.2)).2
      gcongr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm (x ^ s), abs_sub_comm x]
      exact haux hx hy hlt
    · exact haux hy hx hgt

/-- Secant monotonicity and Lipschitz bounds for `metricPLaplaceVec p T` along segments in
`{c₀ ≤ ‖·‖ ≤ M_v}` with `0 < c₀`. -/
theorem metricPLaplaceVec_secant_bounds [CompleteSpace E] {p m_G M_G c₀ M_v : ℝ}
    (hp : 1 < p) (hm : 0 < m_G) (hmM : m_G ≤ M_G) (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (hhi : ∀ v, ⟪T v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    {ξ₁ ξ₂ : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      c₀ ≤ ‖(1 - t) • ξ₁ + t • ξ₂‖ ∧ ‖(1 - t) • ξ₁ + t • ξ₂‖ ≤ M_v) :
    let a := m_G * c₀ ^ 2
    let b := M_G * M_v ^ 2
    (min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * m_G) * ‖ξ₂ - ξ₁‖ ^ 2 ≤
      ⟪metricPLaplaceVec p T ξ₂ - metricPLaplaceVec p T ξ₁, ξ₂ - ξ₁⟫_ℝ ∧
    ‖metricPLaplaceVec p T ξ₂ - metricPLaplaceVec p T ξ₁‖ ≤
      ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) * ‖ξ₂ - ξ₁‖ := by
  intro a b
  have ha : 0 < a := mul_pos hm (sq_pos_of_pos hc₀)
  have hab : a ≤ b := mul_le_mul hmM (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) (hm.le.trans hmM)
  have hseg_ne : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ξ₁ + t • ξ₂ ≠ 0 := fun t ht h0 ↦ by
    have := (hseg t ht).1; rw [h0, norm_zero] at this; linarith
  have hftc := metricPLaplaceVec_sub_eq_integral (p := p) hm hSym hlo hseg_ne
  let γ : ℝ → E := fun t ↦ (1 - t) • ξ₁ + t • ξ₂
  have hq_bounds : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ ⟪T (γ t), γ t⟫_ℝ ∧ ⟪T (γ t), γ t⟫_ℝ ≤ b :=
    fun t ht ↦ ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hseg t ht).1 2) hm.le).trans
      (hlo (γ t)), (hhi (γ t)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hseg t ht).2 2) (hm.le.trans hmM))⟩
  have hcont_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont_q : Continuous (fun t ↦ ⟪T (γ t), γ t⟫_ℝ) :=
    (T.continuous.comp hcont_γ).inner hcont_γ
  have hcont_d : ContinuousOn (fun t ↦ metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ ⟪T (γ t), γ t⟫_ℝ ^ ((p - 2) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (ha.trans_le (hq_bounds t ht).1).ne')).continuousWithinAt
    have h2 : ContinuousOn (fun t ↦ ⟪T (γ t), γ t⟫_ℝ ^ ((p - 4) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (ha.trans_le (hq_bounds t ht).1).ne')).continuousWithinAt
    have hsum : ContinuousOn
        (fun t ↦ ⟪T (γ t), γ t⟫_ℝ ^ ((p - 2) / 2) • T (ξ₂ - ξ₁) +
          ((p - 2) * ⟪T (γ t), γ t⟫_ℝ ^ ((p - 4) / 2) * ⟪T (γ t), ξ₂ - ξ₁⟫_ℝ) • T (γ t))
        (Icc 0 1) :=
      (h1.smul continuousOn_const).add (((continuousOn_const.mul h2).mul
        ((T.continuous.comp hcont_γ).inner continuous_const).continuousOn).smul
          (T.continuous.comp hcont_γ).continuousOn)
    exact hsum.congr fun t _ ↦ metricPLaplaceDeriv_apply p T (γ t) (ξ₂ - ξ₁)
  have hint_d : IntervalIntegrable
      (fun t ↦ metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)) volume 0 1 := by
    rw [← uIcc_of_le zero_le_one] at hcont_d
    exact hcont_d.intervalIntegrable
  constructor
  · rw [hftc, real_inner_comm]
    change _ ≤ innerSL ℝ (ξ₂ - ξ₁) (∫ t in (0 : ℝ)..1, metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁))
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (ξ₂ - ξ₁)) hint_d]
    have hmin_pos : 0 < min 1 (p - 1) := lt_min zero_lt_one (sub_pos.mpr hp)
    calc (min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * m_G) * ‖ξ₂ - ξ₁‖ ^ 2
        = ∫ _t in (0 : ℝ)..1,
            min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) *
              (m_G * ‖ξ₂ - ξ₁‖ ^ 2) := by
          rw [intervalIntegral.integral_const]; simp; ring
      _ ≤ ∫ t in (0 : ℝ)..1, innerSL ℝ (ξ₂ - ξ₁) (metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)) := by
          refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            ((innerSL ℝ (ξ₂ - ξ₁)).continuous.comp_continuousOn hcont_d |>.intervalIntegrable_of_Icc
              zero_le_one) fun t ht ↦ ?_
          rw [innerSL_apply_apply, real_inner_comm]
          have h1 := inner_metricPLaplaceDeriv_self_ge hp hm hSym hlo (hseg_ne t ht) (ξ₂ - ξ₁)
          have h2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2)
            (hq_bounds t ht).1 (hq_bounds t ht).2).1
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 hmin_pos.le) (mul_nonneg hm.le (sq_nonneg _))).trans h1
  · rw [hftc]
    have hnorm_le : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)‖ ≤
          ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) * ‖ξ₂ - ξ₁‖ := by
      intro t ht
      set w := metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)
      have h2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2)
        (hq_bounds t ht).1 (hq_bounds t ht).2).2
      have hC : 0 ≤ (1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G :=
        mul_nonneg (mul_nonneg (by positivity)
          (le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _))) (hm.le.trans hmM)
      rcases eq_or_ne w 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have hinner := abs_inner_metricPLaplaceDeriv_le (p := p) hm hSym hlo hhi
          (hseg_ne t ht) (ξ₂ - ξ₁) w
        rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖)] at hinner
        have hpos_w : 0 < ‖w‖ := norm_pos_iff.mpr hne
        have hup : (1 + |p - 2|) * ⟪T (γ t), γ t⟫_ℝ ^ ((p - 2) / 2) * M_G * ‖ξ₂ - ξ₁‖ * ‖w‖ ≤
            ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) * ‖ξ₂ - ξ₁‖ *
              ‖w‖ := by
          have hMG0 : 0 ≤ M_G := hm.le.trans hmM
          gcongr
        nlinarith
    calc ‖∫ t in (0 : ℝ)..1, metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖metricPLaplaceDeriv p T (γ t) (ξ₂ - ξ₁)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1,
            ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) * ‖ξ₂ - ξ₁‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.norm.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hnorm_le
      _ = ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) * ‖ξ₂ - ξ₁‖ := by
          rw [intervalIntegral.integral_const]; simp

/-- Lipschitz dependence of `T ↦ metricPLaplaceVec p T ξ` on symmetric operators with uniform
ellipticity constants `[m_G, M_G]` at a nondegenerate vector `c₀ ≤ ‖ξ‖ ≤ M_v`. -/
theorem norm_metricPLaplaceVec_sub_metric_le [CompleteSpace E] {p m_G M_G c₀ M_v : ℝ}
    (hm : 0 < m_G) (hmM : m_G ≤ M_G) (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {T₁ T₂ : E →L[ℝ] E} (hSym₁ : T₁.toLinearMap.IsSymmetric) (hSym₂ : T₂.toLinearMap.IsSymmetric)
    (hlo₁ : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T₁ v, v⟫_ℝ) (hhi₁ : ∀ v, ⟪T₁ v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    (hlo₂ : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T₂ v, v⟫_ℝ) (hhi₂ : ∀ v, ⟪T₂ v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    {ξ : E} (hξlo : c₀ ≤ ‖ξ‖) (hξhi : ‖ξ‖ ≤ M_v) :
    let a := m_G * c₀ ^ 2
    let b := M_G * M_v ^ 2
    ‖metricPLaplaceVec p T₂ ξ - metricPLaplaceVec p T₁ ξ‖ ≤
      ((|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
        max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v)) * ‖T₂ - T₁‖ := by
  intro a b
  have ha : 0 < a := mul_pos hm (sq_pos_of_pos hc₀)
  have hab : a ≤ b := mul_le_mul hmM (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) (hm.le.trans hmM)
  have hMG0 : 0 ≤ M_G := hm.le.trans hmM
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  let Tt : ℝ → (E →L[ℝ] E) := fun t ↦ (1 - t) • T₁ + t • T₂
  have hTt_d : ∀ t : ℝ, HasDerivAt Tt (T₂ - T₁) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • T₁) ((-1 : ℝ) • T₁) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const T₁
    have h2 : HasDerivAt (fun s : ℝ ↦ s • T₂) ((1 : ℝ) • T₂) t :=
      (hasDerivAt_id t).smul_const T₂
    convert h1.add h2 using 1
    simp [sub_eq_add_neg, add_comm]
  have hTt_bounds : ∀ t ∈ Icc (0 : ℝ) 1,
      a ≤ ⟪Tt t ξ, ξ⟫_ℝ ∧ ⟪Tt t ξ, ξ⟫_ℝ ≤ b ∧ ‖Tt t ξ‖ ≤ M_G * M_v := by
    intro t ht
    have hq_eq : ⟪Tt t ξ, ξ⟫_ℝ = (1 - t) * ⟪T₁ ξ, ξ⟫_ℝ + t * ⟪T₂ ξ, ξ⟫_ℝ := by
      simp [Tt, inner_add_left, inner_smul_left]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hT1_op : ‖T₁‖ ≤ M_G := opNorm_le_of_isSymmetric_quadratic_le hm hmM hSym₁ hlo₁ hhi₁
    have hT2_op : ‖T₂‖ ≤ M_G := opNorm_le_of_isSymmetric_quadratic_le hm hmM hSym₂ hlo₂ hhi₂
    have hlo_t : a ≤ ⟪Tt t ξ, ξ⟫_ℝ := by
      rw [hq_eq]
      have ha1 : a ≤ ⟪T₁ ξ, ξ⟫_ℝ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hξlo 2) hm.le).trans (hlo₁ ξ)
      have ha2 : a ≤ ⟪T₂ ξ, ξ⟫_ℝ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hξlo 2) hm.le).trans (hlo₂ ξ)
      nlinarith [ht.1]
    have hhi_t : ⟪Tt t ξ, ξ⟫_ℝ ≤ b := by
      rw [hq_eq]
      have hb1 : ⟪T₁ ξ, ξ⟫_ℝ ≤ b :=
        (hhi₁ ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξhi 2) hMG0)
      have hb2 : ⟪T₂ ξ, ξ⟫_ℝ ≤ b :=
        (hhi₂ ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξhi 2) hMG0)
      nlinarith [ht.1]
    have hnorm_t : ‖Tt t ξ‖ ≤ M_G * M_v := by
      have h1 : ‖T₁ ξ‖ ≤ M_G * M_v :=
        (T₁.le_opNorm ξ).trans (mul_le_mul hT1_op hξhi (norm_nonneg _) hMG0)
      have h2 : ‖T₂ ξ‖ ≤ M_G * M_v :=
        (T₂.le_opNorm ξ).trans (mul_le_mul hT2_op hξhi (norm_nonneg _) hMG0)
      calc ‖Tt t ξ‖ = ‖(1 - t) • T₁ ξ + t • T₂ ξ‖ := by simp [Tt]
        _ ≤ ‖(1 - t) • T₁ ξ‖ + ‖t • T₂ ξ‖ := norm_add_le _ _
        _ = (1 - t) * ‖T₁ ξ‖ + t * ‖T₂ ξ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * (M_G * M_v) + t * (M_G * M_v) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 h1t) (mul_le_mul_of_nonneg_left h2 ht.1)
        _ = M_G * M_v := by ring
    exact ⟨hlo_t, hhi_t, hnorm_t⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ metricPLaplaceVec p (Tt s) ξ)
        (metricPLaplaceMetricDeriv p (Tt t) (T₂ - T₁) ξ) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hq_pos : 0 < ⟪Tt t ξ, ξ⟫_ℝ := ha.trans_le (hTt_bounds t ht).1
    have hGξ : HasDerivAt (fun s ↦ Tt s ξ) ((T₂ - T₁) ξ) t :=
      (ContinuousLinearMap.apply ℝ E ξ).hasFDerivAt.comp_hasDerivAt t (hTt_d t)
    have hq_d : HasDerivAt (fun s ↦ ⟪Tt s ξ, ξ⟫_ℝ) ⟪(T₂ - T₁) ξ, ξ⟫_ℝ t := by
      simpa only [inner_zero_right, zero_add] using hGξ.inner ℝ (hasDerivAt_const t ξ)
    have hrpow : HasDerivAt (fun s ↦ ⟪Tt s ξ, ξ⟫_ℝ ^ ((p - 2) / 2))
        ((p - 2) / 2 * ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪(T₂ - T₁) ξ, ξ⟫_ℝ) t := by
      have h := (Real.hasDerivAt_rpow_const (x := ⟪Tt t ξ, ξ⟫_ℝ) (p := (p - 2) / 2)
        (Or.inl hq_pos.ne')).comp t hq_d
      have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
      rwa [hexp] at h
    refine ((hrpow.smul hGξ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      metricPLaplaceVec_def p (Tt s) ξ)).congr_deriv ?_
    rw [metricPLaplaceMetricDeriv_def, add_comm]
  have hcont_Tt : Continuous (fun t ↦ Tt t ξ) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont_q : Continuous (fun t ↦ ⟪Tt t ξ, ξ⟫_ℝ) := hcont_Tt.inner continuous_const
  have hcont_d : ContinuousOn (fun t ↦ metricPLaplaceMetricDeriv p (Tt t) (T₂ - T₁) ξ)
      (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 4) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (ha.trans_le (hTt_bounds t ht).1).ne')).continuousWithinAt
    have h2 : ContinuousOn (fun t ↦ ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 2) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (ha.trans_le (hTt_bounds t ht).1).ne')).continuousWithinAt
    have hsum : ContinuousOn
        (fun t ↦ ((p - 2) / 2 * ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪(T₂ - T₁) ξ, ξ⟫_ℝ) • Tt t ξ +
          ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • (T₂ - T₁) ξ) (Icc 0 1) :=
      (((continuousOn_const.mul h1).mul continuousOn_const).smul hcont_Tt.continuousOn).add
        (h2.smul continuousOn_const)
    exact hsum.congr fun t _ ↦ metricPLaplaceMetricDeriv_def p (Tt t) (T₂ - T₁) ξ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_d.intervalIntegrable_of_Icc zero_le_one)
  have hsub_eq : metricPLaplaceVec p T₂ ξ - metricPLaplaceVec p T₁ ξ =
      ∫ t in (0 : ℝ)..1, metricPLaplaceMetricDeriv p (Tt t) (T₂ - T₁) ξ := by
    simpa [Tt] using hftc.symm
  rw [hsub_eq]
  calc ‖∫ t in (0 : ℝ)..1, metricPLaplaceMetricDeriv p (Tt t) (T₂ - T₁) ξ‖
      ≤ ∫ t in (0 : ℝ)..1, ‖metricPLaplaceMetricDeriv p (Tt t) (T₂ - T₁) ξ‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1,
          (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
            max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * ‖T₂ - T₁‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_d.norm.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const
          fun t ht ↦ ?_
        obtain ⟨hlo_t, hhi_t, hnorm_t⟩ := hTt_bounds t ht
        have hq_pos : 0 < ⟪Tt t ξ, ξ⟫_ℝ := ha.trans_le hlo_t
        have hr4 := (rpow_bounds_on_Icc ha hab ((p - 4) / 2) hlo_t hhi_t).2
        have hr2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hlo_t hhi_t).2
        have hSξ : ‖(T₂ - T₁) ξ‖ ≤ ‖T₂ - T₁‖ * M_v :=
          ((T₂ - T₁).le_opNorm ξ).trans (mul_le_mul_of_nonneg_left hξhi (norm_nonneg _))
        have hSξξ : |⟪(T₂ - T₁) ξ, ξ⟫_ℝ| ≤ ‖T₂ - T₁‖ * M_v ^ 2 := by
          calc |⟪(T₂ - T₁) ξ, ξ⟫_ℝ| ≤ ‖(T₂ - T₁) ξ‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖T₂ - T₁‖ * M_v) * M_v := mul_le_mul hSξ hξhi (norm_nonneg _) (by positivity)
            _ = ‖T₂ - T₁‖ * M_v ^ 2 := by ring
        rw [metricPLaplaceMetricDeriv_def]
        calc ‖((p - 2) / 2 * ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪(T₂ - T₁) ξ, ξ⟫_ℝ) • Tt t ξ +
                ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • (T₂ - T₁) ξ‖
            ≤ ‖((p - 2) / 2 * ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * ⟪(T₂ - T₁) ξ, ξ⟫_ℝ) • Tt t ξ‖ +
                ‖⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • (T₂ - T₁) ξ‖ := norm_add_le _ _
          _ = (|p - 2| / 2 * ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 4) / 2) * |⟪(T₂ - T₁) ξ, ξ⟫_ℝ|) * ‖Tt t ξ‖ +
                ⟪Tt t ξ, ξ⟫_ℝ ^ ((p - 2) / 2) * ‖(T₂ - T₁) ξ‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul, abs_mul, abs_div, abs_of_pos (two_pos (α := ℝ)),
                abs_of_pos (Real.rpow_pos_of_pos hq_pos _),
                abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
          _ ≤ (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) *
                (‖T₂ - T₁‖ * M_v ^ 2)) * (M_G * M_v) +
                max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * (‖T₂ - T₁‖ * M_v) := by
              gcongr
          _ = (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
                max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * ‖T₂ - T₁‖ := by ring
    _ = (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
          max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * ‖T₂ - T₁‖ := by
        rw [intervalIntegral.integral_const]; simp

private lemma norm_metricPLaplaceDeriv_sub_le {p m_G M_G c₀ M_v : ℝ}
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {T₁ T₂ : E →L[ℝ] E} {ξ₁ ξ₂ : E}
    (hS₁ : T₁.toLinearMap.IsSymmetric) (hS₂ : T₂.toLinearMap.IsSymmetric)
    (hT₁ : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T₁ v, v⟫_ℝ ∧ ⟪T₁ v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    (hT₂ : ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T₂ v, v⟫_ℝ ∧ ⟪T₂ v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    (hξ₁lo : c₀ ≤ ‖ξ₁‖) (hξ₁hi : ‖ξ₁‖ ≤ M_v) (hξ₂lo : c₀ ≤ ‖ξ₂‖) (hξ₂hi : ‖ξ₂‖ ≤ M_v) :
    let a := m_G * c₀ ^ 2
    let b := M_G * M_v ^ 2
    let R2 := max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2))
    let R4 := max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2))
    let L2 := |(p - 2) / 2| * max (a ^ ((p - 2) / 2 - 1)) (b ^ ((p - 2) / 2 - 1))
    let L4 := |(p - 4) / 2| * max (a ^ ((p - 4) / 2 - 1)) (b ^ ((p - 4) / 2 - 1))
    let C_q := M_v ^ 2 + 2 * M_G * M_v
    ‖metricPLaplaceDeriv p T₁ ξ₁‖ ≤ R2 * M_G + |p - 2| * R4 * (M_G * M_v) ^ 2 ∧
    ‖metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂‖ ≤
      (R2 + (L2 * M_G + |p - 2| * L4 * (M_G * M_v) ^ 2) * C_q +
        |p - 2| * R4 * (2 * M_G * M_v) * (M_v + M_G)) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
  intro a b R2 R4 L2 L4 C_q
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  have hab : a ≤ b :=
    mul_le_mul hMG (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) hMG0
  have hL2 : 0 ≤ L2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _))
  have hL4 : 0 ≤ L4 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _))
  have hT₁_op : ‖T₁‖ ≤ M_G :=
    opNorm_le_of_isSymmetric_quadratic_le hmG hMG hS₁ (fun v ↦ (hT₁ v).1) (fun v ↦ (hT₁ v).2)
  have hT₂_op : ‖T₂‖ ≤ M_G :=
    opNorm_le_of_isSymmetric_quadratic_le hmG hMG hS₂ (fun v ↦ (hT₂ v).1) (fun v ↦ (hT₂ v).2)
  have hq₁ : ⟪T₁ ξ₁, ξ₁⟫_ℝ ∈ Icc a b :=
    ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hξ₁lo 2) hmG.le).trans (hT₁ ξ₁).1,
      (hT₁ ξ₁).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ₁hi 2) hMG0)⟩
  have hq₂ : ⟪T₂ ξ₂, ξ₂⟫_ℝ ∈ Icc a b :=
    ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hξ₂lo 2) hmG.le).trans (hT₂ ξ₂).1,
      (hT₂ ξ₂).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ₂hi 2) hMG0)⟩
  have hT₁ξ₁ : ‖T₁ ξ₁‖ ≤ M_G * M_v :=
    (T₁.le_opNorm ξ₁).trans (mul_le_mul hT₁_op hξ₁hi (norm_nonneg _) hMG0)
  have hT₂ξ₂ : ‖T₂ ξ₂‖ ≤ M_G * M_v :=
    (T₂.le_opNorm ξ₂).trans (mul_le_mul hT₂_op hξ₂hi (norm_nonneg _) hMG0)
  have hrank_norm : ∀ u : E, ‖(innerSL ℝ u).smulRight u‖ ≤ ‖u‖ ^ 2 := fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun h ↦ by
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
      calc |⟪u, h⟫_ℝ| * ‖u‖ ≤ (‖u‖ * ‖h‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖u‖ ^ 2 * ‖h‖ := by ring
  constructor
  · rw [metricPLaplaceDeriv]
    have hr2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq₁.1 hq₁.2).2
    have hr4 := (rpow_bounds_on_Icc ha hab ((p - 4) / 2) hq₁.1 hq₁.2).2
    have hq₁pos : 0 < ⟪T₁ ξ₁, ξ₁⟫_ℝ := ha.trans_le hq₁.1
    calc ‖⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) • T₁ +
            ((p - 2) * ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2)) •
              (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁)‖
        ≤ ‖⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) • T₁‖ +
            ‖((p - 2) * ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2)) •
              (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁)‖ := norm_add_le _ _
      _ = ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) * ‖T₁‖ +
            |p - 2| * ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2) *
              ‖(innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq₁pos _).le,
            Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq₁pos _)]
      _ ≤ R2 * M_G + |p - 2| * R4 * (M_G * M_v) ^ 2 := by
          gcongr
          exact (hrank_norm (T₁ ξ₁)).trans (pow_le_pow_left₀ (norm_nonneg _) hT₁ξ₁ 2)
  · have hv_diff : ‖T₁ ξ₁ - T₂ ξ₂‖ ≤ (M_v + M_G) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
      have hsplit : T₁ ξ₁ - T₂ ξ₂ = (T₁ - T₂) ξ₁ + T₂ (ξ₁ - ξ₂) := by
        simp [map_sub, sub_add_sub_cancel]
      rw [hsplit]
      calc ‖(T₁ - T₂) ξ₁ + T₂ (ξ₁ - ξ₂)‖
          ≤ ‖(T₁ - T₂) ξ₁‖ + ‖T₂ (ξ₁ - ξ₂)‖ := norm_add_le _ _
        _ ≤ ‖T₁ - T₂‖ * M_v + M_G * ‖ξ₁ - ξ₂‖ := add_le_add
            (((T₁ - T₂).le_opNorm ξ₁).trans (mul_le_mul_of_nonneg_left hξ₁hi (norm_nonneg _)))
            ((T₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT₂_op (norm_nonneg _)))
        _ ≤ (M_v + M_G) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
            nlinarith [norm_nonneg (T₁ - T₂), norm_nonneg (ξ₁ - ξ₂)]
    have hq_diff : |⟪T₁ ξ₁, ξ₁⟫_ℝ - ⟪T₂ ξ₂, ξ₂⟫_ℝ| ≤ C_q * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
      have hsplit : ⟪T₁ ξ₁, ξ₁⟫_ℝ - ⟪T₂ ξ₂, ξ₂⟫_ℝ =
          ⟪(T₁ - T₂) ξ₁, ξ₁⟫_ℝ + ⟪T₂ (ξ₁ - ξ₂), ξ₁⟫_ℝ + ⟪T₂ ξ₂, ξ₁ - ξ₂⟫_ℝ := by
        simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, inner_sub_left,
          inner_sub_right]
        ring
      rw [hsplit]
      have h1 : |⟪(T₁ - T₂) ξ₁, ξ₁⟫_ℝ| ≤ ‖T₁ - T₂‖ * M_v ^ 2 := by
        calc |⟪(T₁ - T₂) ξ₁, ξ₁⟫_ℝ| ≤ ‖(T₁ - T₂) ξ₁‖ * ‖ξ₁‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖T₁ - T₂‖ * M_v) * M_v := mul_le_mul
              (((T₁ - T₂).le_opNorm ξ₁).trans (mul_le_mul_of_nonneg_left hξ₁hi (norm_nonneg _)))
              hξ₁hi (norm_nonneg _) (by positivity)
          _ = ‖T₁ - T₂‖ * M_v ^ 2 := by ring
      have h2 : |⟪T₂ (ξ₁ - ξ₂), ξ₁⟫_ℝ| ≤ M_G * M_v * ‖ξ₁ - ξ₂‖ := by
        calc |⟪T₂ (ξ₁ - ξ₂), ξ₁⟫_ℝ| ≤ ‖T₂ (ξ₁ - ξ₂)‖ * ‖ξ₁‖ := abs_real_inner_le_norm _ _
          _ ≤ (M_G * ‖ξ₁ - ξ₂‖) * M_v := mul_le_mul
              ((T₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT₂_op (norm_nonneg _)))
              hξ₁hi (norm_nonneg _) (by positivity)
          _ = M_G * M_v * ‖ξ₁ - ξ₂‖ := by ring
      have h3 : |⟪T₂ ξ₂, ξ₁ - ξ₂⟫_ℝ| ≤ M_G * M_v * ‖ξ₁ - ξ₂‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hT₂ξ₂ (norm_nonneg _))
      calc |⟪(T₁ - T₂) ξ₁, ξ₁⟫_ℝ + ⟪T₂ (ξ₁ - ξ₂), ξ₁⟫_ℝ + ⟪T₂ ξ₂, ξ₁ - ξ₂⟫_ℝ|
          ≤ |⟪(T₁ - T₂) ξ₁, ξ₁⟫_ℝ + ⟪T₂ (ξ₁ - ξ₂), ξ₁⟫_ℝ| +
              |⟪T₂ ξ₂, ξ₁ - ξ₂⟫_ℝ| := abs_add_le _ _
        _ ≤ |⟪(T₁ - T₂) ξ₁, ξ₁⟫_ℝ| + |⟪T₂ (ξ₁ - ξ₂), ξ₁⟫_ℝ| + |⟪T₂ ξ₂, ξ₁ - ξ₂⟫_ℝ| :=
            add_le_add_left (abs_add_le _ _) _
        _ ≤ ‖T₁ - T₂‖ * M_v ^ 2 + M_G * M_v * ‖ξ₁ - ξ₂‖ + M_G * M_v * ‖ξ₁ - ξ₂‖ := by linarith
        _ ≤ C_q * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
            dsimp only [C_q]
            nlinarith [norm_nonneg (T₁ - T₂), norm_nonneg (ξ₁ - ξ₂),
              sq_nonneg M_v, mul_nonneg hMG0 hMv0]
    have hrank_sub : ‖(innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) -
        (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂)‖ ≤ (2 * M_G * M_v) * ‖T₁ ξ₁ - T₂ ξ₂‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
        rw [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply]
        have hsp : ⟪T₁ ξ₁, h⟫_ℝ • T₁ ξ₁ - ⟪T₂ ξ₂, h⟫_ℝ • T₂ ξ₂ =
            ⟪T₁ ξ₁ - T₂ ξ₂, h⟫_ℝ • T₁ ξ₁ + ⟪T₂ ξ₂, h⟫_ℝ • (T₁ ξ₁ - T₂ ξ₂) := by
          rw [inner_sub_left, sub_smul, smul_sub]; abel
        rw [hsp]
        calc ‖⟪T₁ ξ₁ - T₂ ξ₂, h⟫_ℝ • T₁ ξ₁ + ⟪T₂ ξ₂, h⟫_ℝ • (T₁ ξ₁ - T₂ ξ₂)‖
            ≤ ‖⟪T₁ ξ₁ - T₂ ξ₂, h⟫_ℝ • T₁ ξ₁‖ + ‖⟪T₂ ξ₂, h⟫_ℝ • (T₁ ξ₁ - T₂ ξ₂)‖ :=
              norm_add_le _ _
          _ = |⟪T₁ ξ₁ - T₂ ξ₂, h⟫_ℝ| * ‖T₁ ξ₁‖ + |⟪T₂ ξ₂, h⟫_ℝ| * ‖T₁ ξ₁ - T₂ ξ₂‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ (‖T₁ ξ₁ - T₂ ξ₂‖ * ‖h‖) * (M_G * M_v) +
                ((M_G * M_v) * ‖h‖) * ‖T₁ ξ₁ - T₂ ξ₂‖ := by
              gcongr
              · exact abs_real_inner_le_norm _ _
              · exact (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right hT₂ξ₂ (norm_nonneg _))
          _ = (2 * M_G * M_v) * ‖T₁ ξ₁ - T₂ ξ₂‖ * ‖h‖ := by ring
    have hq₂pos : 0 < ⟪T₂ ξ₂, ξ₂⟫_ℝ := ha.trans_le hq₂.1
    have h1 : ‖⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) • T₁ - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) • T₂‖ ≤
        (L2 * M_G * C_q + R2) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
      have hsp : ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) • T₁ - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) • T₂ =
          (⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2)) • T₁ +
            ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) • (T₁ - T₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hsp]
      have hrl := abs_rpow_sub_rpow_le (s := (p - 2) / 2) ha hab hq₁ hq₂
      have hr2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq₂.1 hq₂.2).2
      have hR2 : 0 ≤ R2 := le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
      calc ‖(⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2)) • T₁ +
              ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) • (T₁ - T₂)‖
          ≤ ‖(⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2)) • T₁‖ +
              ‖⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) • (T₁ - T₂)‖ := norm_add_le _ _
        _ = |⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2)| * ‖T₁‖ +
              ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) * ‖T₁ - T₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos hq₂pos _).le]
        _ ≤ (L2 * (C_q * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖))) * M_G + R2 * ‖T₁ - T₂‖ := by
            gcongr
            exact hrl.trans (mul_le_mul_of_nonneg_left hq_diff hL2)
        _ ≤ (L2 * M_G * C_q + R2) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
            nlinarith [hR2, norm_nonneg (ξ₁ - ξ₂)]
    have h2 : ‖((p - 2) * ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) -
        ((p - 2) * ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂)‖ ≤
        (|p - 2| * L4 * (M_G * M_v) ^ 2 * C_q +
          |p - 2| * R4 * (2 * M_G * M_v) * (M_v + M_G)) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
      have hsp :
          ((p - 2) * ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) -
          ((p - 2) * ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂) =
          ((p - 2) * (⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2))) •
            (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) +
          ((p - 2) * ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2)) •
            ((innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) - (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂)) := by
        rw [mul_sub, sub_smul, smul_sub]; abel
      rw [hsp]
      have hrl := abs_rpow_sub_rpow_le (s := (p - 4) / 2) ha hab hq₁ hq₂
      have hr4 := (rpow_bounds_on_Icc ha hab ((p - 4) / 2) hq₂.1 hq₂.2).2
      calc _ ≤ ‖((p - 2) * (⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2))) •
                  (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁)‖ +
                ‖((p - 2) * ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2)) •
                  ((innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) -
                    (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂))‖ := norm_add_le _ _
        _ = |p - 2| * |⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2) - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2)| *
              ‖(innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁)‖ +
            |p - 2| * ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2) *
              ‖(innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) -
                (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hq₂pos _)]
        _ ≤ |p - 2| * (L4 * (C_q * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖))) * (M_G * M_v) ^ 2 +
            |p - 2| * R4 * ((2 * M_G * M_v) * ((M_v + M_G) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖))) := by
            gcongr
            · exact hrl.trans (mul_le_mul_of_nonneg_left hq_diff hL4)
            · exact (hrank_norm (T₁ ξ₁)).trans (pow_le_pow_left₀ (norm_nonneg _) hT₁ξ₁ 2)
            · exact hrank_sub.trans (mul_le_mul_of_nonneg_left hv_diff (by positivity))
        _ = (|p - 2| * L4 * (M_G * M_v) ^ 2 * C_q +
              |p - 2| * R4 * (2 * M_G * M_v) * (M_v + M_G)) * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by ring
    have hspD : metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂ =
        (⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 2) / 2) • T₁ - ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 2) / 2) • T₂) +
        (((p - 2) * ⟪T₁ ξ₁, ξ₁⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T₁ ξ₁)).smulRight (T₁ ξ₁) -
         ((p - 2) * ⟪T₂ ξ₂, ξ₂⟫_ℝ ^ ((p - 4) / 2)) • (innerSL ℝ (T₂ ξ₂)).smulRight (T₂ ξ₂)) := by
      simp only [metricPLaplaceDeriv]; abel
    rw [hspD]
    exact (norm_add_le _ _).trans (by linarith)

/-- Quantitative Lipschitz continuity of `(ρ, T, ξ) ↦ ρ • metricPLaplaceDeriv p T ξ` on the
nondegenerate region `{m_ρ ≤ ρ ≤ M_ρ, m_G ≤ T ≤ M_G, c₀ ≤ ‖ξ‖ ≤ M_v}`. -/
theorem exists_lipschitz_smul_metricPLaplaceDeriv {p m_ρ M_ρ m_G M_G c₀ M_v : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ρ₁ ρ₂ : ℝ} {T₁ T₂ : E →L[ℝ] E} {ξ₁ ξ₂ : E},
        m_ρ ≤ ρ₁ → ρ₁ ≤ M_ρ → m_ρ ≤ ρ₂ → ρ₂ ≤ M_ρ →
        T₁.toLinearMap.IsSymmetric → T₂.toLinearMap.IsSymmetric →
        (∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T₁ v, v⟫_ℝ ∧ ⟪T₁ v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2) →
        (∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪T₂ v, v⟫_ℝ ∧ ⟪T₂ v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2) →
        c₀ ≤ ‖ξ₁‖ → ‖ξ₁‖ ≤ M_v → c₀ ≤ ‖ξ₂‖ → ‖ξ₂‖ ≤ M_v →
        ‖ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ - ρ₂ • metricPLaplaceDeriv p T₂ ξ₂‖ ≤
          C * (|ρ₁ - ρ₂| + ‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
  let a := m_G * c₀ ^ 2
  let b := M_G * M_v ^ 2
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  let R2 := max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2))
  let R4 := max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2))
  let L2 := |(p - 2) / 2| * max (a ^ ((p - 2) / 2 - 1)) (b ^ ((p - 2) / 2 - 1))
  let L4 := |(p - 4) / 2| * max (a ^ ((p - 4) / 2 - 1)) (b ^ ((p - 4) / 2 - 1))
  have hR2 : 0 ≤ R2 := le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  have hR4 : 0 ≤ R4 := le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  let D_max := R2 * M_G + |p - 2| * R4 * (M_G * M_v) ^ 2
  let C_q := M_v ^ 2 + 2 * M_G * M_v
  let C_T := M_ρ * (R2 + (L2 * M_G + |p - 2| * L4 * (M_G * M_v) ^ 2) * C_q +
    |p - 2| * R4 * (2 * M_G * M_v) * (M_v + M_G))
  refine ⟨max D_max C_T, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro ρ₁ ρ₂ T₁ T₂ ξ₁ ξ₂ _ _ hρ₂lo hρ₂hi hS₁ hS₂ hT₁ hT₂ hξ₁lo hξ₁hi hξ₂lo hξ₂hi
  obtain ⟨hD₁_norm, hD_diff⟩ := norm_metricPLaplaceDeriv_sub_le (p := p)
    hmG hMG hc₀ hcM hS₁ hS₂ hT₁ hT₂ hξ₁lo hξ₁hi hξ₂lo hξ₂hi
  have hsp_all : ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ - ρ₂ • metricPLaplaceDeriv p T₂ ξ₂ =
      (ρ₁ - ρ₂) • metricPLaplaceDeriv p T₁ ξ₁ +
        ρ₂ • (metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsp_all]
  calc ‖(ρ₁ - ρ₂) • metricPLaplaceDeriv p T₁ ξ₁ +
          ρ₂ • (metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂)‖
      ≤ ‖(ρ₁ - ρ₂) • metricPLaplaceDeriv p T₁ ξ₁‖ +
          ‖ρ₂ • (metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂)‖ := norm_add_le _ _
    _ = |ρ₁ - ρ₂| * ‖metricPLaplaceDeriv p T₁ ξ₁‖ +
          ρ₂ * ‖metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hmρ.le.trans hρ₂lo)]
    _ ≤ |ρ₁ - ρ₂| * D_max + C_T * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
        have h1 : |ρ₁ - ρ₂| * ‖metricPLaplaceDeriv p T₁ ξ₁‖ ≤ |ρ₁ - ρ₂| * D_max :=
          mul_le_mul_of_nonneg_left hD₁_norm (abs_nonneg _)
        have h2 : ρ₂ * ‖metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂‖ ≤
            C_T * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
          calc ρ₂ * ‖metricPLaplaceDeriv p T₁ ξ₁ - metricPLaplaceDeriv p T₂ ξ₂‖
              ≤ M_ρ * ((R2 + (L2 * M_G + |p - 2| * L4 * (M_G * M_v) ^ 2) * C_q +
                  |p - 2| * R4 * (2 * M_G * M_v) * (M_v + M_G)) *
                    (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖)) :=
                mul_le_mul hρ₂hi hD_diff (norm_nonneg _) hMρ0
            _ = C_T * (‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by dsimp only [C_T]; ring
        linarith
    _ ≤ max D_max C_T * (|ρ₁ - ρ₂| + ‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖) := by
        have hA : D_max ≤ max D_max C_T := le_max_left _ _
        have hB : C_T ≤ max D_max C_T := le_max_right _ _
        nlinarith [abs_nonneg (ρ₁ - ρ₂), norm_nonneg (T₁ - T₂), norm_nonneg (ξ₁ - ξ₂)]

end LinearizedAlgebra

/-! ### 2. Coefficient Matrix, Uniform Ellipticity, and Hölder Continuity -/

section MatrixCoeff

variable {n : ℕ}

/-- Coefficient matrix of the linearized metric `p`-Laplace operator in `ℝ^{n+1}`. -/
def metricPLaplaceMatrix (p ρ : ℝ)
    (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    ρ * ⟪metricPLaplaceDeriv p T ξ (EuclideanSpace.single j 1),
      EuclideanSpace.single i 1⟫_ℝ

@[simp]
theorem metricPLaplaceMatrix_apply (p ρ : ℝ)
    (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    metricPLaplaceMatrix p ρ T ξ i j =
      ρ * ⟪metricPLaplaceDeriv p T ξ (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ := by
  rfl

/-- The matrix bilinear form of `metricPLaplaceMatrix p ρ T ξ` agrees with
`⟪ρ • metricPLaplaceDeriv p T ξ ζ, η⟫_ℝ`. -/
theorem matrixBilinearForm_metricPLaplaceMatrix (p ρ : ℝ)
    (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ξ η ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    matrixBilinearForm (metricPLaplaceMatrix p ρ T ξ) η ζ =
      ⟪ρ • metricPLaplaceDeriv p T ξ ζ, η⟫_ℝ := by
  have hη : η = ∑ i : Fin (n + 1), η i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr η).symm
  have hζ : ζ = ∑ j : Fin (n + 1), ζ j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr ζ).symm
  rw [matrixBilinearForm_apply]
  conv_rhs => rw [hη, hζ]
  simp only [dotProduct, Matrix.mulVec, metricPLaplaceMatrix_apply, map_sum, map_smul,
    Finset.smul_sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Uniform ellipticity of `x ↦ metricPLaplaceMatrix p (ρ x) (G x) (g x)` on a nondegenerate set. -/
theorem uniformlyEllipticOn_metricPLaplaceMatrix {p m_ρ M_ρ m_G M_G c₀ M_v : ℝ}
    (hp : 1 < p) (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hρ : ∀ x ∈ S, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ S, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ S, ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ ∧ ⟪G x v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    (hg : ∀ x ∈ S, c₀ ≤ ‖g x‖ ∧ ‖g x‖ ≤ M_v) :
    let a := m_G * c₀ ^ 2
    let b := M_G * M_v ^ 2
    let lam := m_ρ * min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * m_G
    let Lam := M_ρ * (1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G
    UniformlyEllipticOn S (fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (g x)) lam Lam := by
  intro a b lam Lam
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hab : a ≤ b := mul_le_mul hMG (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _)
    (hmG.le.trans hMG)
  have hmin_pos : 0 < min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
    lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans_le hab) _)
  have hmin1_pos : 0 < min 1 (p - 1) := lt_min zero_lt_one (sub_pos.mpr hp)
  have hlam : 0 < lam := mul_pos (mul_pos (mul_pos hmρ hmin1_pos) hmin_pos) hmG
  have hlamLam : lam ≤ Lam := by
    have h1 : min 1 (p - 1) ≤ 1 + |p - 2| :=
      (min_le_left _ _).trans (by linarith [abs_nonneg (p - 2)])
    have h2 : min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) ≤
        max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) := (min_le_left _ _).trans (le_max_left _ _)
    have h3 : m_ρ * min 1 (p - 1) ≤ M_ρ * (1 + |p - 2|) :=
      mul_le_mul hMρ h1 hmin1_pos.le (hmρ.le.trans hMρ)
    have h4 : m_ρ * min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) ≤
        M_ρ * (1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
      mul_le_mul h3 h2 hmin_pos.le (mul_nonneg (hmρ.le.trans hMρ) (by positivity))
    exact mul_le_mul h4 hMG hmG.le (mul_nonneg (mul_nonneg (hmρ.le.trans hMρ) (by positivity))
      (hmin_pos.le.trans h2))
  rw [uniformlyEllipticOn_iff]
  refine ⟨hlam, hlamLam, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ζ ↦ ?_⟩⟩
  · have hgne : g x ≠ 0 := fun h0 ↦ by
      have := (hg x hx).1; rw [h0, norm_zero] at this; linarith
    have hq_lo : a ≤ ⟪G x (g x), g x⟫_ℝ :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hc₀.le (hg x hx).1 2) hmG.le).trans (hGe x hx _).1
    have hq_hi : ⟪G x (g x), g x⟫_ℝ ≤ b :=
      (hGe x hx _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hg x hx).2 2) (hmG.le.trans hMG))
    have hrb := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).1
    have h1 := inner_metricPLaplaceDeriv_self_ge hp hmG (hGs x hx)
      (fun v ↦ (hGe x hx v).1) hgne ξ
    rw [← matrixBilinearForm_self, matrixBilinearForm_metricPLaplaceMatrix, inner_smul_left,
      conj_trivial]
    calc lam * ‖ξ‖ ^ 2
        = m_ρ * (min 1 (p - 1) * min (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) *
            (m_G * ‖ξ‖ ^ 2)) := by dsimp only [lam]; ring
      _ ≤ ρ x * ⟪metricPLaplaceDeriv p (G x) (g x) ξ, ξ⟫_ℝ :=
          mul_le_mul (hρ x hx).1 ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrb hmin1_pos.le) (mul_nonneg hmG.le (sq_nonneg _))).trans
              h1) (by positivity) (hmρ.le.trans (hρ x hx).1)
  · have hgne : g x ≠ 0 := fun h0 ↦ by
      have := (hg x hx).1; rw [h0, norm_zero] at this; linarith
    have hq_lo : a ≤ ⟪G x (g x), g x⟫_ℝ :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hc₀.le (hg x hx).1 2) hmG.le).trans (hGe x hx _).1
    have hq_hi : ⟪G x (g x), g x⟫_ℝ ≤ b :=
      (hGe x hx _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hg x hx).2 2) (hmG.le.trans hMG))
    have hrb := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
    have h1 := abs_inner_metricPLaplaceDeriv_le (p := p) hmG (hGs x hx)
      (fun v ↦ (hGe x hx v).1) (fun v ↦ (hGe x hx v).2) hgne ζ η
    rw [← matrixBilinearForm_apply, matrixBilinearForm_metricPLaplaceMatrix, inner_smul_left,
      conj_trivial, abs_mul, abs_of_pos (hmρ.trans_le (hρ x hx).1)]
    have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
    have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
    calc ρ x * |⟪metricPLaplaceDeriv p (G x) (g x) ζ, η⟫_ℝ|
        ≤ M_ρ * ((1 + |p - 2|) * ⟪G x (g x), g x⟫_ℝ ^ ((p - 2) / 2) * M_G * ‖ζ‖ * ‖η‖) :=
          mul_le_mul (hρ x hx).2 h1 (abs_nonneg _) hMρ0
      _ ≤ M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) *
            M_G * ‖ζ‖ * ‖η‖) := by
          gcongr
      _ = Lam * ‖η‖ * ‖ζ‖ := by dsimp only [Lam]; ring

/-- Hölder continuity of `x ↦ matrixBilinearForm (metricPLaplaceMatrix p (ρ x) (G x) (g x))`
on a nondegenerate set when `ρ`, `G`, and `g` are `α`-Hölder. -/
theorem exists_holderOnWith_matrixBilinearForm_metricPLaplaceMatrix
    {p m_ρ M_ρ m_G M_G c₀ M_v : ℝ} {α : ℝ≥0}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {K_ρ K_G K_g : ℝ≥0}
    (hρ : ∀ x ∈ S, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ S, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ S, ∀ v, m_G * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫_ℝ ∧ ⟪G x v, v⟫_ℝ ≤ M_G * ‖v‖ ^ 2)
    (hg : ∀ x ∈ S, c₀ ≤ ‖g x‖ ∧ ‖g x‖ ≤ M_v)
    (hρh : HolderOnWith K_ρ α ρ S) (hGh : HolderOnWith K_G α G S)
    (hgh : HolderOnWith K_g α g S) :
    ∃ K : ℝ≥0, HolderOnWith K α
      (fun x ↦ matrixBilinearForm (metricPLaplaceMatrix p (ρ x) (G x) (g x))) S := by
  obtain ⟨C, hC0, hClip⟩ := exists_lipschitz_smul_metricPLaplaceDeriv
    (E := EuclideanSpace ℝ (Fin (n + 1))) (p := p) hmρ hMρ hmG hMG hc₀ hcM
  refine ⟨Real.toNNReal (C * ((K_ρ : ℝ) + K_G + K_g)), fun x hx y hy ↦ ?_⟩
  rw [edist_dist, edist_dist]
  have hdist : dist (matrixBilinearForm (metricPLaplaceMatrix p (ρ x) (G x) (g x)))
      (matrixBilinearForm (metricPLaplaceMatrix p (ρ y) (G y) (g y))) ≤
      C * ((K_ρ : ℝ) + K_G + K_g) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm, ← matrixBilinearForm_sub]
    have hnorm : ‖matrixBilinearForm (metricPLaplaceMatrix p (ρ x) (G x) (g x) -
        metricPLaplaceMatrix p (ρ y) (G y) (g y))‖ ≤
        ‖ρ x • metricPLaplaceDeriv p (G x) (g x) - ρ y • metricPLaplaceDeriv p (G y) (g y)‖ := by
      refine matrixBilinearForm_opNorm_le_of_upper_bound _ (norm_nonneg _) fun η ζ ↦ ?_
      rw [← matrixBilinearForm_apply, matrixBilinearForm_sub,
        FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply,
        matrixBilinearForm_metricPLaplaceMatrix, matrixBilinearForm_metricPLaplaceMatrix,
        ← inner_sub_left, ← smul_apply, ← smul_apply,
        ← Pi.sub_apply, ← FunLike.coe_sub]
      calc |⟪(ρ x • metricPLaplaceDeriv p (G x) (g x) -
              ρ y • metricPLaplaceDeriv p (G y) (g y)) ζ, η⟫_ℝ|
          ≤ ‖(ρ x • metricPLaplaceDeriv p (G x) (g x) -
              ρ y • metricPLaplaceDeriv p (G y) (g y)) ζ‖ * ‖η‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖ρ x • metricPLaplaceDeriv p (G x) (g x) -
              ρ y • metricPLaplaceDeriv p (G y) (g y)‖ * ‖ζ‖) * ‖η‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ ζ) (norm_nonneg _)
        _ = ‖ρ x • metricPLaplaceDeriv p (G x) (g x) -
              ρ y • metricPLaplaceDeriv p (G y) (g y)‖ * ‖η‖ * ‖ζ‖ := by ring
    have h1 := hClip (hρ x hx).1 (hρ x hx).2 (hρ y hy).1 (hρ y hy).2
      (hGs x hx) (hGs y hy) (hGe x hx) (hGe y hy)
      (hg x hx).1 (hg x hx).2 (hg y hy).1 (hg y hy).2
    have hρd : |ρ x - ρ y| ≤ (K_ρ : ℝ) * dist x y ^ (α : ℝ) := by
      simpa only [Real.dist_eq] using hρh.dist_le_of_le hx hy le_rfl
    have hGd : ‖G x - G y‖ ≤ (K_G : ℝ) * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using hGh.dist_le_of_le hx hy le_rfl
    have hgd : ‖g x - g y‖ ≤ (K_g : ℝ) * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using hgh.dist_le_of_le hx hy le_rfl
    calc ‖matrixBilinearForm (metricPLaplaceMatrix p (ρ x) (G x) (g x) -
            metricPLaplaceMatrix p (ρ y) (G y) (g y))‖
        ≤ C * (|ρ x - ρ y| + ‖G x - G y‖ + ‖g x - g y‖) := hnorm.trans h1
      _ ≤ C * ((K_ρ : ℝ) * dist x y ^ (α : ℝ) + K_G * dist x y ^ (α : ℝ) +
            K_g * dist x y ^ (α : ℝ)) := by gcongr
      _ = C * ((K_ρ : ℝ) + K_G + K_g) * dist x y ^ (α : ℝ) := by ring
  rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hdist

end MatrixCoeff

end TauCeti.PDE
