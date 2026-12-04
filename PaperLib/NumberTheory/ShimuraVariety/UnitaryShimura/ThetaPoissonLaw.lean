/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Binary Norm-Form Theta Series: 2D Poisson Functional Equation and Cusp Tail Bounds

This module establishes the two-dimensional Poisson summation functional equation and explicit
cusp exponential decay estimates for the binary diagonal norm-form theta product attached to a
positive integer discriminant parameter `D ≥ 1` and real scale `t > 0`.

## Main declaration

- `ThetaPoissonLaw.binary_theta_poisson_and_cusp_bounds`: for `1 ≤ D` and `0 < t`,
  proves the exact transformation identity relating the product of one-dimensional Gaussian theta
  sums at `(t, D * t)` to `(t * √D)⁻¹` times the dual product at `((D * t)⁻¹, D * (D * t)⁻¹)`,
  together with the lower bound `1 ≤ θ(t) * θ(D * t)` and explicit cusp tail estimate
  `θ(t) * θ(D * t) - 1 ≤ 8 * exp(-π * t)` for all `1 ≤ t`.
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ThetaPoissonLaw

private theorem tsum_exp_neg_pi_mul_int_sq {u : ℝ} (hu : 0 < u) :
    (∑' n : ℤ, Real.exp (-Real.pi * u * (n : ℝ) ^ 2)) =
      (Real.sqrt u)⁻¹ * ∑' n : ℤ, Real.exp (-Real.pi * (1 / u) * (n : ℝ) ^ 2) := by
  have h := Real.tsum_exp_neg_mul_int_sq hu
  rw [← Real.sqrt_eq_rpow] at h
  rw [one_div (Real.sqrt u)] at h
  refine h.trans ?_
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  ring

private theorem theta_two_dim_poisson {D : ℕ} (hD1 : 1 ≤ D) {t : ℝ} (ht : 0 < t) :
    (∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) *
        (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) =
      (t * Real.sqrt (D : ℝ))⁻¹ *
        ((∑' x : ℤ, Real.exp (-Real.pi * (1 / ((D : ℝ) * t)) * (x : ℝ) ^ 2)) *
          (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * (1 / ((D : ℝ) * t)) * (y : ℝ) ^ 2))) := by
  have hD0 : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one hD1
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD0
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hDt_pos : 0 < (D : ℝ) * t := mul_pos hD_pos ht
  have hx := tsum_exp_neg_pi_mul_int_sq ht
  have hy := tsum_exp_neg_pi_mul_int_sq hDt_pos
  have hy_lhs :
      (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) =
        ∑' y : ℤ, Real.exp (-Real.pi * ((D : ℝ) * t) * (y : ℝ) ^ 2) := by
    refine tsum_congr fun y => ?_
    congr 1
    ring
  have hD_cancel : (D : ℝ) * (1 / ((D : ℝ) * t)) = 1 / t := by
    rw [one_div]
    rw [mul_inv_rev]
    rw [← mul_assoc]
    rw [mul_comm (D : ℝ) t⁻¹]
    rw [mul_assoc]
    rw [mul_inv_cancel₀ hD_ne]
    rw [mul_one]
    rw [← one_div]
  have hy_rhs :
      (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * (1 / ((D : ℝ) * t)) * (y : ℝ) ^ 2)) =
        ∑' y : ℤ, Real.exp (-Real.pi * (1 / t) * (y : ℝ) ^ 2) := by
    refine tsum_congr fun y => ?_
    congr 1
    rw [mul_assoc (-Real.pi) (D : ℝ) (1 / ((D : ℝ) * t))]
    rw [hD_cancel]
  have h_pref :
      (Real.sqrt t)⁻¹ * (Real.sqrt ((D : ℝ) * t))⁻¹ = (t * Real.sqrt (D : ℝ))⁻¹ := by
    rw [← mul_inv]
    congr 1
    rw [Real.sqrt_mul (le_of_lt hD_pos)]
    rw [mul_comm (Real.sqrt (D : ℝ)) (Real.sqrt t)]
    rw [← mul_assoc]
    rw [Real.mul_self_sqrt (le_of_lt ht)]
  rw [hy_lhs, hx, hy, hy_rhs]
  have h_rearr :
      (Real.sqrt t)⁻¹ * (∑' n : ℤ, Real.exp (-Real.pi * (1 / t) * (n : ℝ) ^ 2)) *
          ((Real.sqrt ((D : ℝ) * t))⁻¹ *
            ∑' n : ℤ, Real.exp (-Real.pi * (1 / ((D : ℝ) * t)) * (n : ℝ) ^ 2)) =
        (Real.sqrt t)⁻¹ * (Real.sqrt ((D : ℝ) * t))⁻¹ *
          ((∑' x : ℤ, Real.exp (-Real.pi * (1 / ((D : ℝ) * t)) * (x : ℝ) ^ 2)) *
            ∑' y : ℤ, Real.exp (-Real.pi * (1 / t) * (y : ℝ) ^ 2)) := by
    ring
  rw [h_rearr, h_pref]

private theorem tsum_nat_exp_neg_pi_mul_succ_sq_bound {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℕ => Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2)) ∧
      (∑' k : ℕ, Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2)) ≤
        Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi * u))⁻¹ := by
  have h_neg : -Real.pi * u < 0 := by
    nlinarith [Real.pi_pos]
  have hr_nonneg : 0 ≤ Real.exp (-Real.pi * u) := Real.exp_nonneg _
  have hr_lt_one : Real.exp (-Real.pi * u) < 1 := Real.exp_lt_one_iff.mpr h_neg
  have h_geom :
      HasSum (fun k : ℕ => Real.exp (-Real.pi * u) * Real.exp (-Real.pi * u) ^ k)
        (Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi * u))⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (Real.exp (-Real.pi * u))
  have h_le :
      ∀ k : ℕ,
        Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2) ≤
          Real.exp (-Real.pi * u) * Real.exp (-Real.pi * u) ^ k := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
      nlinarith
    have h_exp_le :
        Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2) ≤
          Real.exp (-Real.pi * u * ((k : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have h_exp_eq :
        Real.exp (-Real.pi * u * ((k : ℝ) + 1)) =
          Real.exp (-Real.pi * u) * Real.exp (-Real.pi * u) ^ k := by
      have h_lin : -Real.pi * u * ((k : ℝ) + 1) = -Real.pi * u + (k : ℝ) * (-Real.pi * u) := by
        ring
      rw [h_lin, Real.exp_add, Real.exp_nat_mul]
    exact h_exp_le.trans_eq h_exp_eq
  have h_sum : Summable (fun k : ℕ => Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) h_le h_geom.summable
  refine ⟨h_sum, ?_⟩
  exact (h_sum.tsum_le_tsum h_le h_geom.summable).trans_eq h_geom.tsum_eq

private theorem tsum_int_exp_neg_pi_mul_sq_eq_one_add_two_mul {u : ℝ} (hu : 0 < u) :
    (∑' n : ℤ, Real.exp (-Real.pi * u * (n : ℝ) ^ 2)) =
      1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2) := by
  have h_tail : Summable (fun k : ℕ => Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2)) :=
    (tsum_nat_exp_neg_pi_mul_succ_sq_bound hu).1
  have h_pos_eq :
      (fun k : ℕ => Real.exp (-Real.pi * u * (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2)) =
        fun k : ℕ => Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2) := by
    funext k
    congr 1
    push_cast
    ring
  have h_neg_eq :
      (fun k : ℕ => Real.exp (-Real.pi * u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) =
        fun k : ℕ => Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2) := by
    funext k
    congr 1
    push_cast
    ring
  have hf1 : Summable (fun k : ℕ => Real.exp (-Real.pi * u * (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2)) := by
    rw [h_pos_eq]
    exact h_tail
  have hf2 :
      Summable (fun k : ℕ => Real.exp (-Real.pi * u * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
    rw [h_neg_eq]
    exact h_tail
  have h_split :=
    tsum_of_add_one_of_neg_add_one
      (f := fun n : ℤ => Real.exp (-Real.pi * u * (n : ℝ) ^ 2)) hf1 hf2
  have h_zero : Real.exp (-Real.pi * u * ((0 : ℤ) : ℝ) ^ 2) = 1 := by
    have hz : -Real.pi * u * ((0 : ℤ) : ℝ) ^ 2 = 0 := by
      push_cast
      ring
    rw [hz, Real.exp_zero]
  rw [h_split, h_pos_eq, h_neg_eq, h_zero]
  ring

private theorem one_dim_theta_cusp_bounds {u : ℝ} (hu1 : 1 ≤ u) :
    Real.exp (-Real.pi * u) ≤ 1 / 4 ∧
      1 ≤ (∑' n : ℤ, Real.exp (-Real.pi * u * (n : ℝ) ^ 2)) ∧
      (∑' n : ℤ, Real.exp (-Real.pi * u * (n : ℝ) ^ 2)) - 1 ≤
        (8 / 3 : ℝ) * Real.exp (-Real.pi * u) := by
  have hu : 0 < u := by
    linarith
  have h_pi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h_four_le_lin : (4 : ℝ) ≤ Real.pi * u + 1 := by
    nlinarith
  have h_four_le_exp : (4 : ℝ) ≤ Real.exp (Real.pi * u) :=
    h_four_le_lin.trans (Real.add_one_le_exp (Real.pi * u))
  have h_sum_zero : -Real.pi * u + Real.pi * u = 0 := by
    ring
  have h_exp_prod : Real.exp (-Real.pi * u) * Real.exp (Real.pi * u) = 1 := by
    rw [← Real.exp_add, h_sum_zero, Real.exp_zero]
  have h_exp_nonneg : 0 ≤ Real.exp (-Real.pi * u) := Real.exp_nonneg _
  have h_exp_quarter : Real.exp (-Real.pi * u) ≤ 1 / 4 := by
    nlinarith
  have h_one_sub_pos : 0 < 1 - Real.exp (-Real.pi * u) := by
    linarith
  have h_inv_nonneg : 0 ≤ (1 - Real.exp (-Real.pi * u))⁻¹ :=
    inv_nonneg.mpr (le_of_lt h_one_sub_pos)
  have h_inv_prod : (1 - Real.exp (-Real.pi * u)) * (1 - Real.exp (-Real.pi * u))⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt h_one_sub_pos)
  have h_inv_le : (1 - Real.exp (-Real.pi * u))⁻¹ ≤ 4 / 3 := by
    nlinarith
  have h_decomp := tsum_int_exp_neg_pi_mul_sq_eq_one_add_two_mul hu
  have h_tail_nonneg : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * u * ((k : ℝ) + 1) ^ 2) :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  have h_tail_le := (tsum_nat_exp_neg_pi_mul_succ_sq_bound hu).2
  refine ⟨h_exp_quarter, ?_, ?_⟩
  · linarith
  · nlinarith

private theorem two_dim_theta_cusp_bounds {D : ℕ} (hD1 : 1 ≤ D) {t : ℝ} (ht1 : 1 ≤ t) :
    1 ≤ (∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) *
        (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) ∧
      (∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) *
          (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) - 1 ≤
        8 * Real.exp (-Real.pi * t) := by
  have hD_one : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hD1
  have hDt1 : 1 ≤ (D : ℝ) * t := by
    nlinarith
  have hy_lhs :
      (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) =
        ∑' y : ℤ, Real.exp (-Real.pi * ((D : ℝ) * t) * (y : ℝ) ^ 2) := by
    refine tsum_congr fun y => ?_
    congr 1
    ring
  rw [hy_lhs]
  have ht_bd := one_dim_theta_cusp_bounds ht1
  have hDt_bd := one_dim_theta_cusp_bounds hDt1
  have hE_quarter : Real.exp (-Real.pi * t) ≤ 1 / 4 := ht_bd.1
  have hA_ge : 1 ≤ ∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2) := ht_bd.2.1
  have hA_le :
      (∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) - 1 ≤
        (8 / 3 : ℝ) * Real.exp (-Real.pi * t) := ht_bd.2.2
  have hB_ge : 1 ≤ ∑' y : ℤ, Real.exp (-Real.pi * ((D : ℝ) * t) * (y : ℝ) ^ 2) := hDt_bd.2.1
  have hB_le_Dt :
      (∑' y : ℤ, Real.exp (-Real.pi * ((D : ℝ) * t) * (y : ℝ) ^ 2)) - 1 ≤
        (8 / 3 : ℝ) * Real.exp (-Real.pi * ((D : ℝ) * t)) := hDt_bd.2.2
  have ht_le_Dt : t ≤ (D : ℝ) * t := by
    nlinarith
  have h_exp_mono : Real.exp (-Real.pi * ((D : ℝ) * t)) ≤ Real.exp (-Real.pi * t) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hB_le :
      (∑' y : ℤ, Real.exp (-Real.pi * ((D : ℝ) * t) * (y : ℝ) ^ 2)) - 1 ≤
        (8 / 3 : ℝ) * Real.exp (-Real.pi * t) := by
    linarith
  have hB_num :
      (∑' y : ℤ, Real.exp (-Real.pi * ((D : ℝ) * t) * (y : ℝ) ^ 2)) - 1 ≤ 2 / 3 := by
    linarith
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Binary norm-form theta series 2D Poisson functional equation and cusp exponential tail
bounds. -/
theorem binary_theta_poisson_and_cusp_bounds
    {D : ℕ} (hD1 : 1 ≤ D) {t : ℝ} (ht : 0 < t) :
    ((∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) *
        (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) =
      (t * Real.sqrt (D : ℝ))⁻¹ *
        ((∑' x : ℤ, Real.exp (-Real.pi * (1 / ((D : ℝ) * t)) * (x : ℝ) ^ 2)) *
          (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * (1 / ((D : ℝ) * t)) * (y : ℝ) ^ 2)))) ∧
    (1 ≤ t →
      1 ≤ (∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) *
          (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) ∧
        (∑' x : ℤ, Real.exp (-Real.pi * t * (x : ℝ) ^ 2)) *
            (∑' y : ℤ, Real.exp (-Real.pi * (D : ℝ) * t * (y : ℝ) ^ 2)) - 1 ≤
          8 * Real.exp (-Real.pi * t)) := by
  exact ⟨theta_two_dim_poisson hD1 ht, fun ht1 => two_dim_theta_cusp_bounds hD1 ht1⟩

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ThetaPoissonLaw
