module

public import PaperLib.Analysis.CompressibleNavierStokes.EulerianTools

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pointwise Energy/Entropy Inequalities and Slab Velocity Time-Derivative Bounds

This module proves the pointwise basic relative energy and Bresch–Desjardins (BD) entropy
dissipation inequalities with Eulerian end-state profiles, together with slab `L^2` bounds for
`∂_t u` and `∂_t ∂_x u` and the closed-support boundary lemma for `transitionProfile`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section PointwiseEnergyBounds

/-- Pointwise energy-dissipation inequality for the basic relative energy density with Eulerian
end-state profiles `(V, U)`. -/
theorem basic_energy_pointwise
    {γ α v_star v_max M_U M_U' M_V' v u ux V U vp up Q : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ)
    (hvs : 0 < v_star) (hv : 0 < v) (hV_lo : v_star ≤ V) (hV_hi : V ≤ v_max)
    (hU_bd : |U| ≤ M_U) (hup_bd : |up| ≤ M_U') (hvp_bd : |vp| ≤ M_V')
    (hQ_nn : 0 ≤ Q)
    (hpowQ : v ^ (1 - γ) ≤ 2 * (γ - 1) * Q + ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ) * v) :
    let K_θ : ℝ := ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ)
    let C_0 : ℝ := K_θ + 1
    let e₁ : ℝ := (1 / 2) * (u - U) ^ 2 + Q
    let g : ℝ := up ^ 2 + vp ^ 2 + |up| + |vp|
    let A₁ : ℝ := 2 * M_U' + 2 +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + (1 / 2) * γ * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V')
    let B₁ : ℝ := (1 / 2) * M_U ^ 2 * C_0 + (1 / 2) * γ * C_0 + v_star ^ (-γ) + K_θ +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 +
      γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0);
    -(u - U) * (up * u) - γ * V ^ (-γ - 1) * (v - V) * (vp * u) -
        γ * v ^ (-α - 1) * ux ^ 2 + γ * v ^ (-α - 1) * (up * v) * ux +
        (up * v) * (V ^ (-γ) - v ^ (-γ)) + γ * V ^ (-γ - 1) * (u - U) * (vp * v) ≤
      -(1 / 2) * γ * v ^ (-α - 1) * ux ^ 2 + A₁ * e₁ + B₁ * (g * v) := by
  intro K_θ C_0 e₁ g A₁ B₁
  have hV_pos : 0 < V := lt_of_lt_of_le hvs hV_lo
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  have hMU_nn : 0 ≤ M_U := (abs_nonneg U).trans hU_bd
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg up).trans hup_bd
  have hMV'_nn : 0 ≤ M_V' := (abs_nonneg vp).trans hvp_bd
  have hvmax_pos : 0 < v_max := lt_of_lt_of_le hV_pos hV_hi
  have hKθ_nn : 0 ≤ K_θ := by positivity
  have hC0_nn : 0 ≤ C_0 := by linarith
  have h1_le : (1 : ℝ) ≤ 2 * (γ - 1) * Q + C_0 * v := by
    have h := rpow_le_rpow_one_sub_add_self (γ := γ) (p := 0) hv (by linarith) (by norm_num)
    rw [Real.rpow_zero] at h
    dsimp only [C_0]; linarith
  have h1a_le : v ^ (1 - α) ≤ 2 * (γ - 1) * Q + C_0 * v := by
    have h := rpow_le_rpow_one_sub_add_self (γ := γ) (p := 1 - α) hv (by linarith) (by linarith)
    dsimp only [C_0]; linarith
  have htermA : -(u - U) * (up * (u - U)) ≤ M_U' * (u - U) ^ 2 := by
    have h1 : -(u - U) * (up * (u - U)) = (-up) * (u - U) ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs up).trans hup_bd) (sq_nonneg _)
  have htermB : -(u - U) * (up * U) ≤
      (1 / 2) * (u - U) ^ 2 + (1 / 2) * M_U ^ 2 * up ^ 2 := by
    have h1 : -(u - U) * (up * U) ≤ (1 / 2) * (u - U) ^ 2 + (1 / 2) * (up * U) ^ 2 := by
      have hr : (1 / 2) * (u - U) ^ 2 + (1 / 2) * (up * U) ^ 2 - (-(u - U) * (up * U)) =
          (1 / 2) * ((u - U) + up * U) ^ 2 := by ring
      linarith [sq_nonneg ((u - U) + up * U)]
    have hU2 : U ^ 2 ≤ M_U ^ 2 := by
      rw [← sq_abs U]; exact pow_le_pow_left₀ (abs_nonneg _) hU_bd 2
    have h2 : (up * U) ^ 2 ≤ M_U ^ 2 * up ^ 2 := by
      calc (up * U) ^ 2 = U ^ 2 * up ^ 2 := by ring
        _ ≤ M_U ^ 2 * up ^ 2 := mul_le_mul_of_nonneg_right hU2 (sq_nonneg _)
    linarith
  have hup2_le : up ^ 2 ≤ 2 * (γ - 1) * M_U' ^ 2 * Q + C_0 * (up ^ 2 * v) := by
    have hm := mul_le_mul_of_nonneg_left h1_le (sq_nonneg up)
    have hup2 : up ^ 2 ≤ M_U' ^ 2 := by
      rw [← sq_abs up]; exact pow_le_pow_left₀ (abs_nonneg _) hup_bd 2
    have hq := mul_le_mul_of_nonneg_right hup2 (show 0 ≤ 2 * (γ - 1) * Q by positivity)
    linarith
  have htermC : γ * v ^ (-α - 1) * (up * v) * ux ≤
      (1 / 2) * γ * v ^ (-α - 1) * ux ^ 2 + (1 / 2) * γ * v ^ (1 - α) * up ^ 2 := by
    have hpow1 : v ^ (-α - 1) * v ^ (1 - α) = (v ^ (-α)) ^ 2 := by
      rw [sq, ← Real.rpow_add hv, ← Real.rpow_add hv]; congr 1; ring
    have hpow2 : v ^ (-α - 1) * v = v ^ (-α) := by
      rw [← Real.rpow_add_one hv.ne']; congr 1; ring
    have hsq : 0 ≤ (1 / 2) * γ * (v ^ ((-α - 1) / 2) * ux - v ^ ((1 - α) / 2) * up) ^ 2 := by
      positivity
    have hexp : (1 / 2) * γ * (v ^ ((-α - 1) / 2) * ux - v ^ ((1 - α) / 2) * up) ^ 2 =
        (1 / 2) * γ * v ^ (-α - 1) * ux ^ 2 + (1 / 2) * γ * v ^ (1 - α) * up ^ 2 -
          γ * v ^ (-α - 1) * (up * v) * ux := by
      have ha : (v ^ ((-α - 1) / 2)) ^ 2 = v ^ (-α - 1) := by
        rw [sq, ← Real.rpow_add hv]; congr 1; ring
      have hb : (v ^ ((1 - α) / 2)) ^ 2 = v ^ (1 - α) := by
        rw [sq, ← Real.rpow_add hv]; congr 1; ring
      have hab : v ^ ((-α - 1) / 2) * v ^ ((1 - α) / 2) = v ^ (-α - 1) * v := by
        rw [← Real.rpow_add hv, hpow2]; congr 1; ring
      calc (1 / 2) * γ * (v ^ ((-α - 1) / 2) * ux - v ^ ((1 - α) / 2) * up) ^ 2
        _ = (1 / 2) * γ * ((v ^ ((-α - 1) / 2)) ^ 2 * ux ^ 2 +
            (v ^ ((1 - α) / 2)) ^ 2 * up ^ 2 -
            2 * (v ^ ((-α - 1) / 2) * v ^ ((1 - α) / 2)) * up * ux) := by ring
        _ = (1 / 2) * γ * (v ^ (-α - 1) * ux ^ 2 + v ^ (1 - α) * up ^ 2 -
            2 * (v ^ (-α - 1) * v) * up * ux) := by rw [ha, hb, hab]
        _ = (1 / 2) * γ * v ^ (-α - 1) * ux ^ 2 + (1 / 2) * γ * v ^ (1 - α) * up ^ 2 -
            γ * v ^ (-α - 1) * (up * v) * ux := by ring
    linarith
  have htermC2 : (1 / 2) * γ * v ^ (1 - α) * up ^ 2 ≤
      (1 / 2) * γ * (2 * (γ - 1) * M_U' ^ 2 * Q + C_0 * (up ^ 2 * v)) := by
    have hm := mul_le_mul_of_nonneg_right h1a_le (sq_nonneg up)
    have hup2 : up ^ 2 ≤ M_U' ^ 2 := by
      rw [← sq_abs up]; exact pow_le_pow_left₀ (abs_nonneg _) hup_bd 2
    have hq := mul_le_mul_of_nonneg_right hup2 (show 0 ≤ 2 * (γ - 1) * Q by positivity)
    have h1 : v ^ (1 - α) * up ^ 2 ≤ 2 * (γ - 1) * M_U' ^ 2 * Q + C_0 * (up ^ 2 * v) := by
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 2) * γ by positivity)
    linarith
  have htermD : (up * v) * (V ^ (-γ) - v ^ (-γ)) ≤
      2 * (γ - 1) * M_U' * Q + (v_star ^ (-γ) + K_θ) * (|up| * v) := by
    have hvpow : v * v ^ (-γ) = v ^ (1 - γ) := by
      rw [mul_comm, ← Real.rpow_add_one hv.ne']; congr 1; ring
    have heq : (up * v) * (V ^ (-γ) - v ^ (-γ)) = up * V ^ (-γ) * v - up * v ^ (1 - γ) := by
      calc (up * v) * (V ^ (-γ) - v ^ (-γ))
        _ = up * V ^ (-γ) * v - up * (v * v ^ (-γ)) := by ring
        _ = up * V ^ (-γ) * v - up * v ^ (1 - γ) := by rw [hvpow]
    have hVpow : V ^ (-γ) ≤ v_star ^ (-γ) := Real.rpow_le_rpow_of_nonpos hvs hV_lo (by linarith)
    have hd1 : up * V ^ (-γ) * v ≤ v_star ^ (-γ) * (|up| * v) := by
      calc up * V ^ (-γ) * v ≤ |up| * V ^ (-γ) * v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self up) (by positivity))
              hv.le
        _ ≤ |up| * v_star ^ (-γ) * v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVpow (abs_nonneg _)) hv.le
        _ = v_star ^ (-γ) * (|up| * v) := by ring
    have hd2 : -up * v ^ (1 - γ) ≤ 2 * (γ - 1) * M_U' * Q + K_θ * (|up| * v) := by
      calc -up * v ^ (1 - γ) ≤ |up| * v ^ (1 - γ) :=
            mul_le_mul_of_nonneg_right (neg_le_abs up) (by positivity)
        _ ≤ |up| * (2 * (γ - 1) * Q + K_θ * v) :=
            mul_le_mul_of_nonneg_left hpowQ (abs_nonneg _)
        _ = |up| * (2 * (γ - 1) * Q) + K_θ * (|up| * v) := by ring
        _ ≤ M_U' * (2 * (γ - 1) * Q) + K_θ * (|up| * v) := by
            linarith [mul_le_mul_of_nonneg_right hup_bd (show 0 ≤ 2 * (γ - 1) * Q by positivity)]
        _ = 2 * (γ - 1) * M_U' * Q + K_θ * (|up| * v) := by ring
    linarith
  have htermE_id : -γ * V ^ (-γ - 1) * (v - V) * (vp * u) +
      γ * V ^ (-γ - 1) * (u - U) * (vp * v) =
      γ * V ^ (-γ) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V) := by
    have hVpow : V ^ (-γ - 1) * V = V ^ (-γ) := by
      rw [← Real.rpow_add_one hV_pos.ne']; congr 1; ring
    calc -γ * V ^ (-γ - 1) * (v - V) * (vp * u) + γ * V ^ (-γ - 1) * (u - U) * (vp * v)
      _ = γ * (V ^ (-γ - 1) * V) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V) := by ring
      _ = γ * V ^ (-γ) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V) := by rw [hVpow]
  have hvp2_le : vp ^ 2 ≤ 2 * (γ - 1) * M_V' ^ 2 * Q + C_0 * (vp ^ 2 * v) := by
    have hm := mul_le_mul_of_nonneg_left h1_le (sq_nonneg vp)
    have hvp2 : vp ^ 2 ≤ M_V' ^ 2 := by
      rw [← sq_abs vp]; exact pow_le_pow_left₀ (abs_nonneg _) hvp_bd 2
    have hq := mul_le_mul_of_nonneg_right hvp2 (show 0 ≤ 2 * (γ - 1) * Q by positivity)
    linarith
  have htermE1 : γ * V ^ (-γ) * vp * (u - U) ≤
      (1 / 2) * (u - U) ^ 2 + (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * vp ^ 2 := by
    have h1 : γ * V ^ (-γ) * vp * (u - U) ≤
        (1 / 2) * (u - U) ^ 2 + (1 / 2) * (γ * V ^ (-γ) * vp) ^ 2 := by
      have hr : (1 / 2) * (u - U) ^ 2 + (1 / 2) * (γ * V ^ (-γ) * vp) ^ 2 -
          γ * V ^ (-γ) * vp * (u - U) = (1 / 2) * ((u - U) - γ * V ^ (-γ) * vp) ^ 2 := by ring
      linarith [sq_nonneg ((u - U) - γ * V ^ (-γ) * vp)]
    have hVpow : V ^ (-γ) ≤ v_star ^ (-γ) := Real.rpow_le_rpow_of_nonpos hvs hV_lo (by linarith)
    have hVpow2 : (V ^ (-γ)) ^ 2 ≤ v_star ^ (-2 * γ) := by
      have hsq1 : (V ^ (-γ)) ^ 2 ≤ (v_star ^ (-γ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hVpow 2
      have hsq2 : (v_star ^ (-γ)) ^ 2 = v_star ^ (-2 * γ) := by
        rw [sq, ← Real.rpow_add hvs]; congr 1; ring
      linarith
    have h2 : (γ * V ^ (-γ) * vp) ^ 2 ≤ γ ^ 2 * v_star ^ (-2 * γ) * vp ^ 2 := by
      calc (γ * V ^ (-γ) * vp) ^ 2 = γ ^ 2 * (V ^ (-γ)) ^ 2 * vp ^ 2 := by ring
        _ ≤ γ ^ 2 * v_star ^ (-2 * γ) * vp ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVpow2 (by positivity))
              (sq_nonneg _)
    linarith
  have htermE2 : -γ * V ^ (-γ - 1) * U * vp * (v - V) ≤
      γ * v_star ^ (-γ - 1) * M_U *
        (2 * (γ - 1) * v_max * M_V' * Q + (1 + v_max * C_0) * (|vp| * v)) := by
    have habs_vV : |v - V| ≤ v + v_max := by
      calc |v - V| ≤ |v| + |V| := abs_sub v V
        _ = v + V := by rw [abs_of_pos hv, abs_of_pos hV_pos]
        _ ≤ v + v_max := by linarith
    have hVpow : V ^ (-γ - 1) ≤ v_star ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hvs hV_lo (by linarith)
    have h1 : -γ * V ^ (-γ - 1) * U * vp * (v - V) ≤
        γ * v_star ^ (-γ - 1) * M_U * |vp| * (v + v_max) := by
      calc -γ * V ^ (-γ - 1) * U * vp * (v - V)
        _ ≤ |-γ * V ^ (-γ - 1) * U * vp * (v - V)| := le_abs_self _
        _ = γ * V ^ (-γ - 1) * |U| * |vp| * |v - V| := by
            simp only [abs_mul, abs_neg, abs_of_pos hγ_pos,
              abs_of_pos (Real.rpow_pos_of_pos hV_pos _)]
        _ ≤ γ * v_star ^ (-γ - 1) * M_U * |vp| * (v + v_max) := by
            have hm1 : γ * V ^ (-γ - 1) ≤ γ * v_star ^ (-γ - 1) :=
              mul_le_mul_of_nonneg_left hVpow hγ_pos.le
            have hm2 : γ * V ^ (-γ - 1) * |U| ≤ γ * v_star ^ (-γ - 1) * M_U :=
              mul_le_mul hm1 hU_bd (abs_nonneg _) (by positivity)
            have hm3 : γ * V ^ (-γ - 1) * |U| * |vp| ≤ γ * v_star ^ (-γ - 1) * M_U * |vp| :=
              mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)
            exact mul_le_mul hm3 habs_vV (abs_nonneg _) (by positivity)
    have h2 : |vp| * (v + v_max) ≤
        2 * (γ - 1) * v_max * M_V' * Q + (1 + v_max * C_0) * (|vp| * v) := by
      have hm := mul_le_mul_of_nonneg_left h1_le hvmax_pos.le
      have hvv : v + v_max ≤ 2 * (γ - 1) * v_max * Q + (1 + v_max * C_0) * v := by linarith
      have hm2 := mul_le_mul_of_nonneg_left hvv (abs_nonneg vp)
      have hq := mul_le_mul_of_nonneg_right hvp_bd (show 0 ≤ 2 * (γ - 1) * v_max * Q by positivity)
      linarith
    have hm3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ * v_star ^ (-γ - 1) * M_U by positivity)
    linarith
  have hup_g : up ^ 2 * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg vp, abs_nonneg up, abs_nonneg vp]
  have hvp_g : vp ^ 2 * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg up, abs_nonneg up, abs_nonneg vp]
  have haup_g : |up| * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg up, sq_nonneg vp, abs_nonneg vp]
  have havp_g : |vp| * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg up, sq_nonneg vp, abs_nonneg up]
  have hB1_mul : (1 / 2) * M_U ^ 2 * C_0 * (up ^ 2 * v) +
      (1 / 2) * γ * C_0 * (up ^ 2 * v) +
      (v_star ^ (-γ) + K_θ) * (|up| * v) +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 * (vp ^ 2 * v) +
      γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0) * (|vp| * v) ≤ B₁ * (g * v) := by
    have m1 := mul_le_mul_of_nonneg_left hup_g (show 0 ≤ (1 / 2) * M_U ^ 2 * C_0 by positivity)
    have m2 := mul_le_mul_of_nonneg_left hup_g (show 0 ≤ (1 / 2) * γ * C_0 by positivity)
    have m3 := mul_le_mul_of_nonneg_left haup_g (show 0 ≤ v_star ^ (-γ) + K_θ by positivity)
    have m4 := mul_le_mul_of_nonneg_left hvp_g
      (show 0 ≤ (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 by positivity)
    have m5 := mul_le_mul_of_nonneg_left havp_g
      (show 0 ≤ γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0) by positivity)
    dsimp only [B₁]; linarith
  have hB_comb : -(u - U) * (up * U) ≤ (1 / 2) * (u - U) ^ 2 +
      (1 / 2) * M_U ^ 2 * (2 * (γ - 1) * M_U' ^ 2 * Q + C_0 * (up ^ 2 * v)) := by
    have hm := mul_le_mul_of_nonneg_left hup2_le (show 0 ≤ (1 / 2) * M_U ^ 2 by positivity)
    linarith
  have hE1_comb : γ * V ^ (-γ) * vp * (u - U) ≤ (1 / 2) * (u - U) ^ 2 +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * (2 * (γ - 1) * M_V' ^ 2 * Q + C_0 * (vp ^ 2 * v)) := by
    have hm := mul_le_mul_of_nonneg_left hvp2_le
      (show 0 ≤ (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) by positivity)
    linarith
  have hsplit_uU : -(u - U) * (up * u) = -(u - U) * (up * (u - U)) + -(u - U) * (up * U) := by
    ring
  have hA_extra : 0 ≤ (2 * M_U' + 2) * Q +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + (1 / 2) * γ * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V') * ((1 / 2) * (u - U) ^ 2) := by positivity
  have hlhs_alg : -(u - U) * (up * u) - γ * V ^ (-γ - 1) * (v - V) * (vp * u) -
      γ * v ^ (-α - 1) * ux ^ 2 + γ * v ^ (-α - 1) * (up * v) * ux +
      (up * v) * (V ^ (-γ) - v ^ (-γ)) + γ * V ^ (-γ - 1) * (u - U) * (vp * v) =
      -(u - U) * (up * (u - U)) + (-(u - U) * (up * U)) - γ * v ^ (-α - 1) * ux ^ 2 +
      γ * v ^ (-α - 1) * (up * v) * ux + (up * v) * (V ^ (-γ) - v ^ (-γ)) +
      (γ * V ^ (-γ) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V)) := by
    rw [hsplit_uU, ← htermE_id]; ring
  have hrhs_alg : A₁ * e₁ = (M_U' + 1) * (u - U) ^ 2 +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + (1 / 2) * γ * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V') * Q +
      ((2 * M_U' + 2) * Q +
        2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + (1 / 2) * γ * M_U' ^ 2 + M_U' +
          (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
          γ * v_star ^ (-γ - 1) * M_U * v_max * M_V') * ((1 / 2) * (u - U) ^ 2)) := by
    dsimp only [A₁, e₁]; ring
  linarith

/-- Pointwise entropy-dissipation inequality for the Bresch–Desjardins relative entropy density
with Eulerian end-state profiles `(V, U)`. -/
theorem bd_entropy_pointwise
    {γ α v_star v_max M_U M_U' M_V' v u h vx V U vp up Q : ℝ}
    (hγ : 1 < γ) (hvs : 0 < v_star) (hv : 0 < v) (hV_lo : v_star ≤ V) (hV_hi : V ≤ v_max)
    (hU_bd : |U| ≤ M_U) (hup_bd : |up| ≤ M_U') (hvp_bd : |vp| ≤ M_V')
    (hQ_nn : 0 ≤ Q)
    (hpowQ : v ^ (1 - γ) ≤ 2 * (γ - 1) * Q + ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ) * v) :
    let K_θ : ℝ := ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ)
    let C_0 : ℝ := K_θ + 1
    let e₁ : ℝ := (1 / 2) * (u - U) ^ 2 + Q
    let e_bd : ℝ := (1 / 2) * (h - U) ^ 2 + Q
    let g : ℝ := up ^ 2 + vp ^ 2 + |up| + |vp|
    let A₂ : ℝ := M_U' + 1 +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V')
    let C_e1 : ℝ := M_U' + 1
    let B₂ : ℝ := (1 / 2) * M_U ^ 2 * C_0 + v_star ^ (-γ) + K_θ +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 +
      γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0);
    -γ ^ 2 * v ^ (-γ - α - 2) * vx ^ 2 - (h - U) * (up * u) -
        γ * V ^ (-γ - 1) * (v - V) * (vp * u) +
        (up * v) * (V ^ (-γ) - v ^ (-γ)) + γ * V ^ (-γ - 1) * (u - U) * (vp * v) ≤
      -γ ^ 2 * v ^ (-γ - α - 2) * vx ^ 2 + A₂ * e_bd + C_e1 * e₁ + B₂ * (g * v) := by
  intro K_θ C_0 e₁ e_bd g A₂ C_e1 B₂
  have hV_pos : 0 < V := lt_of_lt_of_le hvs hV_lo
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  have hMU_nn : 0 ≤ M_U := (abs_nonneg U).trans hU_bd
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg up).trans hup_bd
  have hMV'_nn : 0 ≤ M_V' := (abs_nonneg vp).trans hvp_bd
  have hvmax_pos : 0 < v_max := lt_of_lt_of_le hV_pos hV_hi
  have hKθ_nn : 0 ≤ K_θ := by positivity
  have hC0_nn : 0 ≤ C_0 := by linarith
  have h1_le : (1 : ℝ) ≤ 2 * (γ - 1) * Q + C_0 * v := by
    have h := rpow_le_rpow_one_sub_add_self (γ := γ) (p := 0) hv (by linarith) (by norm_num)
    rw [Real.rpow_zero] at h
    dsimp only [C_0]; linarith
  have hup2_le : up ^ 2 ≤ 2 * (γ - 1) * M_U' ^ 2 * Q + C_0 * (up ^ 2 * v) := by
    have hm := mul_le_mul_of_nonneg_left h1_le (sq_nonneg up)
    have hup2 : up ^ 2 ≤ M_U' ^ 2 := by
      rw [← sq_abs up]; exact pow_le_pow_left₀ (abs_nonneg _) hup_bd 2
    have hq := mul_le_mul_of_nonneg_right hup2 (show 0 ≤ 2 * (γ - 1) * Q by positivity)
    linarith
  have hvp2_le : vp ^ 2 ≤ 2 * (γ - 1) * M_V' ^ 2 * Q + C_0 * (vp ^ 2 * v) := by
    have hm := mul_le_mul_of_nonneg_left h1_le (sq_nonneg vp)
    have hvp2 : vp ^ 2 ≤ M_V' ^ 2 := by
      rw [← sq_abs vp]; exact pow_le_pow_left₀ (abs_nonneg _) hvp_bd 2
    have hq := mul_le_mul_of_nonneg_right hvp2 (show 0 ≤ 2 * (γ - 1) * Q by positivity)
    linarith
  have htermA : -(h - U) * (up * (u - U)) ≤
      (1 / 2) * M_U' * (h - U) ^ 2 + (1 / 2) * M_U' * (u - U) ^ 2 := by
    have h1 : -(h - U) * (up * (u - U)) ≤ |up| * |(h - U) * (u - U)| := by
      calc -(h - U) * (up * (u - U)) ≤ |-(h - U) * (up * (u - U))| := le_abs_self _
        _ = |up| * |(h - U) * (u - U)| := by simp only [abs_mul, abs_neg]; ring
    have h2 : |(h - U) * (u - U)| ≤ (1 / 2) * (h - U) ^ 2 + (1 / 2) * (u - U) ^ 2 := by
      rw [abs_mul]
      have hr : (1 / 2) * |h - U| ^ 2 + (1 / 2) * |u - U| ^ 2 - |h - U| * |u - U| =
          (1 / 2) * (|h - U| - |u - U|) ^ 2 := by ring
      rw [sq_abs, sq_abs] at hr
      linarith [sq_nonneg (|h - U| - |u - U|)]
    have h3 := mul_le_mul hup_bd h2 (abs_nonneg _) hMU'_nn
    linarith
  have htermB : -(h - U) * (up * U) ≤ (1 / 2) * (h - U) ^ 2 +
      (1 / 2) * M_U ^ 2 * (2 * (γ - 1) * M_U' ^ 2 * Q + C_0 * (up ^ 2 * v)) := by
    have h1 : -(h - U) * (up * U) ≤ (1 / 2) * (h - U) ^ 2 + (1 / 2) * (up * U) ^ 2 := by
      have hr : (1 / 2) * (h - U) ^ 2 + (1 / 2) * (up * U) ^ 2 - (-(h - U) * (up * U)) =
          (1 / 2) * ((h - U) + up * U) ^ 2 := by ring
      linarith [sq_nonneg ((h - U) + up * U)]
    have hU2 : U ^ 2 ≤ M_U ^ 2 := by
      rw [← sq_abs U]; exact pow_le_pow_left₀ (abs_nonneg _) hU_bd 2
    have h2 : (up * U) ^ 2 ≤ M_U ^ 2 * up ^ 2 := by
      calc (up * U) ^ 2 = U ^ 2 * up ^ 2 := by ring
        _ ≤ M_U ^ 2 * up ^ 2 := mul_le_mul_of_nonneg_right hU2 (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hup2_le (show 0 ≤ (1 / 2) * M_U ^ 2 by positivity)
    linarith
  have htermD : (up * v) * (V ^ (-γ) - v ^ (-γ)) ≤
      2 * (γ - 1) * M_U' * Q + (v_star ^ (-γ) + K_θ) * (|up| * v) := by
    have hvpow : v * v ^ (-γ) = v ^ (1 - γ) := by
      rw [mul_comm, ← Real.rpow_add_one hv.ne']; congr 1; ring
    have heq : (up * v) * (V ^ (-γ) - v ^ (-γ)) = up * V ^ (-γ) * v - up * v ^ (1 - γ) := by
      calc (up * v) * (V ^ (-γ) - v ^ (-γ))
        _ = up * V ^ (-γ) * v - up * (v * v ^ (-γ)) := by ring
        _ = up * V ^ (-γ) * v - up * v ^ (1 - γ) := by rw [hvpow]
    have hVpow : V ^ (-γ) ≤ v_star ^ (-γ) := Real.rpow_le_rpow_of_nonpos hvs hV_lo (by linarith)
    have hd1 : up * V ^ (-γ) * v ≤ v_star ^ (-γ) * (|up| * v) := by
      calc up * V ^ (-γ) * v ≤ |up| * V ^ (-γ) * v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self up) (by positivity))
              hv.le
        _ ≤ |up| * v_star ^ (-γ) * v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVpow (abs_nonneg _)) hv.le
        _ = v_star ^ (-γ) * (|up| * v) := by ring
    have hd2 : -up * v ^ (1 - γ) ≤ 2 * (γ - 1) * M_U' * Q + K_θ * (|up| * v) := by
      calc -up * v ^ (1 - γ) ≤ |up| * v ^ (1 - γ) :=
            mul_le_mul_of_nonneg_right (neg_le_abs up) (by positivity)
        _ ≤ |up| * (2 * (γ - 1) * Q + K_θ * v) :=
            mul_le_mul_of_nonneg_left hpowQ (abs_nonneg _)
        _ = |up| * (2 * (γ - 1) * Q) + K_θ * (|up| * v) := by ring
        _ ≤ M_U' * (2 * (γ - 1) * Q) + K_θ * (|up| * v) := by
            linarith [mul_le_mul_of_nonneg_right hup_bd (show 0 ≤ 2 * (γ - 1) * Q by positivity)]
        _ = 2 * (γ - 1) * M_U' * Q + K_θ * (|up| * v) := by ring
    linarith
  have htermE_id : -γ * V ^ (-γ - 1) * (v - V) * (vp * u) +
      γ * V ^ (-γ - 1) * (u - U) * (vp * v) =
      γ * V ^ (-γ) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V) := by
    have hVpow : V ^ (-γ - 1) * V = V ^ (-γ) := by
      rw [← Real.rpow_add_one hV_pos.ne']; congr 1; ring
    calc -γ * V ^ (-γ - 1) * (v - V) * (vp * u) + γ * V ^ (-γ - 1) * (u - U) * (vp * v)
      _ = γ * (V ^ (-γ - 1) * V) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V) := by ring
      _ = γ * V ^ (-γ) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V) := by rw [hVpow]
  have htermE1 : γ * V ^ (-γ) * vp * (u - U) ≤ (1 / 2) * (u - U) ^ 2 +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * (2 * (γ - 1) * M_V' ^ 2 * Q + C_0 * (vp ^ 2 * v)) := by
    have h1 : γ * V ^ (-γ) * vp * (u - U) ≤
        (1 / 2) * (u - U) ^ 2 + (1 / 2) * (γ * V ^ (-γ) * vp) ^ 2 := by
      have hr : (1 / 2) * (u - U) ^ 2 + (1 / 2) * (γ * V ^ (-γ) * vp) ^ 2 -
          γ * V ^ (-γ) * vp * (u - U) = (1 / 2) * ((u - U) - γ * V ^ (-γ) * vp) ^ 2 := by ring
      linarith [sq_nonneg ((u - U) - γ * V ^ (-γ) * vp)]
    have hVpow : V ^ (-γ) ≤ v_star ^ (-γ) := Real.rpow_le_rpow_of_nonpos hvs hV_lo (by linarith)
    have hVpow2 : (V ^ (-γ)) ^ 2 ≤ v_star ^ (-2 * γ) := by
      have hsq1 : (V ^ (-γ)) ^ 2 ≤ (v_star ^ (-γ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hVpow 2
      have hsq2 : (v_star ^ (-γ)) ^ 2 = v_star ^ (-2 * γ) := by
        rw [sq, ← Real.rpow_add hvs]; congr 1; ring
      linarith
    have h2 : (γ * V ^ (-γ) * vp) ^ 2 ≤ γ ^ 2 * v_star ^ (-2 * γ) * vp ^ 2 := by
      calc (γ * V ^ (-γ) * vp) ^ 2 = γ ^ 2 * (V ^ (-γ)) ^ 2 * vp ^ 2 := by ring
        _ ≤ γ ^ 2 * v_star ^ (-2 * γ) * vp ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVpow2 (by positivity))
              (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hvp2_le
      (show 0 ≤ (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) by positivity)
    linarith
  have htermE2 : -γ * V ^ (-γ - 1) * U * vp * (v - V) ≤
      γ * v_star ^ (-γ - 1) * M_U *
        (2 * (γ - 1) * v_max * M_V' * Q + (1 + v_max * C_0) * (|vp| * v)) := by
    have habs_vV : |v - V| ≤ v + v_max := by
      calc |v - V| ≤ |v| + |V| := abs_sub v V
        _ = v + V := by rw [abs_of_pos hv, abs_of_pos hV_pos]
        _ ≤ v + v_max := by linarith
    have hVpow : V ^ (-γ - 1) ≤ v_star ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hvs hV_lo (by linarith)
    have h1 : -γ * V ^ (-γ - 1) * U * vp * (v - V) ≤
        γ * v_star ^ (-γ - 1) * M_U * |vp| * (v + v_max) := by
      calc -γ * V ^ (-γ - 1) * U * vp * (v - V)
        _ ≤ |-γ * V ^ (-γ - 1) * U * vp * (v - V)| := le_abs_self _
        _ = γ * V ^ (-γ - 1) * |U| * |vp| * |v - V| := by
            simp only [abs_mul, abs_neg, abs_of_pos hγ_pos,
              abs_of_pos (Real.rpow_pos_of_pos hV_pos _)]
        _ ≤ γ * v_star ^ (-γ - 1) * M_U * |vp| * (v + v_max) := by
            have hm1 : γ * V ^ (-γ - 1) ≤ γ * v_star ^ (-γ - 1) :=
              mul_le_mul_of_nonneg_left hVpow hγ_pos.le
            have hm2 : γ * V ^ (-γ - 1) * |U| ≤ γ * v_star ^ (-γ - 1) * M_U :=
              mul_le_mul hm1 hU_bd (abs_nonneg _) (by positivity)
            have hm3 : γ * V ^ (-γ - 1) * |U| * |vp| ≤ γ * v_star ^ (-γ - 1) * M_U * |vp| :=
              mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)
            exact mul_le_mul hm3 habs_vV (abs_nonneg _) (by positivity)
    have h2 : |vp| * (v + v_max) ≤
        2 * (γ - 1) * v_max * M_V' * Q + (1 + v_max * C_0) * (|vp| * v) := by
      have hm := mul_le_mul_of_nonneg_left h1_le hvmax_pos.le
      have hvv : v + v_max ≤ 2 * (γ - 1) * v_max * Q + (1 + v_max * C_0) * v := by linarith
      have hm2 := mul_le_mul_of_nonneg_left hvv (abs_nonneg vp)
      have hq := mul_le_mul_of_nonneg_right hvp_bd (show 0 ≤ 2 * (γ - 1) * v_max * Q by positivity)
      linarith
    have hm3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ * v_star ^ (-γ - 1) * M_U by positivity)
    linarith
  have hup_g : up ^ 2 * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg vp, abs_nonneg up, abs_nonneg vp]
  have hvp_g : vp ^ 2 * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg up, abs_nonneg up, abs_nonneg vp]
  have haup_g : |up| * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg up, sq_nonneg vp, abs_nonneg vp]
  have havp_g : |vp| * v ≤ g * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    dsimp only [g]; linarith [sq_nonneg up, sq_nonneg vp, abs_nonneg up]
  have hB2_mul : (1 / 2) * M_U ^ 2 * C_0 * (up ^ 2 * v) +
      (v_star ^ (-γ) + K_θ) * (|up| * v) +
      (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 * (vp ^ 2 * v) +
      γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0) * (|vp| * v) ≤ B₂ * (g * v) := by
    have m1 := mul_le_mul_of_nonneg_left hup_g (show 0 ≤ (1 / 2) * M_U ^ 2 * C_0 by positivity)
    have m3 := mul_le_mul_of_nonneg_left haup_g (show 0 ≤ v_star ^ (-γ) + K_θ by positivity)
    have m4 := mul_le_mul_of_nonneg_left hvp_g
      (show 0 ≤ (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * C_0 by positivity)
    have m5 := mul_le_mul_of_nonneg_left havp_g
      (show 0 ≤ γ * v_star ^ (-γ - 1) * M_U * (1 + v_max * C_0) by positivity)
    dsimp only [B₂]; linarith
  have hA_extra : 0 ≤ (M_U' + 1) * Q + (M_U' + 1) * Q +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V') * ((1 / 2) * (h - U) ^ 2) := by positivity
  have hlhs_alg : -γ ^ 2 * v ^ (-γ - α - 2) * vx ^ 2 - (h - U) * (up * u) -
      γ * V ^ (-γ - 1) * (v - V) * (vp * u) + (up * v) * (V ^ (-γ) - v ^ (-γ)) +
      γ * V ^ (-γ - 1) * (u - U) * (vp * v) =
      -γ ^ 2 * v ^ (-γ - α - 2) * vx ^ 2 + (-(h - U) * (up * (u - U))) + (-(h - U) * (up * U)) +
      (up * v) * (V ^ (-γ) - v ^ (-γ)) +
      (γ * V ^ (-γ) * vp * (u - U) - γ * V ^ (-γ - 1) * U * vp * (v - V)) := by
    rw [← htermE_id]; ring
  have hrhs_alg : A₂ * e_bd + C_e1 * e₁ =
      (1 / 2) * (M_U' + 1) * (h - U) ^ 2 + (1 / 2) * (M_U' + 1) * (u - U) ^ 2 +
      2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + M_U' +
        (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
        γ * v_star ^ (-γ - 1) * M_U * v_max * M_V') * Q +
      ((M_U' + 1) * Q + (M_U' + 1) * Q +
        2 * (γ - 1) * ((1 / 2) * M_U ^ 2 * M_U' ^ 2 + M_U' +
          (1 / 2) * γ ^ 2 * v_star ^ (-2 * γ) * M_V' ^ 2 +
          γ * v_star ^ (-γ - 1) * M_U * v_max * M_V') * ((1 / 2) * (h - U) ^ 2)) := by
    dsimp only [A₂, C_e1, e_bd, e₁]; ring
  linarith

end PointwiseEnergyBounds
section UniformEnergyAndBD

/-- Uniform slab `L^2` bounds for `∂_t u` and `∂_t ∂_x u` on any admissible smooth slab. -/
theorem slab_ut_and_utx_l2 {γ α v_minus u_minus v_plus u_plus T₁ c_s C_s : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hT₁ : 0 < T₁) (hc_s : 0 < c_s) {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hM : ∀ k : ℕ, ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x,
      |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M ∧ |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M)
    (hmom : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t +
        deriv (fun y ↦ polytropicPressure γ (v (t, y))) x =
      deriv (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) x)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u) :
    (∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t) 2 volume ∧
      (∫ x : ℝ, derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t ^ 2) ≤ K) ∧
    (∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t) 2 volume ∧
      (∫ x : ℝ, derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t ^ 2) ≤ K) := by
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hM 1
  obtain ⟨M₂, hM₂_nn, hM₂_bd⟩ := hM 2
  obtain ⟨K₁, hK₁_nn, hK₁_bd⟩ := hadm.2 1 le_rfl
  obtain ⟨K₂, hK₂_nn, hK₂_bd⟩ := hadm.2 2 (by norm_num)
  obtain ⟨K₃, hK₃_nn, hK₃_bd⟩ := hadm.2 3 (by norm_num)
  have hmem_of_le : ∀ {f : ℝ → ℝ} {C : ℝ} {g₁ g₂ g₃ : ℝ → ℝ},
      Continuous f → 0 ≤ C →
      MemLp g₁ 2 volume → MemLp g₂ 2 volume → MemLp g₃ 2 volume →
      (∀ x, |f x| ≤ C * (|g₁ x| + |g₂ x| + |g₃ x|)) →
      MemLp f 2 volume ∧
        (∫ x : ℝ, f x ^ 2) ≤ 3 * C ^ 2 *
          ((∫ x : ℝ, g₁ x ^ 2) + (∫ x : ℝ, g₂ x ^ 2) + (∫ x : ℝ, g₃ x ^ 2)) := by
    intro f C g₁ g₂ g₃ hf hC hg₁ hg₂ hg₃ hpt
    have hdom_l2 : MemLp (fun x ↦ C * (|g₁ x| + |g₂ x| + |g₃ x|)) 2 volume :=
      ((hg₁.norm.add hg₂.norm).add hg₃.norm).const_mul C
    have hf_l2 : MemLp f 2 volume :=
      hdom_l2.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hpt x)
    refine ⟨hf_l2, ?_⟩
    have hsq_pt : ∀ x, f x ^ 2 ≤ 3 * C ^ 2 * (g₁ x ^ 2 + g₂ x ^ 2 + g₃ x ^ 2) := fun x ↦ by
      have h1 : f x ^ 2 ≤ (C * (|g₁ x| + |g₂ x| + |g₃ x|)) ^ 2 := by
        rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
      have h3 : (|g₁ x| + |g₂ x| + |g₃ x|) ^ 2 ≤ 3 * (g₁ x ^ 2 + g₂ x ^ 2 + g₃ x ^ 2) := by
        have hr : 3 * (|g₁ x| ^ 2 + |g₂ x| ^ 2 + |g₃ x| ^ 2) - (|g₁ x| + |g₂ x| + |g₃ x|) ^ 2 =
            (|g₁ x| - |g₂ x|) ^ 2 + (|g₂ x| - |g₃ x|) ^ 2 + (|g₃ x| - |g₁ x|) ^ 2 := by ring
        rw [sq_abs, sq_abs, sq_abs] at hr
        linarith [sq_nonneg (|g₁ x| - |g₂ x|), sq_nonneg (|g₂ x| - |g₃ x|),
          sq_nonneg (|g₃ x| - |g₁ x|)]
      have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
      have hr2 : (C * (|g₁ x| + |g₂ x| + |g₃ x|)) ^ 2 = C ^ 2 * (|g₁ x| + |g₂ x| + |g₃ x|) ^ 2 := by
        ring
      linarith
    have h12 : Integrable (fun x ↦ g₁ x ^ 2 + g₂ x ^ 2) volume :=
      hg₁.integrable_sq.add hg₂.integrable_sq
    have hint_rhs : Integrable (fun x ↦ 3 * C ^ 2 * (g₁ x ^ 2 + g₂ x ^ 2 + g₃ x ^ 2)) volume :=
      (h12.add hg₃.integrable_sq).const_mul _
    calc (∫ x : ℝ, f x ^ 2)
      _ ≤ ∫ x : ℝ, 3 * C ^ 2 * (g₁ x ^ 2 + g₂ x ^ 2 + g₃ x ^ 2) :=
          integral_mono hf_l2.integrable_sq hint_rhs hsq_pt
      _ = 3 * C ^ 2 * ((∫ x : ℝ, g₁ x ^ 2) + (∫ x : ℝ, g₂ x ^ 2) + (∫ x : ℝ, g₃ x ^ 2)) := by
          rw [integral_const_mul, integral_add h12 hg₃.integrable_sq,
            integral_add hg₁.integrable_sq hg₂.integrable_sq]
  have hmom_eq : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t =
        deriv (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y -
          v (t, y) ^ (-γ)) x := by
    intro t ht x
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hm := hmom t ht x
    have hvisc : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) =
        fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y := by
      ext y
      rw [polytropicViscosity_apply, mul_div_assoc,
        show v (t, y) ^ (-α) / v (t, y) = v (t, y) ^ (-α - 1) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (hv_pos t ht y), sub_eq_add_neg]]
    have hpress : (fun y ↦ polytropicPressure γ (v (t, y))) = fun y ↦ v (t, y) ^ (-γ) := by
      ext y; exact polytropicPressure_apply γ (v (t, y))
    rw [hvisc, hpress] at hm
    have hcd1 : ContDiff ℝ ∞ (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) :=
      (contDiff_const.mul (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne')).mul
        (contDiff_infty_iff_deriv.1 hu_sl).2
    have hcd2 : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-γ)) :=
      hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne'
    rw [deriv_fun_sub (hcd1.differentiable (by simp) x) (hcd2.differentiable (by simp) x)]
    linarith
  have hut_formula : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t =
        γ * v (t, x) ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (t, y)) x -
        γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
          deriv (fun y ↦ u (t, y)) x +
        γ * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x := by
    intro t ht x
    rw [hmom_eq t ht x]
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
      (hv_sl.differentiable (by simp) x).hasDerivAt
    have hdu : HasDerivAt (fun y ↦ deriv (fun z ↦ u (t, z)) y)
        (iteratedDeriv 2 (fun y ↦ u (t, y)) x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_infty_iff_deriv.1 hu_sl).2.differentiable (by simp) x).hasDerivAt
    have hd1 : HasDerivAt (fun y ↦ γ * v (t, y) ^ (-α - 1))
        (γ * ((-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x)) x := by
      have hr := Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -α - 1)
      simpa only [Function.comp_def] using (hr.comp x hdv).const_mul γ
    have hd2 : HasDerivAt (fun y ↦ v (t, y) ^ (-γ))
        ((-γ) * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -γ)).comp x hdv
    have hd_all := (hd1.fun_mul hdu).fun_sub hd2
    rw [hd_all.deriv, show (-α - 1 - 1 : ℝ) = -α - 2 by ring]
    ring
  let C_u1 : ℝ := γ * c_s ^ (-α - 1) + γ * (α + 1) * c_s ^ (-α - 2) * M₁ + γ * c_s ^ (-γ - 1)
  have hCu1_nn : 0 ≤ C_u1 := by positivity
  have hut_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t) 2 volume ∧
      (∫ x : ℝ, derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t ^ 2) ≤ K := by
    refine ⟨3 * C_u1 ^ 2 * (K₂ + K₁ + 0), by positivity, fun t ht ↦ ?_⟩
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hcont : Continuous (fun x ↦ derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t) := by
      have heq : (fun x ↦ derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t) =
          fun x ↦ deriv (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y -
            v (t, y) ^ (-γ)) x := by ext x; exact hmom_eq t ht x
      rw [heq]
      have hcd : ContDiff ℝ ∞ (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y -
          v (t, y) ^ (-γ)) :=
        ((contDiff_const.mul (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne')).mul
          (contDiff_infty_iff_deriv.1 hu_sl).2).sub
          (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne')
      exact (contDiff_infty_iff_deriv.1 hcd).2.continuous
    obtain ⟨hv1, hu1, hK1⟩ := hK₁_bd t ht
    obtain ⟨hv2, hu2, hK2⟩ := hK₂_bd t ht
    have hpt : ∀ x, |derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t| ≤
        C_u1 * (|iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
          |iteratedDeriv 1 (fun y ↦ v (t, y)) x| + |(0 : ℝ)|) := by
      intro x
      rw [hut_formula t ht x, abs_zero, add_zero, iteratedDeriv_one]
      have h1 : v (t, x) ^ (-α - 1) ≤ c_s ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have h2 : v (t, x) ^ (-α - 2) ≤ c_s ^ (-α - 2) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have h3 : v (t, x) ^ (-γ - 1) ≤ c_s ^ (-γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have hux_bd : |deriv (fun y ↦ u (t, y)) x| ≤ M₁ := by
        simpa only [iteratedDeriv_one] using (hM₁_bd t ht x).2
      have ha1 : |γ * v (t, x) ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (t, y)) x| ≤
          γ * c_s ^ (-α - 1) * |iteratedDeriv 2 (fun y ↦ u (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (abs_nonneg _)
      have ha2 : |γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
          deriv (fun y ↦ u (t, y)) x| ≤
          γ * (α + 1) * c_s ^ (-α - 2) * M₁ * |deriv (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (by linarith : 0 < α + 1),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        have hm1 : γ * (α + 1) * v (t, x) ^ (-α - 2) ≤ γ * (α + 1) * c_s ^ (-α - 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hm2 := mul_le_mul hm1 hux_bd (abs_nonneg _) (by positivity)
        have hm3 := mul_le_mul_of_nonneg_right hm2 (abs_nonneg (deriv (fun y ↦ v (t, y)) x))
        linarith
      have ha3 : |γ * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x| ≤
          γ * c_s ^ (-γ - 1) * |deriv (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith)) (abs_nonneg _)
      have htri1 := abs_add_le
        (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (t, y)) x -
          γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
            deriv (fun y ↦ u (t, y)) x)
        (γ * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x)
      have htri2 := abs_sub
        (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (t, y)) x)
        (γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
          deriv (fun y ↦ u (t, y)) x)
      have hnn_u2 : 0 ≤ (γ * (α + 1) * c_s ^ (-α - 2) * M₁ + γ * c_s ^ (-γ - 1)) *
          |iteratedDeriv 2 (fun y ↦ u (t, y)) x| := by positivity
      have hnn_v1 : 0 ≤ γ * c_s ^ (-α - 1) * |deriv (fun y ↦ v (t, y)) x| := by positivity
      dsimp only [C_u1]; linarith
    obtain ⟨hl2, hint⟩ := hmem_of_le hcont hCu1_nn hu2 hv1 MemLp.zero hpt
    refine ⟨hl2, hint.trans ?_⟩
    have hu2_le : (∫ x : ℝ, iteratedDeriv 2 (fun y ↦ u (t, y)) x ^ 2) ≤ K₂ :=
      (integral_mono hu2.integrable_sq (hv2.integrable_sq.add hu2.integrable_sq)
        fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans hK2
    have hv1_le : (∫ x : ℝ, iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2) ≤ K₁ :=
      (integral_mono hv1.integrable_sq (hv1.integrable_sq.add hu1.integrable_sq)
        fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans hK1
    have hz0 : (∫ x : ℝ, (0 : ℝ → ℝ) x ^ 2) = 0 := by simp
    rw [hz0]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hutx_l2 : ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t) 2 volume ∧
      (∫ x : ℝ, derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t ^ 2) ≤ K := by
    let C_u2 : ℝ := γ * c_s ^ (-α - 1) +
      γ * (α + 1) * c_s ^ (-α - 2) * (2 * M₁ + M₂) +
      γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) * M₁ ^ 2 +
      γ * (γ + 1) * c_s ^ (-γ - 2) * M₁ + γ * c_s ^ (-γ - 1)
    have hCu2_nn : 0 ≤ C_u2 := by positivity
    refine ⟨6 * C_u2 ^ 2 * (K₃ + K₂ + K₁), by positivity, fun t ht ↦ ?_⟩
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hcomm : ∀ x, derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t =
        deriv (fun y ↦ derivWithin (fun s ↦ u (s, y)) (Icc 0 T₁) t) x := fun x ↦ by
      have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1 t ht x
      simp only [iteratedDeriv_one] at hd
      exact hd.derivWithin (uniqueDiffOn_Icc hT₁ t ht)
    have hform : ∀ x, derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t =
        γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x -
        2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
          iteratedDeriv 2 (fun y ↦ u (t, y)) x +
        γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
          deriv (fun y ↦ u (t, y)) x -
        γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
          deriv (fun y ↦ u (t, y)) x -
        γ * (γ + 1) * v (t, x) ^ (-γ - 2) * deriv (fun y ↦ v (t, y)) x ^ 2 +
        γ * v (t, x) ^ (-γ - 1) * iteratedDeriv 2 (fun y ↦ v (t, y)) x := by
      intro x
      rw [hcomm x, show (fun y ↦ derivWithin (fun s ↦ u (s, y)) (Icc 0 T₁) t) =
        fun y ↦ γ * v (t, y) ^ (-α - 1) * iteratedDeriv 2 (fun z ↦ u (t, z)) y -
          γ * (α + 1) * v (t, y) ^ (-α - 2) * deriv (fun z ↦ v (t, z)) y *
            deriv (fun z ↦ u (t, z)) y +
          γ * v (t, y) ^ (-γ - 1) * deriv (fun z ↦ v (t, z)) y by
        ext y; exact hut_formula t ht y]
      have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
        (hv_sl.differentiable (by simp) x).hasDerivAt
      have hdvx : HasDerivAt (fun y ↦ deriv (fun z ↦ v (t, z)) y)
          (iteratedDeriv 2 (fun y ↦ v (t, y)) x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((contDiff_infty_iff_deriv.1 hv_sl).2.differentiable (by simp) x).hasDerivAt
      have hdux : HasDerivAt (fun y ↦ deriv (fun z ↦ u (t, z)) y)
          (iteratedDeriv 2 (fun y ↦ u (t, y)) x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((contDiff_infty_iff_deriv.1 hu_sl).2.differentiable (by simp) x).hasDerivAt
      have hdu2 : HasDerivAt (fun y ↦ iteratedDeriv 2 (fun z ↦ u (t, z)) y)
          (iteratedDeriv 3 (fun y ↦ u (t, y)) x) x := by
        have hcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 (fun z ↦ u (t, z))) := by
          have heq2 : iteratedDeriv 2 (fun z ↦ u (t, z)) =
              deriv (deriv (fun z ↦ u (t, z))) := by
            ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq2]
          exact (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hu_sl).2).2
        have h3 : iteratedDeriv 3 (fun y ↦ u (t, y)) x =
            deriv (iteratedDeriv 2 (fun z ↦ u (t, z))) x := by
          rw [iteratedDeriv_succ]
        rw [h3]
        exact (hcd2.differentiable (by simp) x).hasDerivAt
      have hrp : ∀ p : ℝ, HasDerivAt (fun y ↦ v (t, y) ^ p)
          (p * v (t, x) ^ (p - 1) * deriv (fun y ↦ v (t, y)) x) x := fun p ↦ by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := p)).comp x hdv
      have ht1 := ((hrp (-α - 1)).const_mul γ).fun_mul hdu2
      have ht2 := ((((hrp (-α - 2)).const_mul (γ * (α + 1))).fun_mul hdvx).fun_mul hdux)
      have ht3 := ((hrp (-γ - 1)).const_mul γ).fun_mul hdvx
      have hall := (ht1.fun_sub ht2).fun_add ht3
      rw [hall.deriv, show (-α - 1 - 1 : ℝ) = -α - 2 by ring,
        show (-α - 2 - 1 : ℝ) = -α - 3 by ring, show (-γ - 1 - 1 : ℝ) = -γ - 2 by ring]
      ring
    have hcont : Continuous (fun x ↦ derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x)
        (Icc 0 T₁) t) := by
      have heq : (fun x ↦ derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t) =
          fun x ↦ deriv (fun y ↦ deriv (fun z ↦ γ * v (t, z) ^ (-α - 1) *
            deriv (fun w ↦ u (t, w)) z - v (t, z) ^ (-γ)) y) x := by
        ext x; rw [hcomm x]; congr 1; ext y; exact hmom_eq t ht y
      rw [heq]
      have hcd : ContDiff ℝ ∞ (fun z ↦ γ * v (t, z) ^ (-α - 1) * deriv (fun w ↦ u (t, w)) z -
          v (t, z) ^ (-γ)) :=
        ((contDiff_const.mul (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne')).mul
          (contDiff_infty_iff_deriv.1 hu_sl).2).sub
          (hv_sl.rpow_const_of_ne fun y ↦ (hv_pos t ht y).ne')
      exact (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hcd).2).2.continuous
    obtain ⟨hv1, hu1, hK1⟩ := hK₁_bd t ht
    obtain ⟨hv2, hu2, hK2⟩ := hK₂_bd t ht
    obtain ⟨hv3, hu3, hK3⟩ := hK₃_bd t ht
    have hpt : ∀ x, |derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t| ≤
        C_u2 * (|iteratedDeriv 3 (fun y ↦ u (t, y)) x| +
          (|iteratedDeriv 2 (fun y ↦ u (t, y)) x| + |iteratedDeriv 2 (fun y ↦ v (t, y)) x|) +
          |iteratedDeriv 1 (fun y ↦ v (t, y)) x|) := by
      intro x
      rw [hform x, iteratedDeriv_one]
      have h1 : v (t, x) ^ (-α - 1) ≤ c_s ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have h2 : v (t, x) ^ (-α - 2) ≤ c_s ^ (-α - 2) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have h3 : v (t, x) ^ (-α - 3) ≤ c_s ^ (-α - 3) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have h4 : v (t, x) ^ (-γ - 1) ≤ c_s ^ (-γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have h5 : v (t, x) ^ (-γ - 2) ≤ c_s ^ (-γ - 2) :=
        Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
      have hvx_bd : |deriv (fun y ↦ v (t, y)) x| ≤ M₁ := by
        simpa only [iteratedDeriv_one] using (hM₁_bd t ht x).1
      have hux_bd : |deriv (fun y ↦ u (t, y)) x| ≤ M₁ := by
        simpa only [iteratedDeriv_one] using (hM₁_bd t ht x).2
      have hb1 : |γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x| ≤
          γ * c_s ^ (-α - 1) * |iteratedDeriv 3 (fun y ↦ u (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (abs_nonneg _)
      have hb2 : |2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
          iteratedDeriv 2 (fun y ↦ u (t, y)) x| ≤
          γ * (α + 1) * c_s ^ (-α - 2) * (2 * M₁) * |iteratedDeriv 2 (fun y ↦ u (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (by linarith : 0 < α + 1),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * γ * (α + 1)))
          hvx_bd (abs_nonneg _) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm
          (abs_nonneg (iteratedDeriv 2 (fun y ↦ u (t, y)) x))
        linarith
      have hb3 : |γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
          deriv (fun y ↦ u (t, y)) x| ≤
          γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) * M₁ ^ 2 * |deriv (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_pos (zero_lt_one.trans hγ), abs_of_pos (by linarith : 0 < α + 1),
          abs_of_pos (by linarith : 0 < α + 2),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _), sq]
        have hm1 : γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) ≤
            γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have hm2 := mul_le_mul hm1 (mul_le_mul hvx_bd hux_bd (abs_nonneg _) hM₁_nn)
          (by positivity) (by positivity)
        have hm3 := mul_le_mul_of_nonneg_right hm2 (abs_nonneg (deriv (fun y ↦ v (t, y)) x))
        linarith
      have hb4 : |γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
          deriv (fun y ↦ u (t, y)) x| ≤
          γ * (α + 1) * c_s ^ (-α - 2) * M₁ * |iteratedDeriv 2 (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (by linarith : 0 < α + 1),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ γ * (α + 1)))
          hux_bd (abs_nonneg _) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm1
          (abs_nonneg (iteratedDeriv 2 (fun y ↦ v (t, y)) x))
        linarith
      have hb5 : |γ * (γ + 1) * v (t, x) ^ (-γ - 2) * deriv (fun y ↦ v (t, y)) x ^ 2| ≤
          γ * (γ + 1) * c_s ^ (-γ - 2) * M₁ * |deriv (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (by linarith : 0 < γ + 1),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _), sq]
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ γ * (γ + 1)))
          hvx_bd (abs_nonneg _) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (abs_nonneg (deriv (fun y ↦ v (t, y)) x))
        linarith
      have hb6 : |γ * v (t, x) ^ (-γ - 1) * iteratedDeriv 2 (fun y ↦ v (t, y)) x| ≤
          γ * c_s ^ (-γ - 1) * |iteratedDeriv 2 (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
          abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by linarith)) (abs_nonneg _)
      have htri : |γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x -
          2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
            iteratedDeriv 2 (fun y ↦ u (t, y)) x +
          γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
            deriv (fun y ↦ u (t, y)) x -
          γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
            deriv (fun y ↦ u (t, y)) x -
          γ * (γ + 1) * v (t, x) ^ (-γ - 2) * deriv (fun y ↦ v (t, y)) x ^ 2 +
          γ * v (t, x) ^ (-γ - 1) * iteratedDeriv 2 (fun y ↦ v (t, y)) x| ≤
          |γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x| +
          |2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
            iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
          |γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
            deriv (fun y ↦ u (t, y)) x| +
          |γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
            deriv (fun y ↦ u (t, y)) x| +
          |γ * (γ + 1) * v (t, x) ^ (-γ - 2) * deriv (fun y ↦ v (t, y)) x ^ 2| +
          |γ * v (t, x) ^ (-γ - 1) * iteratedDeriv 2 (fun y ↦ v (t, y)) x| := by
        have ht_1 := abs_add_le
          (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x -
            2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
              iteratedDeriv 2 (fun y ↦ u (t, y)) x +
            γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
              deriv (fun y ↦ u (t, y)) x -
            γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
              deriv (fun y ↦ u (t, y)) x -
            γ * (γ + 1) * v (t, x) ^ (-γ - 2) * deriv (fun y ↦ v (t, y)) x ^ 2)
          (γ * v (t, x) ^ (-γ - 1) * iteratedDeriv 2 (fun y ↦ v (t, y)) x)
        have ht_2 := abs_sub
          (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x -
            2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
              iteratedDeriv 2 (fun y ↦ u (t, y)) x +
            γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
              deriv (fun y ↦ u (t, y)) x -
            γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
              deriv (fun y ↦ u (t, y)) x)
          (γ * (γ + 1) * v (t, x) ^ (-γ - 2) * deriv (fun y ↦ v (t, y)) x ^ 2)
        have ht_3 := abs_sub
          (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x -
            2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
              iteratedDeriv 2 (fun y ↦ u (t, y)) x +
            γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
              deriv (fun y ↦ u (t, y)) x)
          (γ * (α + 1) * v (t, x) ^ (-α - 2) * iteratedDeriv 2 (fun y ↦ v (t, y)) x *
            deriv (fun y ↦ u (t, y)) x)
        have ht_4 := abs_add_le
          (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x -
            2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
              iteratedDeriv 2 (fun y ↦ u (t, y)) x)
          (γ * (α + 1) * (α + 2) * v (t, x) ^ (-α - 3) * deriv (fun y ↦ v (t, y)) x ^ 2 *
            deriv (fun y ↦ u (t, y)) x)
        have ht_5 := abs_sub
          (γ * v (t, x) ^ (-α - 1) * iteratedDeriv 3 (fun y ↦ u (t, y)) x)
          (2 * γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
            iteratedDeriv 2 (fun y ↦ u (t, y)) x)
        linarith
      have h1_le : γ * c_s ^ (-α - 1) ≤ C_u2 := by
        dsimp only [C_u2]
        linarith [show 0 ≤ γ * (α + 1) * c_s ^ (-α - 2) * (2 * M₁ + M₂) by positivity,
          show 0 ≤ γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) * M₁ ^ 2 by positivity,
          show 0 ≤ γ * (γ + 1) * c_s ^ (-γ - 2) * M₁ by positivity,
          show 0 ≤ γ * c_s ^ (-γ - 1) by positivity]
      have h2_le : γ * (α + 1) * c_s ^ (-α - 2) * (2 * M₁) ≤ C_u2 := by
        dsimp only [C_u2]
        have hpos1 : 0 ≤ γ * (α + 1) * c_s ^ (-α - 2) * M₂ := by positivity
        linarith [show 0 ≤ γ * c_s ^ (-α - 1) by positivity,
          show 0 ≤ γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) * M₁ ^ 2 by positivity,
          show 0 ≤ γ * (γ + 1) * c_s ^ (-γ - 2) * M₁ by positivity,
          show 0 ≤ γ * c_s ^ (-γ - 1) by positivity]
      have h3_le : γ * (α + 1) * c_s ^ (-α - 2) * M₁ + γ * c_s ^ (-γ - 1) ≤ C_u2 := by
        dsimp only [C_u2]
        have hpos1 : 0 ≤ γ * (α + 1) * c_s ^ (-α - 2) * (M₁ + M₂) := by positivity
        linarith [show 0 ≤ γ * c_s ^ (-α - 1) by positivity,
          show 0 ≤ γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) * M₁ ^ 2 by positivity,
          show 0 ≤ γ * (γ + 1) * c_s ^ (-γ - 2) * M₁ by positivity]
      have h4_le : γ * (α + 1) * (α + 2) * c_s ^ (-α - 3) * M₁ ^ 2 +
          γ * (γ + 1) * c_s ^ (-γ - 2) * M₁ ≤ C_u2 := by
        dsimp only [C_u2]
        linarith [show 0 ≤ γ * c_s ^ (-α - 1) by positivity,
          show 0 ≤ γ * (α + 1) * c_s ^ (-α - 2) * (2 * M₁ + M₂) by positivity,
          show 0 ≤ γ * c_s ^ (-γ - 1) by positivity]
      have hm1 := mul_le_mul_of_nonneg_right h1_le
        (abs_nonneg (iteratedDeriv 3 (fun y ↦ u (t, y)) x))
      have hm2 := mul_le_mul_of_nonneg_right h2_le
        (abs_nonneg (iteratedDeriv 2 (fun y ↦ u (t, y)) x))
      have hm3 := mul_le_mul_of_nonneg_right h3_le
        (abs_nonneg (iteratedDeriv 2 (fun y ↦ v (t, y)) x))
      have hm4 := mul_le_mul_of_nonneg_right h4_le (abs_nonneg (deriv (fun y ↦ v (t, y)) x))
      linarith
    have hsum_l2 : MemLp (fun x ↦ |iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
        |iteratedDeriv 2 (fun y ↦ v (t, y)) x|) 2 volume := hu2.norm.add hv2.norm
    have hpt' : ∀ x, |derivWithin (fun s ↦ deriv (fun y ↦ u (s, y)) x) (Icc 0 T₁) t| ≤
        C_u2 * (|iteratedDeriv 3 (fun y ↦ u (t, y)) x| +
          |(|iteratedDeriv 2 (fun y ↦ u (t, y)) x| + |iteratedDeriv 2 (fun y ↦ v (t, y)) x|)| +
          |iteratedDeriv 1 (fun y ↦ v (t, y)) x|) := fun x ↦ by
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (iteratedDeriv 2 (fun y ↦ u (t, y)) x))
        (abs_nonneg (iteratedDeriv 2 (fun y ↦ v (t, y)) x)))]
      exact hpt x
    obtain ⟨hl2, hint⟩ := hmem_of_le hcont hCu2_nn hu3 hsum_l2 hv1 hpt'
    refine ⟨hl2, hint.trans ?_⟩
    have hu3_le : (∫ x : ℝ, iteratedDeriv 3 (fun y ↦ u (t, y)) x ^ 2) ≤ K₃ :=
      (integral_mono hu3.integrable_sq (hv3.integrable_sq.add hu3.integrable_sq)
        fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans hK3
    have hv1_le : (∫ x : ℝ, iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2) ≤ K₁ :=
      (integral_mono hv1.integrable_sq (hv1.integrable_sq.add hu1.integrable_sq)
        fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans hK1
    have hsum_sq : (∫ x : ℝ, (|iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
        |iteratedDeriv 2 (fun y ↦ v (t, y)) x|) ^ 2) ≤ 2 * K₂ := by
      have hdom := (hv2.integrable_sq.add hu2.integrable_sq).const_mul 2
      calc (∫ x : ℝ, (|iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
              |iteratedDeriv 2 (fun y ↦ v (t, y)) x|) ^ 2)
        _ ≤ ∫ x : ℝ, 2 * (iteratedDeriv 2 (fun y ↦ v (t, y)) x ^ 2 +
              iteratedDeriv 2 (fun y ↦ u (t, y)) x ^ 2) := by
            refine integral_mono hsum_l2.integrable_sq hdom fun x ↦ ?_
            have hr : 2 * (|iteratedDeriv 2 (fun y ↦ v (t, y)) x| ^ 2 +
                |iteratedDeriv 2 (fun y ↦ u (t, y)) x| ^ 2) -
                (|iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
                  |iteratedDeriv 2 (fun y ↦ v (t, y)) x|) ^ 2 =
                (|iteratedDeriv 2 (fun y ↦ v (t, y)) x| -
                  |iteratedDeriv 2 (fun y ↦ u (t, y)) x|) ^ 2 := by ring
            rw [sq_abs, sq_abs] at hr
            linarith [sq_nonneg (|iteratedDeriv 2 (fun y ↦ v (t, y)) x| -
              |iteratedDeriv 2 (fun y ↦ u (t, y)) x|)]
        _ = 2 * ∫ x : ℝ, (iteratedDeriv 2 (fun y ↦ v (t, y)) x ^ 2 +
              iteratedDeriv 2 (fun y ↦ u (t, y)) x ^ 2) := integral_const_mul _ _
        _ ≤ 2 * K₂ := mul_le_mul_of_nonneg_left hK2 (by norm_num)
    have hstep1 : 3 * C_u2 ^ 2 *
        (((∫ x : ℝ, iteratedDeriv 3 (fun y ↦ u (t, y)) x ^ 2) +
          ∫ x : ℝ, (|iteratedDeriv 2 (fun y ↦ u (t, y)) x| +
            |iteratedDeriv 2 (fun y ↦ v (t, y)) x|) ^ 2) +
          ∫ x : ℝ, iteratedDeriv 1 (fun y ↦ v (t, y)) x ^ 2) ≤
        3 * C_u2 ^ 2 * (K₃ + 2 * K₂ + K₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hstep2 : 3 * C_u2 ^ 2 * (K₃ + 2 * K₂ + K₁) ≤ 6 * C_u2 ^ 2 * (K₃ + K₂ + K₁) := by
      have h : 3 * C_u2 ^ 2 * (K₃ + 2 * K₂ + K₁) ≤ 3 * C_u2 ^ 2 * (2 * (K₃ + K₂ + K₁)) :=
        mul_le_mul_of_nonneg_left (by linarith [hK₃_nn, hK₁_nn]) (by positivity)
      linarith
    exact hstep1.trans hstep2
  exact ⟨hut_l2, hutx_l2⟩

/-- Continuity extension of `deriv_transitionProfile_eq_zero_of_one_lt_abs` to `|y| ≥ 1`. -/
theorem deriv_transitionProfile_eq_zero_of_one_le_abs (a_minus a_plus : ℝ) {y : ℝ}
    (hy : 1 ≤ |y|) : deriv (transitionProfile a_minus a_plus) y = 0 := by
  rcases lt_or_eq_of_le hy with hlt | heq
  · exact deriv_transitionProfile_eq_zero_of_one_lt_abs a_minus a_plus hlt
  · have hcont : Continuous (deriv (transitionProfile a_minus a_plus)) :=
      ((contDiff_infty_iff_deriv.1 (contDiff_transitionProfile a_minus a_plus)).2).continuous
    rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
    · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hval : Tendsto (fun n : ℕ ↦ deriv (transitionProfile a_minus a_plus)
          (1 + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (deriv (transitionProfile a_minus a_plus) 1)) :=
        (hcont.tendsto 1).comp htend
      have hzero : (fun n : ℕ ↦ deriv (transitionProfile a_minus a_plus)
          (1 + (1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
        ext n
        exact deriv_transitionProfile_eq_zero_of_one_lt a_minus a_plus
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      rw [hzero] at hval
      exact tendsto_nhds_unique hval tendsto_const_nhds
    · have htend : Tendsto (fun n : ℕ ↦ (-1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hval : Tendsto (fun n : ℕ ↦ deriv (transitionProfile a_minus a_plus)
          (-1 - (1 : ℝ) / ((n : ℝ) + 1))) atTop
          (𝓝 (deriv (transitionProfile a_minus a_plus) (-1))) :=
        (hcont.tendsto (-1)).comp htend
      have hzero : (fun n : ℕ ↦ deriv (transitionProfile a_minus a_plus)
          (-1 - (1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
        ext n
        exact deriv_transitionProfile_eq_zero_of_lt_neg_one a_minus a_plus
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      rw [hzero] at hval
      exact tendsto_nhds_unique hval tendsto_const_nhds

end UniformEnergyAndBD

end CompressibleNavierStokes
