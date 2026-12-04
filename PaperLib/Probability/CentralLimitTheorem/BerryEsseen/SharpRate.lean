/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Sharp Quantitative i.i.d. Berry–Esseen Rate

Establishes the uniform quantitative Berry–Esseen bound with explicit constant `13 / 4` (`= 3.25`)
for standardized sums of independent, identically distributed real random variables with finite
absolute third moment, using the second-order characteristic-function Taylor bound on `[-T, T]`
with cutoff `T = 6 / (5 * L)`.

## Main declarations

* `ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp`:
  pointwise Berry–Esseen bound with constant `13 / 4` for `1 ≤ n`.
* `ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp`:
  Kolmogorov-distance (`sSup`) Berry–Esseen bound with constant `13 / 4` for `1 ≤ n`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory

private lemma intervalIntegral_mul_exp_neg_sq_div_four_le (T : ℝ) :
    (∫ t in (0 : ℝ)..T, t * Real.exp (-(t ^ 2 / 4))) ≤ 2 ∧
      (∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 4))) ≤ 8 := by
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 4)))
      (Real.exp (-(t ^ 2 / 4)) * (-(2 * t / 4))) t := by
    convert (((hasDerivAt_pow 2 t).div_const 4).neg).exp using 2; simp
  have hd1 (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-(s ^ 2 / 4))) (t * Real.exp (-(t ^ 2 / 4))) t :=
    ((hexp_d t).const_mul (-2)).congr_deriv (by ring)
  have hd3 (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -2 * (s ^ 2 + 4) * Real.exp (-(s ^ 2 / 4)))
        (t ^ 3 * Real.exp (-(t ^ 2 / 4))) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -2 * (s ^ 2 + 4)) (-2 * (2 * t + 0)) t :=
      (((hasDerivAt_pow 2 t).add (hasDerivAt_const t 4)).const_mul (-2)).congr_deriv (by ring)
    exact (hpoly.mul (hexp_d t)).congr_deriv (by ring)
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]
    linarith [Real.exp_pos (-(T ^ 2 / 4))]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    linarith [show 0 ≤ (T ^ 2 + 4) * Real.exp (-(T ^ 2 / 4)) by positivity]

private lemma sharp_berry_esseen_constant_calc {L : ℝ} (hL : 0 < L) :
    2 / Real.pi * L +
      24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (6 / (5 * L))) ≤ (13 / 4 : ℝ) * L := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : 2 / Real.pi * L ≤ 2 / 3.1415 * L := by
    rw [show 2 / Real.pi * L = 2 * L / Real.pi by ring,
      show 2 / 3.1415 * L = 2 * L / 3.1415 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
  have hsqrt_ge : (2.506 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (2.506 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hsqrt_ge
  have h2 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (6 / (5 * L))) ≤
      24 * (2.506 : ℝ)⁻¹ / (3.1415 * (6 / (5 * L))) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
      (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hpi.le (by positivity))
  have h2_eq : 24 * (2.506 : ℝ)⁻¹ / (3.1415 * (6 / (5 * L))) =
      (20 / (2.506 * 3.1415)) * L := by
    field_simp [hL.ne']; ring
  linarith [h1, h2.trans_eq h2_eq]

private lemma abs_sub_pow_three_le_aux (x y : ℝ) : |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
  linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3,
    mul_nonneg (by positivity : 0 ≤ 3 * (|x| + |y|)) (sq_nonneg (|x| - |y|))]

private lemma abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_of_normalized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun ((Finset.range n).restrict Z) P)
    (hident : ∀ j < n, IdentDistrib (Z j) (Z 0) P P)
    (hint3 : Integrable (fun ω ↦ |Z 0 ω| ^ 3) P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hvar : ∫ ω, Z 0 ω ^ 2 ∂P = 1) (x : ℝ) :
    |P.real {ω | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Z j ω ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      (13 / 4 : ℝ) * (∫ ω, |Z 0 ω| ^ 3 ∂P) / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let μ0 : Measure ℝ := P.map (Z 0)
  have hZ0_aem : AEMeasurable (Z 0) P := (hident 0 hn).aemeasurable_fst
  have hμ0_prob : IsProbabilityMeasure μ0 :=
    (Measure.isProbabilityMeasure_map_iff hZ0_aem).mpr inferInstance
  have hμ0_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ0 :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      hZ0_aem).mpr hint3
  have hμ0_sq : ∫ u : ℝ, u ^ 2 ∂μ0 = 1 :=
    (integral_map hZ0_aem (f := fun u : ℝ ↦ u ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable).trans hvar
  have hμ0_cube : ∫ u : ℝ, |u| ^ 3 ∂μ0 = ∫ ω, |Z 0 ω| ^ 3 ∂P :=
    integral_map hZ0_aem (f := fun u : ℝ ↦ |u| ^ 3)
      (continuous_abs.pow 3).measurable.aestronglyMeasurable
  let ρ3 : ℝ := ∫ ω, |Z 0 ω| ^ 3 ∂P
  have hρ3_ge_one : 1 ≤ ρ3 := by
    have hlyap := sqrt_integral_sq_pow_three_le (μ := μ0) hμ0_int3
    rwa [hμ0_sq, Real.sqrt_one, one_pow, hμ0_cube] at hlyap
  let L : ℝ := ρ3 / √(n : ℝ)
  have hL_ge_inv_sqrt : (√(n : ℝ))⁻¹ ≤ L := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hρ3_ge_one hsqn_pos.le
  have hL_pos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hsqn_pos) hL_ge_inv_sqrt
  rw [show (13 / 4 : ℝ) * (∫ ω, |Z 0 ω| ^ 3 ∂P) / √(n : ℝ) = (13 / 4 : ℝ) * L by
    dsimp [L, ρ3]; ring]
  let Y : ℕ → Ω → ℝ := fun j ω ↦ (√(n : ℝ))⁻¹ * Z j ω
  let S (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, Y j ω
  have hY_aem (j) (hj : j < n) : AEMeasurable (Y j) P :=
    (hident j hj).aemeasurable_fst.const_mul _
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun j hj ↦ hY_aem j (Finset.mem_range.mp hj)
  let μS : Measure ℝ := P.map S
  have hμS_prob : IsProbabilityMeasure μS :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hset_eq : {ω | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Z j ω ≤ x} = S ⁻¹' Set.Iic x := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, S, Y, Finset.mul_sum]
  rw [hset_eq, ← Measure.cdf_map P S hS_aem x]
  rcases le_or_gt (1 / 3 : ℝ) L with hL_ge | hL_lt
  · have habs_le : |cdf μS x - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cdf_nonneg μS x, cdf_le_one (gaussianReal 0 1) x],
        by linarith [cdf_le_one μS x, cdf_nonneg (gaussianReal 0 1) x]⟩
    linarith
  have hn_gt_nine : 9 < n := by
    have hsqrt_gt : (3 : ℝ) < √(n : ℝ) := by
      have hinv : (√(n : ℝ))⁻¹ < (1 / 3 : ℝ) := hL_ge_inv_sqrt.trans_lt hL_lt
      rw [inv_eq_one_div, div_lt_div_iff₀ hsqn_pos (by norm_num : (0 : ℝ) < 3)] at hinv
      linarith
    have hn_real : (9 : ℝ) < n := by
      have := pow_lt_pow_left₀ hsqrt_gt (by positivity) (by omega : 2 ≠ 0)
      rw [Real.sq_sqrt hn_pos.le] at this; linarith
    exact_mod_cast hn_real
  have hnm1_div : (8 / 9 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / n := by
    have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn_gt_nine
    rw [Nat.cast_sub hn, Nat.cast_one, le_div_iff₀ hn_pos]
    linarith
  have hinvn_le : (n : ℝ)⁻¹ ≤ L / 3 := by
    have hinv_sq : (n : ℝ)⁻¹ = ((√(n : ℝ))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hinv_sq]
    calc ((√(n : ℝ))⁻¹) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge_inv_sqrt 2
      _ = L * L := sq L
      _ ≤ (1 / 3) * L := mul_le_mul_of_nonneg_right hL_lt.le hL_pos.le
      _ = L / 3 := by ring
  let μY : Measure ℝ := P.map (Y 0)
  have hμY_prob : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff (hY_aem 0 hn)).mpr inferInstance
  have hY0_int3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P := by
    have hrew : (fun ω ↦ |Y 0 ω| ^ 3) = fun ω ↦ ((√(n : ℝ)) ^ 3)⁻¹ * |Z 0 ω| ^ 3 := by
      ext ω; dsimp [Y]; rw [abs_mul, abs_of_pos (inv_pos.mpr hsqn_pos), mul_pow, inv_pow]
    exact hrew.symm ▸ hint3.const_mul _
  have hμY_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μY :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hY_aem 0 hn)).mpr hY0_int3
  have hμY_mean : ∫ u : ℝ, u ∂μY = 0 := by
    rw [integral_map (hY_aem 0 hn) (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable]
    dsimp [Y]; rw [integral_const_mul, hmean, mul_zero]
  have hμY_var : ∫ u : ℝ, u ^ 2 ∂μY = (n : ℝ)⁻¹ := by
    rw [integral_map (hY_aem 0 hn) (f := fun u : ℝ ↦ u ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable]
    have hrew : (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * Z 0 ω ^ 2 := by
      ext ω; dsimp [Y]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hrew, integral_const_mul, hvar, mul_one]
  have hμY_cube : ∫ u : ℝ, |u| ^ 3 ∂μY = L / n := by
    rw [integral_map (hY_aem 0 hn) (f := fun u : ℝ ↦ |u| ^ 3)
      (continuous_abs.pow 3).measurable.aestronglyMeasurable]
    have hrew : (fun ω ↦ |Y 0 ω| ^ 3) = fun ω ↦ ((√(n : ℝ)) ^ 3)⁻¹ * |Z 0 ω| ^ 3 := by
      ext ω; dsimp [Y]; rw [abs_mul, abs_of_pos (inv_pos.mpr hsqn_pos), mul_pow, inv_pow]
    rw [hrew, integral_const_mul]
    have hcub : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
      calc (√(n : ℝ)) ^ 3 = (√(n : ℝ)) ^ 2 * √(n : ℝ) := by ring
        _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    rw [hcub]
    change ((n : ℝ) * √(n : ℝ))⁻¹ * ρ3 = (ρ3 / √(n : ℝ)) / n
    field_simp [hn_pos.ne', hsqn_pos.ne']
  have hchar_eq : ∀ j ∈ Finset.range n, charFun (P.map (Y j)) = charFun μY := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    have hidY : IdentDistrib (Y j) (Y 0) P P :=
      (hident j hj_lt).comp (measurable_const_mul _)
    rw [hidY.map_eq]
  let T : ℝ := 6 / (5 * L)
  have hT_pos : 0 < T := by positivity
  have hquot_le : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
        L * (t / 6 + t ^ 3 / 12) * Real.exp (-(t ^ 2 / 4)) := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 6 / (5 * L) := ht.2
    have hcf_prod := (hind.comp (fun _ u ↦ (√(n : ℝ))⁻¹ * u)
      (fun _ ↦ measurable_const_mul _)).charFun_map_fun_finsetSum_eq_prod
      (fun j hj ↦ hY_aem j (Finset.mem_range.mp hj))
    have hμS_cf : charFun μS t = ∏ _j ∈ Finset.range n, charFun μY t := by
      have h1 := congrFun hcf_prod t
      simp only [Finset.prod_apply] at h1
      exact h1.trans (Finset.prod_congr rfl fun j hj ↦ congrFun (hchar_eq j hj) t)
    rw [hμS_cf]
    have ht_sq_le : t ^ 2 / (2 * n) ≤ 1 := by
      have ht_sqn : t ≤ (6 / 5) * √(n : ℝ) := by
        calc t ≤ 6 / (5 * L) := ht_le
          _ ≤ 6 / (5 * (√(n : ℝ))⁻¹) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hL_ge_inv_sqrt (by norm_num))
          _ = (6 / 5) * √(n : ℝ) := by field_simp [hsqn_pos.ne']
      have h2 := pow_le_pow_left₀ ht_pos.le ht_sqn 2
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at h2
      rw [div_le_one (by positivity)]; linarith
    let a : ℕ → ℂ := fun _ ↦ charFun μY t
    let b : ℕ → ℂ := fun _ ↦ ((Real.exp (-(t ^ 2 / (2 * n))) : ℝ) : ℂ)
    let M : ℕ → ℝ := fun _ ↦ Real.exp (-(t ^ 2 / (2 * n)) + t ^ 3 * L / (6 * n))
    have hpoly : charFunTaylorPoly μY 2 t = ((1 - t ^ 2 / (2 * n) : ℝ) : ℂ) := by
      rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left]
      simp only [zero_add, pow_one, hμY_mean, probReal_univ, Complex.ofReal_one,
        Complex.ofReal_zero, mul_zero, add_zero, show 1 + 1 = 2 from rfl, hμY_var,
        Nat.factorial_two, Nat.cast_ofNat]
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hrem1 : ‖charFun μY t - ((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ ≤ t ^ 3 * L / (6 * n) := by
      rw [← hpoly]
      refine (norm_charFun_sub_charFunTaylorPoly_le (n := 2) hμY_int3 t).trans_eq ?_
      rw [abs_of_pos ht_pos, hμY_cube, show (3 : ℕ).factorial = 6 by decide]
      push_cast; ring
    have ha_le : ∀ j ∈ Finset.range n, ‖a j‖ ≤ M j := fun j _ ↦ by
      dsimp only [a, M]
      have htri : ‖charFun μY t‖ ≤ ‖((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ + t ^ 3 * L / (6 * n) := by
        calc ‖charFun μY t‖
            = ‖(charFun μY t - ((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)) +
                ((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ := by ring_nf
          _ ≤ ‖charFun μY t - ((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ +
              ‖((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ t ^ 3 * L / (6 * n) + ‖((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ :=
              add_le_add hrem1 le_rfl
          _ = ‖((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ + t ^ 3 * L / (6 * n) := add_comm _ _
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht_sq_le])] at htri
      linarith [Real.add_one_le_exp (-(t ^ 2 / (2 * n)) + t ^ 3 * L / (6 * n))]
    have hb_le : ∀ j ∈ Finset.range n, ‖b j‖ ≤ M j := fun j _ ↦ by
      dsimp only [b, M]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ t ^ 3 * L / (6 * n) by positivity])
    have hM_erase : ∀ k ∈ Finset.range n,
        ∏ j ∈ (Finset.range n).erase k, M j ≤ Real.exp (-(t ^ 2 / 4)) := fun k hk ↦ by
      dsimp only [M]
      rw [Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hprod_eq : (((n - 1 : ℕ) : ℝ) * (-(t ^ 2 / (2 * n)) + t ^ 3 * L / (6 * n))) =
          (((n - 1 : ℕ) : ℝ) / n) * (-t ^ 2 / 2 + t ^ 3 * L / 6) := by
        ring
      rw [hprod_eq]
      have htL : t * L ≤ 6 / 5 := by
        have h1 : t * (5 * L) ≤ 6 := (le_div_iff₀ (by positivity)).mp ht_le
        linarith
      have hmid : -t ^ 2 / 2 + t ^ 3 * L / 6 ≤ -(3 / 10 : ℝ) * t ^ 2 := by
        have h1 : t ^ 3 * L / 6 ≤ (t ^ 2 / 6) * (6 / 5) := by
          nlinarith [mul_le_mul_of_nonneg_left htL (sq_nonneg t)]
        linarith
      calc (((n - 1 : ℕ) : ℝ) / n) * (-t ^ 2 / 2 + t ^ 3 * L / 6)
          ≤ (((n - 1 : ℕ) : ℝ) / n) * (-(3 / 10 : ℝ) * t ^ 2) :=
            mul_le_mul_of_nonneg_left hmid (by positivity)
        _ ≤ (8 / 9 : ℝ) * (-(3 / 10 : ℝ) * t ^ 2) := by
            have hneg : 0 ≤ (3 / 10 : ℝ) * t ^ 2 := by positivity
            have := mul_le_mul_of_nonneg_right hnm1_div hneg
            linarith
        _ = -(4 / 15 : ℝ) * t ^ 2 := by ring
        _ ≤ -(t ^ 2 / 4) := by nlinarith [sq_nonneg t]
    have hab_diff : ∀ k ∈ Finset.range n,
        ‖a k - b k‖ ≤ L * (t ^ 3 / (6 * n) + t ^ 4 / (24 * n)) := fun k _ ↦ by
      have hrem2 : ‖((1 - t ^ 2 / (2 * n) : ℝ) : ℂ) - b k‖ ≤ t ^ 4 / (8 * n ^ 2) := by
        dsimp only [b]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine (abs_one_sub_sub_exp_neg_le (w := t ^ 2 / (2 * n)) (by positivity)).trans_eq ?_
        ring
      have hinv_term : t ^ 4 / (8 * n ^ 2) ≤ L * (t ^ 4 / (24 * n)) := by
        have h1 : t ^ 4 / (8 * n ^ 2) = (n : ℝ)⁻¹ * (t ^ 4 / (8 * n)) := by ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_right hinvn_le (by positivity)).trans_eq (by ring)
      calc ‖a k - b k‖
          ≤ ‖a k - ((1 - t ^ 2 / (2 * n) : ℝ) : ℂ)‖ +
              ‖((1 - t ^ 2 / (2 * n) : ℝ) : ℂ) - b k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ t ^ 3 * L / (6 * n) + t ^ 4 / (8 * n ^ 2) := add_le_add hrem1 hrem2
        _ ≤ t ^ 3 * L / (6 * n) + L * (t ^ 4 / (24 * n)) := add_le_add le_rfl hinv_term
        _ = L * (t ^ 3 / (6 * n) + t ^ 4 / (24 * n)) := by ring
    have hexp_prod : Complex.exp (-(t ^ 2 / 2)) = ∏ j ∈ Finset.range n, b j := by
      dsimp only [b]
      rw [Finset.prod_const, Finset.card_range, Complex.ofReal_exp, ← Complex.exp_nat_mul]
      have hnℂ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      congr 1; push_cast; field_simp [hnℂ]
    rw [div_le_iff₀ ht_pos, hexp_prod]
    have htele := norm_prod_sub_prod_le_sum_erase (Finset.range n) ha_le hb_le
    have hsum_le : (∑ k ∈ Finset.range n, (∏ j ∈ (Finset.range n).erase k, M j) * ‖a k - b k‖) ≤
        Real.exp (-(t ^ 2 / 4)) * (L * (t ^ 3 / 6 + t ^ 4 / 24)) := by
      have hterm : ∀ k ∈ Finset.range n,
          (∏ j ∈ (Finset.range n).erase k, M j) * ‖a k - b k‖ ≤
            Real.exp (-(t ^ 2 / 4)) * (L * (t ^ 3 / (6 * n) + t ^ 4 / (24 * n))) := fun k hk ↦
        mul_le_mul (hM_erase k hk) (hab_diff k hk) (norm_nonneg _) (Real.exp_nonneg _)
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hquad : t ^ 3 / 6 + t ^ 4 / 24 ≤ (t / 6 + t ^ 3 / 12) * t := by
      have hpos : 0 ≤ t ^ 2 * (t - 2) ^ 2 := by positivity
      linarith
    calc ‖(∏ j ∈ Finset.range n, a j) - ∏ j ∈ Finset.range n, b j‖
        ≤ ∑ k ∈ Finset.range n, (∏ j ∈ (Finset.range n).erase k, M j) * ‖a k - b k‖ := htele
      _ ≤ Real.exp (-(t ^ 2 / 4)) * (L * (t ^ 3 / 6 + t ^ 4 / 24)) := hsum_le
      _ ≤ Real.exp (-(t ^ 2 / 4)) * (L * ((t / 6 + t ^ 3 / 12) * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad hL_pos.le) (Real.exp_nonneg _)
      _ = L * (t / 6 + t ^ 3 / 12) * Real.exp (-(t ^ 2 / 4)) * t := by ring
  let g_dom (t : ℝ) : ℝ := L * (t / 6 + t ^ 3 / 12) * Real.exp (-(t ^ 2 / 4))
  have hg_cont : Continuous g_dom := by fun_prop
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
    refine hg_cont.integrableOn_Ioc.mono'
      ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hquot_le t ht
  have hesseen := abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval μS hT_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr hint_Ioc) x
  have hint_le_L : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤ L := by
    have hmono : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
        ∫ t in (0 : ℝ)..T, g_dom t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on hint_Ioc hg_cont.integrableOn_Ioc measurableSet_Ioc hquot_le
    refine hmono.trans ?_
    rw [show g_dom = fun t : ℝ ↦ (L / 6) * (t * Real.exp (-(t ^ 2 / 4))) +
        (L / 12) * (t ^ 3 * Real.exp (-(t ^ 2 / 4))) by ext t; dsimp [g_dom]; ring,
      intervalIntegral.integral_add
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _)
        (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    obtain ⟨hi1, hi3⟩ := intervalIntegral_mul_exp_neg_sq_div_four_le T
    linarith [mul_le_mul_of_nonneg_left hi1 (by positivity : 0 ≤ L / 6),
      mul_le_mul_of_nonneg_left hi3 (by positivity : 0 ≤ L / 12)]
  exact (hesseen.trans (add_le_add (mul_le_mul_of_nonneg_left hint_le_L (by positivity))
    le_rfl)).trans (sharp_berry_esseen_constant_calc hL_pos)

/-- **Sharp standardized i.i.d. Berry–Esseen inequality (pointwise)**: for mutually independent,
identically distributed real random variables `X : ℕ → Ω → ℝ` on `(Ω, P)` with
`Integrable (fun ω ↦ |X 0 ω| ^ 3) P`, positive variance `0 < Var[X 0; P]`, and sample size
`1 ≤ n`, every `x : ℝ` satisfies
`|P.real {(√Var[X 0; P] * √n)⁻¹ * ∑ j < n, (X j ω - P[X 0]) ≤ x} - Φ(x)| ≤
  (13 / 4) * E[|X 0 - P[X 0]| ^ 3] / ((√Var[X 0; P]) ^ 3 * √n)`. -/
theorem abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n)
    (x : ℝ) :
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (13 / 4 : ℝ) * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
  let μ0 : ℝ := P[X 0]
  let σ : ℝ := √Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hX0_int1 : Integrable (X 0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hX0_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |X 0 ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (X 0 ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  let Z : ℕ → Ω → ℝ := fun j ω ↦ σ⁻¹ * (X j ω - μ0)
  have hident_Z : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦
    (hident j).comp (measurable_const_mul _ |>.comp (measurable_sub_const μ0))
  have hint3_Z : Integrable (fun ω ↦ |Z 0 ω| ^ 3) P := by
    have hξ0 : Integrable (fun ω ↦ |X 0 ω - μ0| ^ 3) P :=
      ((hint3.add (integrable_const (|μ0| ^ 3))).const_mul 4).mono'
        ((continuous_abs.pow 3).measurable.comp_aemeasurable
          (hX0_aem.sub_const μ0)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
          exact abs_sub_pow_three_le_aux (X 0 ω) μ0)
    have hrew : (fun ω ↦ |Z 0 ω| ^ 3) = fun ω ↦ (σ ^ 3)⁻¹ * |X 0 ω - μ0| ^ 3 := by
      ext ω; dsimp [Z]; rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow, inv_pow]
    exact hrew.symm ▸ hξ0.const_mul _
  have hmean_Z : ∫ ω, Z 0 ω ∂P = 0 := by
    dsimp [Z, μ0]
    rw [integral_const_mul, integral_sub hX0_int1 (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hvar_Z : ∫ ω, Z 0 ω ^ 2 ∂P = 1 := by
    have hrew : (fun ω ↦ Z 0 ω ^ 2) = fun ω ↦ Var[X 0; P]⁻¹ * (X 0 ω - μ0) ^ 2 := by
      ext ω; dsimp [Z, σ]; rw [mul_pow, inv_pow, Real.sq_sqrt hvar.le]
    rw [hrew, integral_const_mul, ← variance_eq_integral hX0_aem]
    exact inv_mul_cancel₀ hvar.ne'
  have hind_Z : iIndepFun ((Finset.range n).restrict Z) P :=
    (hind.comp (fun _ u ↦ σ⁻¹ * (u - μ0))
      (fun _ ↦ (measurable_const_mul _).comp (measurable_sub_const _))).restrict (Finset.range n)
  have hcore := abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_of_normalized hn hind_Z
    (fun j _ ↦ hident_Z j) hint3_Z hmean_Z hvar_Z x
  have hset_eq : {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} =
      {ω | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Z j ω ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Z, μ0, σ, ← Finset.mul_sum]
    rw [← mul_assoc, mul_inv_rev]
  have hrhs : (13 / 4 : ℝ) * (∫ ω, |Z 0 ω| ^ 3 ∂P) / √(n : ℝ) =
      (13 / 4 : ℝ) * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
    have hrew : (fun ω ↦ |Z 0 ω| ^ 3) = fun ω ↦ (σ ^ 3)⁻¹ * |X 0 ω - μ0| ^ 3 := by
      ext ω; dsimp [Z]; rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow, inv_pow]
    rw [hrew, integral_const_mul]
    dsimp [σ, μ0]
    field_simp [(pow_pos hσ_pos 3).ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
  rw [hset_eq, ← hrhs]
  exact hcore

/-- **Sharp standardized i.i.d. Berry–Esseen rate (`sSup` form)**: supremum counterpart of
`ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp`. -/
theorem sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      (13 / 4 : ℝ) * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_sharp hind hident hint3 hvar hn x

end ProbabilityTheory
