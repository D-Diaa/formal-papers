/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.OneDimMembership
public import PaperLib.Analysis.PolydiscDirichletSpace.TorusParseval
public import PaperLib.Dynamics.Complex.BlaschkeProduct

import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.PartialDerivH1
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Finite Blaschke Products in One-Dimensional Dirichlet-Type Spaces

This module computes the exact unweighted $D_1(\mathbb{D})$ Dirichlet norm
$\|B\|_{D_1(\mathbb{D})}^2 = 1 + \deg B$ for finite Blaschke products, defines the boundary
zero-distance `Complex.blaschkeZeroDist`, establishes the uniform bound
$\|B\|_{D_p(\mathbb{D})}^2 \le C(p, N) \varepsilon(B)^{1 - p}$ for $1 \le p < \infty$, and
proves that no such uniform bound holds for $0 < p < 1$ whenever $N \ge 1$.

## Main declarations

* `Complex.tsum_mul_sq_blaschkeProduct_eq_card`
* `Complex.integral_norm_deriv_sq_blaschkeProduct_eq_card`
* `Complex.tsum_dirichlet1_blaschkeProduct_eq`
* `Complex.blaschkeZeroDist`
* `Complex.exists_const_dirichlet_blaschkeProduct_bound`
* `Complex.not_uniform_dirichlet_bound_blaschkeProduct_of_lt_one`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

private lemma integral_circleChar_mul_star_blaschke_eq_card (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    ∫ θ : AddCircle (1 : ℝ),
      ((PolydiscHardyCore.circleChar θ *
        deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)) *
        star (blaschkeProduct u A (PolydiscHardyCore.circleChar θ)))
      ∂PolydiscHardyCore.unitCircleMeasure = (A.card : ℂ) := by
  have heq : (fun θ : AddCircle (1 : ℝ) ↦
      (PolydiscHardyCore.circleChar θ *
        deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)) *
        star (blaschkeProduct u A (PolydiscHardyCore.circleChar θ))) =
      fun θ ↦ Complex.ofRealCLM ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ := by
    funext θ
    let z := PolydiscHardyCore.circleChar θ
    have hz : z ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (PolydiscHardyCore.norm_circleChar θ)
    have hB_inv : star (blaschkeProduct u A z) = (blaschkeProduct u A z)⁻¹ := by
      rw [Complex.star_def]
      exact eq_inv_of_mul_eq_one_right <| by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_blaschkeProduct_eq_one u hA hz,
          one_pow, Complex.ofReal_one]
    rw [hB_inv, ← div_eq_mul_inv]
    have hdiv : z * deriv (blaschkeProduct u A) z / blaschkeProduct u A z =
        (((A.map fun a ↦ poissonKernel 0 a z).sum : ℝ) : ℂ) := by
      clear hB_inv
      induction A using Multiset.induction_on with
      | empty =>
        have h0 : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
        simp [h0]
      | cons a s ih =>
        rw [isUnitDiscBlaschkeZeros_cons] at hA
        have ha := hA.1
        have hfa_an : AnalyticAt ℂ (blaschkeFactor a) z :=
          analyticOnNhd_blaschkeFactor a z fun h ↦
            TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
              (mem_sphere_zero_iff_norm.mp hz).le ha (by rw [h, sub_self])
        have hBs_diff : DifferentiableAt ℂ (blaschkeProduct u s) z :=
          differentiableAt_blaschkeProduct_of_mem_closedBall u hA.2 (sphere_subset_closedBall hz)
        have hfa_ne : blaschkeFactor a z ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_blaschkeFactor_eq_one ha hz]; exact one_ne_zero
        have hBs_ne : blaschkeProduct u s z ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_blaschkeProduct_eq_one u hA.2 hz]; exact one_ne_zero
        rw [show blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s from
            funext (blaschkeProduct_cons u a s),
          (hfa_an.differentiableAt.hasDerivAt.mul hBs_diff.hasDerivAt).deriv,
          Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add]
        have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_sphere_zero_iff_norm.mp hz).le ha
        have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha.ne (h ▸ mem_sphere_zero_iff_norm.mp hz)
        have hfa_d : HasDerivAt (blaschkeFactor a)
            ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
          rw [show blaschkeFactor a = fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w)
            from funext (blaschkeFactor_def a)]
          convert ((hasDerivAt_id z).sub_const a).fun_div
            (by simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ))
            hden using 1
          · rfl
          · rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp only [id_eq]; ring
        have hfac_eq : z * deriv (blaschkeFactor a) z / blaschkeFactor a z =
            (poissonKernel 0 a z : ℂ) := by
          rw [hfa_d.deriv, blaschkeFactor_def, poissonKernel_def]
          have hzc : z * starRingEnd ℂ z = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz,
              one_pow, Complex.ofReal_one]
          have hnz : (z - a) * (1 - starRingEnd ℂ a * z) = z * ((‖z - a‖ ^ 2 : ℝ) : ℂ) := by
            have hm : 1 - starRingEnd ℂ a * z = z * starRingEnd ℂ (z - a) := by
              calc 1 - starRingEnd ℂ a * z = z * starRingEnd ℂ z - z * starRingEnd ℂ a := by
                      rw [hzc]; ring
                _ = z * starRingEnd ℂ (z - a) := by rw [map_sub, mul_sub]
            rw [hm, ← mul_assoc, mul_comm (z - a) z, mul_assoc, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          have hz0 : z ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact one_ne_zero)
          simp only [sub_zero, mem_sphere_zero_iff_norm.mp hz, one_pow, Complex.ofReal_div,
            Complex.ofReal_sub, Complex.ofReal_one]
          calc z * ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) /
                ((z - a) / (1 - starRingEnd ℂ a * z))
              = z * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / ((z - a) * (1 - starRingEnd ℂ a * z)) := by
                  field_simp [hden, hza]
            _ = z * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (z * ((‖z - a‖ ^ 2 : ℝ) : ℂ)) := by rw [hnz]
            _ = _ := by rw [mul_div_mul_left _ _ hz0]
        have hsp : z * (deriv (blaschkeFactor a) z * blaschkeProduct u s z +
            blaschkeFactor a z * deriv (blaschkeProduct u s) z) /
            ((blaschkeFactor a * blaschkeProduct u s) z) =
            z * deriv (blaschkeFactor a) z / blaschkeFactor a z +
              z * deriv (blaschkeProduct u s) z / blaschkeProduct u s z := by
          dsimp only [Pi.mul_apply]; field_simp [hfa_ne, hBs_ne]
        rw [hsp, hfac_eq, ih hA.2]
    rw [hdiv, norm_deriv_blaschkeProduct_on_sphere u hA hz]; rfl
  have hint_norm : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖)
      PolydiscHardyCore.unitCircleMeasure := by
    have hB_an : AnalyticOnNhd ℂ (blaschkeProduct u A) (sphere (0 : ℂ) 1) :=
      (analyticOnNhd_blaschkeProduct u A).mono fun z hz ↦
        closedBall_subset_setOf_conj_mul_ne_one hA (sphere_subset_closedBall hz)
    have hB_cont := hB_an.deriv.continuousOn.comp_continuous PolydiscHardyCore.continuous_circleChar
      fun θ ↦ mem_sphere_zero_iff_norm.mpr (PolydiscHardyCore.norm_circleChar θ)
    exact hB_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [heq, Complex.ofRealCLM.integral_comp_comm hint_norm]
  change ((∫ θ : AddCircle (1 : ℝ),
      ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖
      ∂PolydiscHardyCore.unitCircleMeasure : ℝ) : ℂ) = (A.card : ℂ)
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  simp_rw [PolydiscHardyCore.circleChar_def]
  rw [integral_norm_deriv_blaschkeProduct_eq_card u hA, Complex.ofReal_natCast]

private lemma blaschkeProduct_exists_radius_gt_one (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) R) := by
  let M_A : ℝ := if h : A.toFinset.Nonempty then A.toFinset.sup' h norm else 0
  have hMA_lt : M_A < 1 := by
    dsimp [M_A]; split_ifs with h
    · rw [Finset.sup'_lt_iff]; intro a ha; exact hA a (Multiset.mem_toFinset.mp ha)
    · exact zero_lt_one
  have hMA_nn : 0 ≤ M_A := by
    dsimp [M_A]; split_ifs with h
    · exact (norm_nonneg _).trans (Finset.le_sup' norm h.choose_spec)
    · exact le_rfl
  let R : ℝ := if M_A = 0 then 2 else (1 + M_A⁻¹) / 2
  have hR_gt : 1 < R := by
    dsimp [R]; split_ifs with h0
    · norm_num
    · have hMA_pos : 0 < M_A := lt_of_le_of_ne hMA_nn (Ne.symm h0)
      linarith [(one_lt_inv₀ hMA_pos).mpr hMA_lt]
  refine ⟨R, hR_gt, (analyticOnNhd_blaschkeProduct u A).differentiableOn.mono ?_⟩
  intro z hz a ha
  have hle : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have ha_le : ‖a‖ ≤ M_A := by
      dsimp [M_A]; split_ifs with h
      · exact Finset.le_sup' norm (Multiset.mem_toFinset.mpr ha)
      · exact absurd ⟨a, Multiset.mem_toFinset.mpr ha⟩ h
    have hz_lt : ‖z‖ < R := mem_ball_zero_iff.mp hz
    by_cases h0 : M_A = 0
    · have : ‖a‖ = 0 := le_antisymm (h0 ▸ ha_le) (norm_nonneg _)
      rw [this, zero_mul]; exact zero_lt_one
    · have hMA_pos : 0 < M_A := lt_of_le_of_ne hMA_nn (Ne.symm h0)
      have hR_eq : R = (1 + M_A⁻¹) / 2 := by dsimp [R]; simp [h0]
      have hlt_inv : R < M_A⁻¹ := hR_eq ▸ by linarith [(one_lt_inv₀ hMA_pos).mpr hMA_lt]
      calc ‖a‖ * ‖z‖ ≤ M_A * R := mul_le_mul ha_le hz_lt.le (norm_nonneg _) hMA_nn
        _ < M_A * M_A⁻¹ := mul_lt_mul_of_pos_left hlt_inv hMA_pos
        _ = 1 := mul_inv_cancel₀ hMA_pos.ne'
  intro heq; rw [heq, norm_one] at hle; exact lt_irrefl 1 hle

private lemma blaschkeProduct_taylorCoeff_summable (u : Circle) {A : Multiset ℂ}
    {R : ℝ} (hR_gt : 1 < R) (hB : DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) R)) :
    (Summable fun k : ℕ ↦
        ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖) ∧
      Summable fun k : ℕ ↦
        (k : ℝ) * ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖ := by
  let ρ : ℝ := (1 + R) / 2
  have hρ_gt : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < R := by dsimp [ρ]; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hB.continuousOn.mono (closedBall_subset_ball hρ_lt))
  have hb_bd : ∀ k : ℕ,
      ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖ ≤ M * (ρ⁻¹) ^ k :=
    fun k ↦ (norm_iteratedDeriv_div_factorial_le_ball hB (by linarith) hρ_lt hM k).trans_eq
      (by rw [div_eq_mul_inv, inv_pow])
  refine ⟨((summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ hρ_gt)).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb_bd, ?_⟩
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ⁻¹) (by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_lt_one_of_one_lt₀ hρ_gt)
  refine (h1.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  calc (k : ℝ) * ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖
      ≤ (k : ℝ) * (M * (ρ⁻¹) ^ k) := mul_le_mul_of_nonneg_left (hb_bd k) (by positivity)
    _ = M * ((k : ℝ) ^ 1 * (ρ⁻¹) ^ k) := by rw [pow_one]; ring

/-- Finite Blaschke exact derivative-weighted Dirichlet norm:
`∑' m, (m + 1) * ‖b (m + 1)‖² = A.card`. -/
theorem tsum_mul_sq_blaschkeProduct_eq_card (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    (∑' m : ℕ, ((m : ℝ) + 1) *
      ‖iteratedDeriv (m + 1) (blaschkeProduct u A) 0 / (((m + 1).factorial : ℕ) : ℂ)‖ ^ 2) =
        (A.card : ℝ) := by
  let B := blaschkeProduct u A
  obtain ⟨R, hR_gt, hB_diffR⟩ := blaschkeProduct_exists_radius_gt_one u hA
  obtain ⟨hb_summ, hkb_summ⟩ := blaschkeProduct_taylorCoeff_summable u hR_gt hB_diffR
  let b : ℕ → ℂ := fun k ↦ iteratedDeriv k B 0 / ((k.factorial : ℕ) : ℂ)
  have hrep_B (θ : AddCircle (1 : ℝ)) :
      HasSum (fun k : ℕ ↦ b k * PolydiscHardyCore.circleChar θ ^ k)
        (B (PolydiscHardyCore.circleChar θ)) :=
    (hasSum_taylorSeries_on_ball hB_diffR (mem_ball_zero_iff.mpr
      (PolydiscHardyCore.norm_circleChar θ ▸ hR_gt))).congr_fun fun k ↦ by
      dsimp [b]; rw [sub_zero]; ring
  have hrep_dB (θ : AddCircle (1 : ℝ)) :
      HasSum (fun m : ℕ ↦ ((m : ℂ) + 1) * b (m + 1) * PolydiscHardyCore.circleChar θ ^ m)
        (deriv B (PolydiscHardyCore.circleChar θ)) :=
    (hasSum_taylorSeries_on_ball (hB_diffR.deriv isOpen_ball) (mem_ball_zero_iff.mpr
      (PolydiscHardyCore.norm_circleChar θ ▸ hR_gt))).congr_fun fun m ↦ by
      dsimp [b]; rw [deriv_taylorCoeff_eq, sub_zero]; ring
  have h_one (j : ℕ) :
      ∫ θ : AddCircle (1 : ℝ),
        (PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ)) *
          star (PolydiscHardyCore.circleChar θ ^ j) ∂PolydiscHardyCore.unitCircleMeasure =
      if 1 ≤ j then (j : ℂ) * b j else 0 := by
    let F (m : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
      ((m : ℂ) + 1) * b (m + 1) *
        (PolydiscHardyCore.circleChar θ ^ (m + 1) * star (PolydiscHardyCore.circleChar θ ^ j))
    have hsum_F (θ : AddCircle (1 : ℝ)) :
        HasSum (fun m ↦ F m θ)
          ((PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ)) *
            star (PolydiscHardyCore.circleChar θ ^ j)) :=
      (((hrep_dB θ).mul_left (PolydiscHardyCore.circleChar θ)).mul_right
        (star (PolydiscHardyCore.circleChar θ ^ j))).congr_fun fun m ↦ by
        dsimp [F]; rw [pow_succ]; ring
    have hF_int (m : ℕ) : Integrable (F m) PolydiscHardyCore.unitCircleMeasure :=
      (Continuous.mul continuous_const (Continuous.mul
        (PolydiscHardyCore.continuous_circleChar.pow _)
        (PolydiscHardyCore.continuous_circleChar.pow _).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF_bd : Summable fun m : ℕ ↦ ∫ θ, ‖F m θ‖ ∂PolydiscHardyCore.unitCircleMeasure := by
      have heq : (fun m : ℕ ↦ ∫ θ, ‖F m θ‖ ∂PolydiscHardyCore.unitCircleMeasure) =
          fun m : ℕ ↦ ((m : ℝ) + 1) * ‖b (m + 1)‖ := funext fun m ↦ by
        have hconst (θ : AddCircle (1 : ℝ)) : ‖F m θ‖ = ((m : ℝ) + 1) * ‖b (m + 1)‖ := by
          dsimp [F]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_pow,
            PolydiscHardyCore.norm_circleChar, one_pow, one_pow, mul_one, mul_one,
            show ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (m + 1)]
        simp_rw [hconst, integral_const, MeasureTheory.probReal_univ, one_smul]
      rw [heq]
      exact ((summable_nat_add_iff 1).mpr hkb_summ).congr fun k ↦ by rw [Nat.cast_add, Nat.cast_one]
    have htsum_eq : ∫ θ : AddCircle (1 : ℝ),
        (PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ)) *
          star (PolydiscHardyCore.circleChar θ ^ j) ∂PolydiscHardyCore.unitCircleMeasure =
        ∑' m : ℕ, ∫ θ, F m θ ∂PolydiscHardyCore.unitCircleMeasure := by
      simp_rw [← (hsum_F _).tsum_eq]
      exact (integral_tsum_of_summable_integral_norm hF_int hF_bd).symm
    rw [htsum_eq]
    have hterm (m : ℕ) : ∫ θ, F m θ ∂PolydiscHardyCore.unitCircleMeasure =
        if m + 1 = j then (j : ℂ) * b j else 0 := by
      dsimp [F]; rw [integral_const_mul]
      change _ * ∫ θ, (PolydiscHardyCore.circleChar θ ^ (m + 1)) *
        star (PolydiscHardyCore.circleChar θ ^ j) ∂_ = _
      rw [integral_circleChar_pow_mul_star_pow]; split_ifs with h <;> [subst h; skip] <;> simp
    simp_rw [hterm]
    rcases j with _ | m
    · simp
    · simp only [Nat.le_add_left, ite_true, Nat.add_right_cancel_iff]
      rw [tsum_eq_single m (fun k hk ↦ by split_ifs <;> simp_all)]; simp
  let G (j : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
    star (b j) * ((PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ)) *
      star (PolydiscHardyCore.circleChar θ ^ j))
  have hB_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ) :=
    PolydiscHardyCore.continuous_circleChar.mul
      ((hB_diffR.deriv isOpen_ball).continuousOn.comp_continuous
        PolydiscHardyCore.continuous_circleChar fun θ ↦ by
          rw [mem_ball_zero_iff, PolydiscHardyCore.norm_circleChar]; exact hR_gt)
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
  have hG_int (j : ℕ) : Integrable (G j) PolydiscHardyCore.unitCircleMeasure :=
    (Continuous.mul continuous_const (hB_cont.mul
      (PolydiscHardyCore.continuous_circleChar.pow _).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG_bd : Summable fun j : ℕ ↦ ∫ θ, ‖G j θ‖ ∂PolydiscHardyCore.unitCircleMeasure := by
    refine (hb_summ.mul_left C₀).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun j ↦ (integral_mono (hG_int j).norm (integrable_const _) fun θ ↦ by
        dsimp [G]
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_pow,
          PolydiscHardyCore.norm_circleChar, one_pow, mul_one, mul_comm ‖b j‖]
        exact mul_le_mul_of_nonneg_right (by simpa using hC₀ θ (mem_univ θ))
          (norm_nonneg _)).trans_eq (by
        rw [integral_const, MeasureTheory.probReal_univ, one_smul])
  have hG_sum (θ : AddCircle (1 : ℝ)) :
      HasSum (fun j ↦ G j θ)
        ((PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ)) *
          star (B (PolydiscHardyCore.circleChar θ))) :=
    (((hrep_B θ).star).mul_left _).congr_fun fun j ↦ by dsimp [G]; rw [map_mul]; ring
  have htot : ∫ θ : AddCircle (1 : ℝ),
      ((PolydiscHardyCore.circleChar θ * deriv B (PolydiscHardyCore.circleChar θ)) *
        star (B (PolydiscHardyCore.circleChar θ))) ∂PolydiscHardyCore.unitCircleMeasure =
      ∑' j : ℕ, ∫ θ, G j θ ∂PolydiscHardyCore.unitCircleMeasure := by
    simp_rw [← (hG_sum _).tsum_eq]
    exact (integral_tsum_of_summable_integral_norm hG_int hG_bd).symm
  rw [integral_circleChar_mul_star_blaschke_eq_card u hA] at htot
  simp_rw [show ∀ j : ℕ, ∫ θ, G j θ ∂PolydiscHardyCore.unitCircleMeasure =
      star (b j) * (if 1 ≤ j then (j : ℂ) * b j else 0) from
    fun j ↦ by dsimp [G]; rw [integral_const_mul]; congr 1; exact h_one j] at htot
  have hre := congrArg Complex.re htot
  have hjb_le (j : ℕ) : (j : ℝ) * ‖b j‖ ^ 2 ≤ (∑' k, ‖b k‖) * ((j : ℝ) * ‖b j‖) := by
    rw [← mul_assoc, sq, ← mul_assoc, mul_comm ((j : ℝ) * ‖b j‖) ‖b j‖]
    exact (mul_le_mul_of_nonneg_right
      (hb_summ.le_tsum j fun k _ ↦
        norm_nonneg (iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)))
      (mul_nonneg (Nat.cast_nonneg j) (norm_nonneg (b j)))).trans_eq
      (mul_assoc _ _ _).symm
  have hsum_c : Summable fun j : ℕ ↦ star (b j) * (if 1 ≤ j then (j : ℂ) * b j else 0) :=
    Summable.of_norm ((hkb_summ.mul_left (∑' k, ‖b k‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun j ↦ by
        rw [norm_mul, norm_star]; split_ifs
        · rw [norm_mul, Complex.norm_natCast, mul_comm ‖b j‖]
          have h1 := hjb_le j
          rwa [sq, ← mul_assoc] at h1
        · rw [norm_zero, mul_zero]
          exact mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
  rw [show ((A.card : ℂ)).re = (A.card : ℝ) by rw [← Complex.ofReal_natCast, Complex.ofReal_re],
    Complex.re_tsum hsum_c] at hre
  have hre_term : (fun j : ℕ ↦ (star (b j) * (if 1 ≤ j then (j : ℂ) * b j else 0)).re) =
      fun j : ℕ ↦ (j : ℝ) * ‖b j‖ ^ 2 := funext fun j ↦ by
    split_ifs with hj
    · rw [show star (b j) * ((j : ℂ) * b j) = ((j : ℂ) * (b j * star (b j))) by ring,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    · have hj0 : j = 0 := by omega
      subst hj0; simp
  rw [hre_term] at hre
  have hsum_r : Summable fun j : ℕ ↦ (j : ℝ) * ‖b j‖ ^ 2 :=
    (hkb_summ.mul_left (∑' k, ‖b k‖)).of_nonneg_of_le (fun _ ↦ by positivity) hjb_le
  rw [hsum_r.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add] at hre
  simpa [b, Nat.cast_add, Nat.cast_one] using hre.symm

private lemma integrable_norm_deriv_sq_blaschke (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    Integrable (fun z ↦ ‖deriv (blaschkeProduct u A) z‖ ^ 2) diskAreaMeasure := by
  have hB_an : AnalyticOnNhd ℂ (blaschkeProduct u A) (closedBall (0 : ℂ) 1) :=
    (analyticOnNhd_blaschkeProduct u A).mono (closedBall_subset_setOf_conj_mul_ne_one hA)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hB_an.deriv.continuousOn
  refine Integrable.of_bound (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (((hB_an.differentiableOn.mono ball_subset_closedBall).deriv
        isOpen_ball).continuousOn.norm.pow 2))
    (M ^ 2) (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM z (ball_subset_closedBall hz)) 2

/-- Exact unweighted area Dirichlet integral `∫ |B'|² dA = A.card` for finite Blaschke products. -/
theorem integral_norm_deriv_sq_blaschkeProduct_eq_card (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    ∫ z, ‖deriv (blaschkeProduct u A) z‖ ^ 2 ∂diskAreaMeasure = (A.card : ℝ) := by
  have hB_diff : DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_blaschkeProduct u A).differentiableOn.mono fun z hz ↦
      closedBall_subset_setOf_conj_mul_ne_one hA (ball_subset_closedBall hz)
  rw [integral_norm_deriv_sq_diskAreaMeasure_eq_tsum hB_diff
    (integrable_norm_deriv_sq_blaschke u hA), tsum_mul_sq_blaschkeProduct_eq_card u hA]

/-- Exact unweighted Dirichlet norm for finite Blaschke products:
`∑' k, (k + 1) * ‖b k‖² = 1 + A.card`. -/
theorem tsum_dirichlet1_blaschkeProduct_eq (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    (∑' k : ℕ, ((k : ℝ) + 1) *
      ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) =
        1 + (A.card : ℝ) := by
  let B := blaschkeProduct u A
  obtain ⟨R, hR_gt, hB_diffR⟩ := blaschkeProduct_exists_radius_gt_one u hA
  obtain ⟨hb_summ, hkb_summ⟩ := blaschkeProduct_taylorCoeff_summable u hR_gt hB_diffR
  let b : ℕ → ℂ := fun k ↦ iteratedDeriv k B 0 / ((k.factorial : ℕ) : ℂ)
  let M : ℝ := ∑' k : ℕ, ‖b k‖
  have hb2_summ : Summable fun k : ℕ ↦ ‖b k‖ ^ 2 :=
    (hb_summ.mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ calc
      ‖b k‖ ^ 2 = ‖b k‖ * ‖b k‖ := sq _
      _ ≤ M * ‖b k‖ := mul_le_mul_of_nonneg_right (hb_summ.le_tsum k fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)
  have hkb2_summ : Summable fun k : ℕ ↦ (k : ℝ) * ‖b k‖ ^ 2 :=
    (hkb_summ.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      rw [sq, ← mul_assoc, mul_comm ((k : ℝ) * ‖b k‖) ‖b k‖]
      exact mul_le_mul_of_nonneg_right (hb_summ.le_tsum k fun _ _ ↦ norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖b k‖ ^ 2) =
      fun k ↦ ‖b k‖ ^ 2 + (k : ℝ) * ‖b k‖ ^ 2 := funext fun k ↦ by ring
  rw [show (fun k : ℕ ↦ ((k : ℝ) + 1) *
      ‖iteratedDeriv k B 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) =
      fun k : ℕ ↦ ((k : ℝ) + 1) * ‖b k‖ ^ 2 from rfl, heq, Summable.tsum_add hb2_summ hkb2_summ,
    hkb2_summ.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add,
    show (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖b (m + 1)‖ ^ 2) = (A.card : ℝ) from by
      simpa only [b, B, Nat.cast_add, Nat.cast_one] using tsum_mul_sq_blaschkeProduct_eq_card u hA]
  congr 1
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  have hpars := integral_polydiscTorusMeasure_norm_sq_eq_tsum (n := 1)
    (g := fun θ ↦ B (PolydiscHardyCore.circleChar (θ 0)))
    (a := fun m ↦ b (m 0)) ((Equiv.summable_iff e).mpr hb_summ)
    (fun θ ↦ by
      have hmem : PolydiscHardyCore.circleChar (θ 0) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, PolydiscHardyCore.norm_circleChar]; exact hR_gt
      have h1 : HasSum (fun k : ℕ ↦ b k * PolydiscHardyCore.circleChar (θ 0) ^ k)
          (B (PolydiscHardyCore.circleChar (θ 0))) := by
        refine (hasSum_taylorSeries_on_ball hB_diffR hmem).congr_fun fun k ↦ ?_
        dsimp [b]; rw [sub_zero]; ring
      exact (e.hasSum_iff.mpr h1).congr_fun fun m ↦ by simp [e])
  have hlhs : ∫ θ : Fin 1 → AddCircle (1 : ℝ),
      ‖B (PolydiscHardyCore.circleChar (θ 0))‖ ^ 2 ∂polydiscTorusMeasure 1 = 1 := by
    have h1 : ∀ θ : Fin 1 → AddCircle (1 : ℝ),
        ‖B (PolydiscHardyCore.circleChar (θ 0))‖ ^ 2 = 1 := fun θ ↦ by
      rw [norm_blaschkeProduct_eq_one u hA
        (mem_sphere_zero_iff_norm.mpr (PolydiscHardyCore.norm_circleChar (θ 0))), one_pow]
    simp_rw [h1, integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [hlhs] at hpars
  change 1 = ∑' m : Fin 1 → ℕ, ‖b (e m)‖ ^ 2 at hpars
  rw [e.tsum_eq (fun k ↦ ‖b k‖ ^ 2)] at hpars
  exact hpars.symm

/-! ### Boundary Zero-Distance and $D_p(\mathbb{D})$ Bounds for Finite Blaschke Products -/

section BlaschkeZeroDistAndDp

/-- Boundary zero-distance $\varepsilon(A) = \min_{a \in A} (1 - \|a\|)$ for a finite Blaschke
zero multiset $A \subset \mathbb{D}$, defaulting to $1$ when $A = 0$. -/
@[expose] def blaschkeZeroDist (A : Multiset ℂ) : ℝ :=
  if h : A.toFinset.Nonempty then A.toFinset.inf' h (fun a ↦ 1 - ‖a‖) else 1

theorem blaschkeZeroDist_def (A : Multiset ℂ) :
    blaschkeZeroDist A =
      if h : A.toFinset.Nonempty then A.toFinset.inf' h (fun a ↦ 1 - ‖a‖) else 1 :=
  rfl

@[simp, grind =]
theorem blaschkeZeroDist_zero : blaschkeZeroDist 0 = 1 := by
  simp [blaschkeZeroDist_def]

@[simp, grind =]
theorem blaschkeZeroDist_singleton (a : ℂ) : blaschkeZeroDist {a} = 1 - ‖a‖ := by
  have hne : ({a} : Multiset ℂ).toFinset.Nonempty := ⟨a, by simp⟩
  rw [blaschkeZeroDist_def]; split_ifs
  simp

theorem blaschkeZeroDist_pos {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A) :
    0 < blaschkeZeroDist A := by
  rw [blaschkeZeroDist_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]; intro a ha
    linarith [hA a (Multiset.mem_toFinset.mp ha)]
  · exact zero_lt_one

theorem blaschkeZeroDist_le_one (A : Multiset ℂ) :
    blaschkeZeroDist A ≤ 1 := by
  rw [blaschkeZeroDist_def]
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact (Finset.inf'_le _ ha).trans (sub_le_self _ (norm_nonneg a))
  · exact le_rfl

theorem blaschkeZeroDist_le_one_sub_norm {A : Multiset ℂ} {a : ℂ} (ha : a ∈ A) :
    blaschkeZeroDist A ≤ 1 - ‖a‖ := by
  have ha' : a ∈ A.toFinset := Multiset.mem_toFinset.mpr ha
  rw [blaschkeZeroDist_def]; split_ifs with h
  · exact Finset.inf'_le _ ha'
  · exact absurd ⟨a, ha'⟩ h

theorem blaschkeZeroDist_cons_le_tail (a : ℂ) (s : Multiset ℂ) :
    blaschkeZeroDist (a ::ₘ s) ≤ blaschkeZeroDist s := by
  rw [blaschkeZeroDist_def]
  split_ifs with h1
  · rw [blaschkeZeroDist_def]; split_ifs with hs
    · rw [Finset.le_inf'_iff]
      intro b hb
      exact Finset.inf'_le (fun x ↦ 1 - ‖x‖)
        (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hb)))
    · obtain ⟨b, hb⟩ := h1
      exact (Finset.inf'_le _ hb).trans (sub_le_self _ (norm_nonneg b))
  · exact absurd ⟨a, Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a s)⟩ h1

theorem blaschkeZeroDist_replicate_zero_add {r : ℝ} (hr0 : 0 ≤ r) (m : ℕ) :
    blaschkeZeroDist (Multiset.replicate m (0 : ℂ) + {(r : ℂ)}) = 1 - r := by
  have hr_mem : (r : ℂ) ∈ Multiset.replicate m (0 : ℂ) + {(r : ℂ)} :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
  have hle : blaschkeZeroDist (Multiset.replicate m (0 : ℂ) + {(r : ℂ)}) ≤ 1 - r := by
    calc blaschkeZeroDist (Multiset.replicate m (0 : ℂ) + {(r : ℂ)})
        ≤ 1 - ‖(r : ℂ)‖ := blaschkeZeroDist_le_one_sub_norm hr_mem
      _ = 1 - r := by rw [Complex.norm_of_nonneg hr0]
  have hge : 1 - r ≤ blaschkeZeroDist (Multiset.replicate m (0 : ℂ) + {(r : ℂ)}) := by
    rw [blaschkeZeroDist_def]; split_ifs with hne
    · rw [Finset.le_inf'_iff]
      intro x hx
      rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with hx0 | hxr
      · rw [Multiset.eq_of_mem_replicate hx0, norm_zero, sub_zero]; linarith
      · rw [Multiset.mem_singleton.mp hxr, Complex.norm_of_nonneg hr0]
    · exact absurd ⟨(r : ℂ), Multiset.mem_toFinset.mpr hr_mem⟩ hne
  exact le_antisymm hle hge

private lemma iteratedDeriv_inv_one_sub_mul (c : ℂ) :
    ∀ (m : ℕ) {w : ℂ}, 1 - c * w ≠ 0 →
      iteratedDeriv m (fun z : ℂ ↦ (1 - c * z)⁻¹) w =
        ((m.factorial : ℕ) : ℂ) * c ^ m / (1 - c * w) ^ (m + 1)
  | 0, w, _ => by simp
  | m + 1, w, hw => by
    have hopen : IsOpen {z : ℂ | 1 - c * z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv m (fun z : ℂ ↦ (1 - c * z)⁻¹) =ᶠ[𝓝 w]
        fun z : ℂ ↦ ((m.factorial : ℕ) : ℂ) * c ^ m / (1 - c * z) ^ (m + 1) := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      exact iteratedDeriv_inv_one_sub_mul c m hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hbase : HasDerivAt (fun z : ℂ ↦ 1 - c * z) (-c) w := by
      convert ((hasDerivAt_id w).const_mul c).const_sub (1 : ℂ) using 1
      · rfl
      · simp
    have hpow : HasDerivAt (fun z : ℂ ↦ (1 - c * z) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (1 - c * w) ^ m * (-c)) w := by
      simpa [Nat.cast_add, Nat.cast_one] using hbase.fun_pow (m + 1)
    have hdiv := (hasDerivAt_const w (((m.factorial : ℕ) : ℂ) * c ^ m)).fun_div hpow
      (pow_ne_zero _ hw)
    rw [hdiv.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : (1 - c * w) ^ (m + 1) ≠ 0 := pow_ne_zero _ hw
    field_simp [hw, hne]
    ring

private lemma contDiffAt_inv_one_sub_mul_zero (c : ℂ) (n : ℕ) :
    ContDiffAt ℂ n (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 :=
  ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt).inv (by simp)

private lemma taylorCoeff_blaschkeFactor (a : ℂ) :
    (iteratedDeriv 0 (blaschkeFactor a) 0 / ((0 : ℕ).factorial : ℂ) = -a) ∧
      ∀ m : ℕ, iteratedDeriv (m + 1) (blaschkeFactor a) 0 / (((m + 1).factorial : ℕ) : ℂ) =
        (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) * (starRingEnd ℂ a) ^ m := by
  constructor
  · simp [blaschkeFactor_def]
  · intro m
    have hfun : blaschkeFactor a =
        (fun z : ℂ ↦ (-a) + z) * fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹ := by
      funext z; simp [blaschkeFactor_def, div_eq_mul_inv, add_comm, sub_eq_add_neg]
    have hcd1 : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ (-a) + z) 0 :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hcd2 : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) 0 :=
      contDiffAt_inv_one_sub_mul_zero (starRingEnd ℂ a) (m + 1)
    rw [hfun, iteratedDeriv_mul hcd1 hcd2, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range m,
        ((m + 1).choose (x + 1 + 1) : ℂ) *
          iteratedDeriv (x + 1 + 1) (fun z : ℂ ↦ (-a) + z) 0 *
          iteratedDeriv (m + 1 - (x + 1 + 1))
            (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) 0 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [iteratedDeriv_const_add (by omega) (-a), iteratedDeriv_fun_id_zero]
        simp
    rw [hrest, zero_add]
    have hi0 : iteratedDeriv 0 (fun z : ℂ ↦ (-a) + z) 0 = -a := by simp
    have hi1 : iteratedDeriv 1 (fun z : ℂ ↦ (-a) + z) 0 = 1 := by
      rw [iteratedDeriv_const_add (by omega) (-a), iteratedDeriv_fun_id_zero]; simp
    have hk0 : iteratedDeriv (m + 1 - 0) (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) 0 =
        (((m + 1).factorial : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (m + 1) := by
      simpa using iteratedDeriv_inv_one_sub_mul (starRingEnd ℂ a) (m + 1) (w := 0) (by simp)
    have hk1 : iteratedDeriv (m + 1 - 1) (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) 0 =
        ((m.factorial : ℕ) : ℂ) * (starRingEnd ℂ a) ^ m := by
      simpa using iteratedDeriv_inv_one_sub_mul (starRingEnd ℂ a) m (w := 0) (by simp)
    rw [hi0, hi1, hk0, hk1, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_mul, mul_one]
    have hfac : (((m + 1).factorial : ℕ) : ℂ) = (((m + 1 : ℕ) : ℂ)) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hns : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [pow_succ']
    calc ((((m + 1 : ℕ) : ℂ)) * ((m.factorial : ℂ) * starRingEnd ℂ a ^ m) +
            (-a) * (((m + 1).factorial : ℕ) * (starRingEnd ℂ a * starRingEnd ℂ a ^ m))) /
          ((m + 1).factorial : ℂ)
        = ((((m + 1).factorial : ℂ) * starRingEnd ℂ a ^ m) -
            ((m + 1).factorial : ℂ) * ((a * starRingEnd ℂ a) * starRingEnd ℂ a ^ m)) /
          ((m + 1).factorial : ℂ) := by rw [hfac]; ring
      _ = (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) * (starRingEnd ℂ a) ^ m := by
          rw [hns]; field_simp [hfac_ne]

private def taylorCoeffSeq (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m f 0 / ((m.factorial : ℕ) : ℂ)

private def wienerSeqNorm (c : ℕ → ℂ) : ℝ :=
  ∑' m : ℕ, ‖c m‖

private def dirichletSeqNormSq (p : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∑' m : ℕ, ((m : ℝ) + 1) ^ p * ‖c m‖ ^ 2

private def cauchyProductSeq (cf cg : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), cf m * cg (n - m)

private lemma taylorCoeffSeq_mul {f g : ℂ → ℂ} (hf : ∀ n : ℕ, ContDiffAt ℂ n f 0)
    (hg : ∀ n : ℕ, ContDiffAt ℂ n g 0) (n : ℕ) :
    taylorCoeffSeq (f * g) n = cauchyProductSeq (taylorCoeffSeq f) (taylorCoeffSeq g) n := by
  dsimp [taylorCoeffSeq, cauchyProductSeq]
  rw [iteratedDeriv_mul (hf n) (hg n), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hin
  have hn_ne : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hi_ne : ((i.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hni_ne : (((n - i).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_c : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast hchoose
  field_simp [hn_ne, hi_ne, hni_ne]
  rw [← hch_c]; ring

private lemma tsum_add_two_pow_mul_geometric_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 2) ^ k * t ^ j) ∧
      (∑' j : ℕ, ((j : ℝ) + 2) ^ k * t ^ j) ≤
        (2 : ℝ) ^ k * (k.factorial : ℝ) * (1 - t) ^ (-((k : ℝ) + 1)) := by
  have hx : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_of_nonneg ht0]
    exact ENNReal.ofReal_lt_one.mpr ht1
  have hfps := (one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum hx
  have hre := Complex.reCLM.hasSum hfps
  have hterm : (fun j : ℕ ↦
      Complex.reCLM (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ (Nat.choose (k + n) k : ℂ)) j fun _ ↦ (t : ℂ))) =
      fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * t ^ j := by
    funext j
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.reCLM_apply,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs : Complex.reCLM (1 / (1 - (t : ℂ)) ^ (k + 1)) = (1 - t) ^ (-((k : ℝ) + 1)) := by
    have h1 : 1 / (1 - (t : ℂ)) ^ (k + 1) = (((1 / (1 - t) ^ (k + 1) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.reCLM_apply, Complex.ofReal_re, Real.rpow_neg (by linarith),
      one_div, ← Real.rpow_natCast]
    norm_cast
  simp only [zero_add] at hre
  rw [hterm, hrhs] at hre
  have hbd : ∀ j : ℕ, ((j : ℝ) + 2) ^ k * t ^ j ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * ((Nat.choose (k + j) k : ℝ) * t ^ j) := fun j ↦ by
    have hnat : (j + 2) ^ k ≤ 2 ^ k * k.factorial * Nat.choose (k + j) k := by
      have h1 : j + 2 ≤ 2 * (j + 1) := by omega
      have h2 : (j + 1) ^ k ≤ (j + k).descFactorial k := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (j + 1) ^ k = ∏ _i ∈ Finset.range k, (j + 1) := by simp
          _ ≤ ∏ i ∈ Finset.range k, (j + k - i) :=
              Finset.prod_le_prod fun i hi ↦ by
                rw [Finset.mem_range] at hi; omega
      calc (j + 2) ^ k ≤ (2 * (j + 1)) ^ k := Nat.pow_le_pow_left h1 k
        _ = 2 ^ k * (j + 1) ^ k := mul_pow 2 (j + 1) k
        _ ≤ 2 ^ k * (j + k).descFactorial k := Nat.mul_le_mul_left _ h2
        _ = 2 ^ k * (k.factorial * Nat.choose (j + k) k) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = 2 ^ k * k.factorial * Nat.choose (k + j) k := by
            rw [Nat.add_comm j k, mul_assoc]
    have hreal : ((j : ℝ) + 2) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (Nat.choose (k + j) k : ℝ) :=
      by exact_mod_cast hnat
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hreal (pow_nonneg ht0 j)
  have hsumm : Summable fun j : ℕ ↦ ((j : ℝ) + 2) ^ k * t ^ j :=
    (hre.summable.mul_left ((2 : ℝ) ^ k * (k.factorial : ℝ))).of_nonneg_of_le
      (fun j ↦ mul_nonneg (pow_nonneg (by positivity) k) (pow_nonneg ht0 j)) hbd
  refine ⟨hsumm, ?_⟩
  calc ∑' j : ℕ, ((j : ℝ) + 2) ^ k * t ^ j
      ≤ ∑' j : ℕ, (2 : ℝ) ^ k * (k.factorial : ℝ) * ((Nat.choose (k + j) k : ℝ) * t ^ j) :=
        hsumm.tsum_le_tsum hbd (hre.summable.mul_left _)
    _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * (1 - t) ^ (-((k : ℝ) + 1)) := by
        rw [tsum_mul_left, hre.tsum_eq]

private noncomputable def blaschkeFactorConstant (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (Nat.floor p + 1) * (((Nat.floor p + 1).factorial : ℕ) : ℝ)

private lemma blaschkeFactorConstant_nonneg (p : ℝ) : 0 ≤ blaschkeFactorConstant p := by
  dsimp [blaschkeFactorConstant]; positivity

private lemma tsum_add_two_rpow_mul_geometric_le {p : ℝ} (hp : 1 ≤ p) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 2) ^ p * t ^ j) ∧
      (∑' j : ℕ, ((j : ℝ) + 2) ^ p * t ^ j) ≤
        blaschkeFactorConstant p * (1 - t) ^ (-(p + 1)) := by
  let k : ℕ := Nat.floor p
  let θ : ℝ := p - (k : ℝ)
  have hk_le : (k : ℝ) ≤ p := Nat.floor_le (by linarith)
  have hp_lt : p < (k : ℝ) + 1 := Nat.lt_floor_add_one p
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : 0 ≤ 1 - θ := by dsimp [θ]; linarith
  have hθ_sum : (1 - θ) + θ = 1 := by ring
  have hk_bd := tsum_add_two_pow_mul_geometric_le k ht0 ht1
  have hk1_bd := tsum_add_two_pow_mul_geometric_le (k + 1) ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  let A : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2) ^ k * t ^ j * (1 - t) ^ (k + 1)
  let B : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2) ^ (k + 1) * t ^ j * (1 - t) ^ (k + 2)
  have hpt : ∀ j : ℕ, ((j : ℝ) + 2) ^ p * t ^ j * (1 - t) ^ (p + 1) ≤
      (1 - θ) * A j + θ * B j := fun j ↦ by
    have hj2 : 0 < (j : ℝ) + 2 := by positivity
    have hA_nn : 0 ≤ A j := mul_nonneg (mul_nonneg (pow_nonneg hj2.le _) (pow_nonneg ht0 _))
      (pow_nonneg h1t.le _)
    have hB_nn : 0 ≤ B j := mul_nonneg (mul_nonneg (pow_nonneg hj2.le _) (pow_nonneg ht0 _))
      (pow_nonneg h1t.le _)
    have hgm := Real.geom_mean_le_arith_mean2_weighted hθ1 hθ0 hA_nn hB_nn hθ_sum
    have hlhs : A j ^ (1 - θ) * B j ^ θ = ((j : ℝ) + 2) ^ p * t ^ j * (1 - t) ^ (p + 1) := by
      dsimp [A, B]
      rw [Real.mul_rpow (mul_nonneg (pow_nonneg hj2.le _) (pow_nonneg ht0 _))
          (pow_nonneg h1t.le _),
        Real.mul_rpow (pow_nonneg hj2.le _) (pow_nonneg ht0 _),
        Real.mul_rpow (mul_nonneg (pow_nonneg hj2.le _) (pow_nonneg ht0 _))
          (pow_nonneg h1t.le _),
        Real.mul_rpow (pow_nonneg hj2.le _) (pow_nonneg ht0 _)]
      have hj_pow : (((j : ℝ) + 2) ^ k) ^ (1 - θ) * (((j : ℝ) + 2) ^ (k + 1)) ^ θ =
          ((j : ℝ) + 2) ^ p := by
        rw [← Real.rpow_natCast ((j : ℝ) + 2) k, ← Real.rpow_natCast ((j : ℝ) + 2) (k + 1),
          ← Real.rpow_mul hj2.le, ← Real.rpow_mul hj2.le, ← Real.rpow_add hj2]
        congr 1; dsimp [θ]; push_cast; ring
      have h1t_pow : ((1 - t) ^ (k + 1)) ^ (1 - θ) * ((1 - t) ^ (k + 2)) ^ θ =
          (1 - t) ^ (p + 1) := by
        rw [← Real.rpow_natCast (1 - t) (k + 1), ← Real.rpow_natCast (1 - t) (k + 2),
          ← Real.rpow_mul h1t.le, ← Real.rpow_mul h1t.le, ← Real.rpow_add h1t]
        congr 1; dsimp [θ]; push_cast; ring
      have ht_pow : (t ^ j) ^ (1 - θ) * (t ^ j) ^ θ = t ^ j := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · cases j with
          | zero => simp
          | succ m =>
            have h01 : 1 - θ ≠ 0 := by dsimp [θ]; linarith
            simp [zero_pow (Nat.succ_ne_zero m), Real.zero_rpow h01]
        · rw [← Real.rpow_add (pow_pos ht_pos j), hθ_sum, Real.rpow_one]
      calc (((j : ℝ) + 2) ^ k) ^ (1 - θ) * (t ^ j) ^ (1 - θ) * ((1 - t) ^ (k + 1)) ^ (1 - θ) *
            ((((j : ℝ) + 2) ^ (k + 1)) ^ θ * (t ^ j) ^ θ * ((1 - t) ^ (k + 2)) ^ θ)
          = ((((j : ℝ) + 2) ^ k) ^ (1 - θ) * (((j : ℝ) + 2) ^ (k + 1)) ^ θ) *
              ((t ^ j) ^ (1 - θ) * (t ^ j) ^ θ) *
              (((1 - t) ^ (k + 1)) ^ (1 - θ) * ((1 - t) ^ (k + 2)) ^ θ) := by ring
        _ = ((j : ℝ) + 2) ^ p * t ^ j * (1 - t) ^ (p + 1) := by rw [hj_pow, ht_pow, h1t_pow]
    exact hlhs ▸ hgm
  have hsum_AB : Summable fun j : ℕ ↦ ((1 - θ) * A j + θ * B j) * (1 - t) ^ (-(p + 1)) :=
    (((hk_bd.1.mul_right ((1 - t) ^ (k + 1))).mul_left (1 - θ)).add
      ((hk1_bd.1.mul_right ((1 - t) ^ (k + 2))).mul_left θ)).mul_right _
  have hpt_div : ∀ j : ℕ, ((j : ℝ) + 2) ^ p * t ^ j ≤
      ((1 - θ) * A j + θ * B j) * (1 - t) ^ (-(p + 1)) := fun j ↦ by
    have hmul : (1 - t) ^ (p + 1) * (1 - t) ^ (-(p + 1)) = 1 := by
      rw [← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero]
    calc ((j : ℝ) + 2) ^ p * t ^ j
        = (((j : ℝ) + 2) ^ p * t ^ j * (1 - t) ^ (p + 1)) * (1 - t) ^ (-(p + 1)) := by
          rw [mul_assoc, hmul, mul_one]
      _ ≤ ((1 - θ) * A j + θ * B j) * (1 - t) ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right (hpt j) (Real.rpow_nonneg h1t.le _)
  have hsumm : Summable fun j : ℕ ↦ ((j : ℝ) + 2) ^ p * t ^ j :=
    hsum_AB.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (pow_nonneg ht0 _)) hpt_div
  refine ⟨hsumm, ?_⟩
  have htsum_A : ∑' j : ℕ, A j ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    dsimp [A]; rw [tsum_mul_right]
    have hmul : (1 - t) ^ (-((k : ℝ) + 1)) * (1 - t) ^ (k + 1) = 1 := by
      rw [← Real.rpow_natCast (1 - t) (k + 1), ← Real.rpow_add h1t]
      simp [Real.rpow_zero]
    calc (∑' j : ℕ, ((j : ℝ) + 2) ^ k * t ^ j) * (1 - t) ^ (k + 1)
        ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ) * (1 - t) ^ (-((k : ℝ) + 1))) *
            (1 - t) ^ (k + 1) := mul_le_mul_of_nonneg_right hk_bd.2 (pow_nonneg h1t.le _)
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by rw [mul_assoc, hmul, mul_one]
  have htsum_B : ∑' j : ℕ, B j ≤ (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
    dsimp [B]; rw [tsum_mul_right]
    have hmul : (1 - t) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) * (1 - t) ^ (k + 2) = 1 := by
      rw [← Real.rpow_natCast (1 - t) (k + 2), ← Real.rpow_add h1t,
        show -(((k + 1 : ℕ) : ℝ) + 1) + ((k + 2 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
    calc (∑' j : ℕ, ((j : ℝ) + 2) ^ (k + 1) * t ^ j) * (1 - t) ^ (k + 2)
        ≤ ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
            (1 - t) ^ (-(((k + 1 : ℕ) : ℝ) + 1))) * (1 - t) ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hk1_bd.2 (pow_nonneg h1t.le _)
      _ = (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by rw [mul_assoc, hmul, mul_one]
  have hfac_mono : (2 : ℝ) ^ k * (k.factorial : ℝ) ≤
      (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
    have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    have hf : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos k)
    exact mul_le_mul h2 hf (by positivity) (by positivity)
  calc ∑' j : ℕ, ((j : ℝ) + 2) ^ p * t ^ j
      ≤ ∑' j : ℕ, ((1 - θ) * A j + θ * B j) * (1 - t) ^ (-(p + 1)) :=
        hsumm.tsum_le_tsum hpt_div hsum_AB
    _ = ((1 - θ) * ∑' j : ℕ, A j + θ * ∑' j : ℕ, B j) * (1 - t) ^ (-(p + 1)) := by
        rw [tsum_mul_right, Summable.tsum_add ((hk_bd.1.mul_right _).mul_left _)
          ((hk1_bd.1.mul_right _).mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ ((1 - θ) * blaschkeFactorConstant p + θ * blaschkeFactorConstant p) *
          (1 - t) ^ (-(p + 1)) := by
        dsimp [blaschkeFactorConstant, k]
        refine mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (htsum_A.trans hfac_mono) hθ1)
          (mul_le_mul_of_nonneg_left htsum_B hθ0)) (Real.rpow_nonneg h1t.le _)
    _ = blaschkeFactorConstant p * (1 - t) ^ (-(p + 1)) := by
        rw [← add_mul, hθ_sum, one_mul]

private lemma blaschkeFactor_wiener_and_dirichlet_le {p : ℝ} (hp : 1 ≤ p) {a : ℂ}
    (ha : ‖a‖ < 1) :
    Summable (fun m : ℕ ↦ ‖taylorCoeffSeq (blaschkeFactor a) m‖) ∧
      wienerSeqNorm (taylorCoeffSeq (blaschkeFactor a)) ≤ 3 ∧
      Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * ‖taylorCoeffSeq (blaschkeFactor a) m‖ ^ 2) ∧
      dirichletSeqNormSq p (taylorCoeffSeq (blaschkeFactor a)) ≤
        (1 + blaschkeFactorConstant p) * (1 - ‖a‖) ^ (1 - p) := by
  have htc := taylorCoeff_blaschkeFactor a
  have h0 : ‖taylorCoeffSeq (blaschkeFactor a) 0‖ = ‖a‖ := by
    simp [taylorCoeffSeq, blaschkeFactor_def]
  have hsucc (m : ℕ) : ‖taylorCoeffSeq (blaschkeFactor a) (m + 1)‖ =
      (1 - ‖a‖ ^ 2) * ‖a‖ ^ m := by
    dsimp [taylorCoeffSeq]; rw [htc.2 m, norm_mul, norm_pow, Complex.norm_conj]
    have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    rw [show (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1a]
  have hgp_w : Summable fun m : ℕ ↦ (1 - ‖a‖ ^ 2) * ‖a‖ ^ m :=
    (summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left (1 - ‖a‖ ^ 2)
  have hw_summ : Summable fun m : ℕ ↦ ‖taylorCoeffSeq (blaschkeFactor a) m‖ :=
    (summable_nat_add_iff 1).mp (hgp_w.congr fun m ↦ (hsucc m).symm)
  have hw_le : wienerSeqNorm (taylorCoeffSeq (blaschkeFactor a)) ≤ 3 := by
    dsimp [wienerSeqNorm]
    rw [hw_summ.tsum_eq_zero_add, h0, show (∑' m : ℕ, ‖taylorCoeffSeq (blaschkeFactor a) (m + 1)‖) =
        ∑' m : ℕ, (1 - ‖a‖ ^ 2) * ‖a‖ ^ m from tsum_congr hsucc,
      tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg a) ha]
    have h1a : 1 - ‖a‖ ≠ 0 := by linarith
    have heq : ‖a‖ + (1 - ‖a‖ ^ 2) * (1 - ‖a‖)⁻¹ = 1 + 2 * ‖a‖ := by
      field_simp [h1a]; ring
    rw [heq]; linarith
  have ht0 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg ‖a‖
  have ht1 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hgeo := tsum_add_two_rpow_mul_geometric_le hp ht0 ht1
  have hterm_dp (m : ℕ) : ((m + 1 : ℕ) + 1 : ℝ) ^ p *
      ‖taylorCoeffSeq (blaschkeFactor a) (m + 1)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * (((m : ℝ) + 2) ^ p * (‖a‖ ^ 2) ^ m) := by
    rw [hsucc m, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Nat.cast_add, Nat.cast_one,
      add_assoc, one_add_one_eq_two]
    ring
  have hdp_summ : Summable fun m : ℕ ↦
      ((m : ℝ) + 1) ^ p * ‖taylorCoeffSeq (blaschkeFactor a) m‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    exact (hgeo.1.mul_left ((1 - ‖a‖ ^ 2) ^ 2)).congr fun m ↦ (hterm_dp m).symm
  have hdp_le : dirichletSeqNormSq p (taylorCoeffSeq (blaschkeFactor a)) ≤
      (1 + blaschkeFactorConstant p) * (1 - ‖a‖) ^ (1 - p) := by
    dsimp [dirichletSeqNormSq]
    rw [hdp_summ.tsum_eq_zero_add]
    have ht0_term :
        ((0 : ℕ) + 1 : ℝ) ^ p * ‖taylorCoeffSeq (blaschkeFactor a) 0‖ ^ 2 = ‖a‖ ^ 2 := by
      simp [h0]
    have htsum_tail : (∑' m : ℕ, ((m + 1 : ℕ) + 1 : ℝ) ^ p *
        ‖taylorCoeffSeq (blaschkeFactor a) (m + 1)‖ ^ 2) =
        (1 - ‖a‖ ^ 2) ^ 2 * ∑' m : ℕ, ((m : ℝ) + 2) ^ p * (‖a‖ ^ 2) ^ m := by
      rw [← tsum_mul_left]; exact tsum_congr hterm_dp
    rw [ht0_term, htsum_tail]
    have h1t : 0 < 1 - ‖a‖ ^ 2 := by linarith
    have h1a : 0 < 1 - ‖a‖ := by linarith
    have h1a_le1 : 1 - ‖a‖ ≤ 1 := sub_le_self _ (norm_nonneg a)
    have hle_t : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by
      nlinarith [norm_nonneg a]
    have hpow_t : (1 - ‖a‖ ^ 2) ^ 2 * (1 - ‖a‖ ^ 2) ^ (-(p + 1)) = (1 - ‖a‖ ^ 2) ^ (1 - p) := by
      rw [← Real.rpow_natCast (1 - ‖a‖ ^ 2) 2, ← Real.rpow_add h1t]
      congr 1; ring
    have h1p_nonpos : 1 - p ≤ 0 := by linarith
    have hmono1 : (1 - ‖a‖ ^ 2) ^ (1 - p) ≤ (1 - ‖a‖) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos h1a hle_t h1p_nonpos
    have hmono0 : (1 : ℝ) ≤ (1 - ‖a‖) ^ (1 - p) := by
      simpa using Real.rpow_le_rpow_of_nonpos h1a h1a_le1 h1p_nonpos
    calc ‖a‖ ^ 2 + (1 - ‖a‖ ^ 2) ^ 2 * ∑' m : ℕ, ((m : ℝ) + 2) ^ p * (‖a‖ ^ 2) ^ m
        ≤ 1 + (1 - ‖a‖ ^ 2) ^ 2 * (blaschkeFactorConstant p * (1 - ‖a‖ ^ 2) ^ (-(p + 1))) :=
          add_le_add ht1.le (mul_le_mul_of_nonneg_left hgeo.2 (sq_nonneg _))
      _ = 1 + blaschkeFactorConstant p * (1 - ‖a‖ ^ 2) ^ (1 - p) := by
          rw [mul_left_comm, hpow_t]
      _ ≤ (1 - ‖a‖) ^ (1 - p) + blaschkeFactorConstant p * (1 - ‖a‖) ^ (1 - p) :=
          add_le_add hmono0 (mul_le_mul_of_nonneg_left hmono1 (blaschkeFactorConstant_nonneg p))
      _ = (1 + blaschkeFactorConstant p) * (1 - ‖a‖) ^ (1 - p) := by ring
  exact ⟨hw_summ, hw_le, hdp_summ, hdp_le⟩

private lemma sum_range_cauchy_le {u v : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ m ∈ Finset.range (n + 1), u m * v (n - m)) ≤
      (∑ m ∈ Finset.range N, u m) * (∑ k ∈ Finset.range N, v k) := by
  have hle_ite : ∀ n ∈ Finset.range N,
      (∑ m ∈ Finset.range (n + 1), u m * v (n - m)) =
        ∑ m ∈ Finset.range N, if m ≤ n then u m * v (n - m) else 0 := fun n hn ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext m
    simp only [Finset.mem_range, Finset.mem_filter]
    have hnN : n < N := Finset.mem_range.mp hn
    omega
  rw [Finset.sum_congr rfl hle_ite, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hmN : m < N := Finset.mem_range.mp hm
  have h1 : ∑ n ∈ Finset.range N, (if m ≤ n then u m * v (n - m) else 0) =
      u m * ∑ k ∈ Finset.range (N - m), v k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun n ↦ n - m) (fun k ↦ m + k)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hn; omega)
      (fun k _ ↦ Nat.add_sub_cancel_left m k)
      (fun n _ ↦ rfl)
  rw [h1]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N m))
      fun _ _ _ ↦ hv _) (hu m)

private lemma wienerSeqNorm_cauchyProduct_le {cf cg : ℕ → ℂ}
    (hf : Summable fun m : ℕ ↦ ‖cf m‖) (hg : Summable fun m : ℕ ↦ ‖cg m‖) :
    Summable (fun n : ℕ ↦ ‖cauchyProductSeq cf cg n‖) ∧
      wienerSeqNorm (cauchyProductSeq cf cg) ≤ wienerSeqNorm cf * wienerSeqNorm cg := by
  have hle : ∀ n : ℕ, ‖cauchyProductSeq cf cg n‖ ≤
      ∑ m ∈ Finset.range (n + 1), ‖cf m‖ * ‖cg (n - m)‖ := fun n ↦
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ norm_mul _ _)
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      (∑ m ∈ Finset.range (n + 1), ‖cf m‖ * ‖cg (n - m)‖) ≤
      wienerSeqNorm cf * wienerSeqNorm cg := fun N ↦
    (sum_range_cauchy_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) N).trans
      (mul_le_mul (hf.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
        (hg.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))
  have hsum_c : Summable fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), ‖cf m‖ * ‖cg (n - m)‖ :=
    summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun T ↦
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)))
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity).trans (hfin _)
  have hsum_n : Summable fun n : ℕ ↦ ‖cauchyProductSeq cf cg n‖ :=
    hsum_c.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have htsum_c : ∑' n : ℕ, (∑ m ∈ Finset.range (n + 1), ‖cf m‖ * ‖cg (n - m)‖) ≤
      wienerSeqNorm cf * wienerSeqNorm cg :=
    le_of_tendsto hsum_c.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)
  exact ⟨hsum_n, (hsum_n.tsum_le_tsum hle hsum_c).trans htsum_c⟩

private lemma summable_and_tsum_cauchyProduct_sq_le {x y : ℕ → ℝ}
    (hx0 : ∀ m, 0 ≤ x m) (hx : Summable x) (hy : Summable fun m ↦ y m ^ 2) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) ^ 2) ∧
      (∑' n : ℕ, (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) ^ 2) ≤
        (∑' m : ℕ, x m) ^ 2 * (∑' m : ℕ, y m ^ 2) := by
  have hcs (n : ℕ) : (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) ^ 2 ≤
      (∑' m : ℕ, x m) * ∑ m ∈ Finset.range (n + 1), x m * y (n - m) ^ 2 := by
    have heq : (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) =
        ∑ m ∈ Finset.range (n + 1), Real.sqrt (x m) * (Real.sqrt (x m) * y (n - m)) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hx0 m)]
    have hle := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
      (fun m ↦ Real.sqrt (x m)) (fun m ↦ Real.sqrt (x m) * y (n - m))
    have hs1 : ∑ m ∈ Finset.range (n + 1), Real.sqrt (x m) ^ 2 = ∑ m ∈ Finset.range (n + 1), x m :=
      Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hx0 m)
    have hs2 : ∑ m ∈ Finset.range (n + 1), (Real.sqrt (x m) * y (n - m)) ^ 2 =
        ∑ m ∈ Finset.range (n + 1), x m * y (n - m) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (hx0 m)]
    rw [heq]
    refine hle.trans ?_
    rw [hs1, hs2]
    exact mul_le_mul_of_nonneg_right (hx.sum_le_tsum _ fun m _ ↦ hx0 m)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hx0 m) (sq_nonneg _))
  have hfin (N : ℕ) : ∑ n ∈ Finset.range N, (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) ^ 2 ≤
      (∑' m : ℕ, x m) ^ 2 * (∑' m : ℕ, y m ^ 2) := by
    calc ∑ n ∈ Finset.range N, (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) ^ 2
        ≤ ∑ n ∈ Finset.range N,
            (∑' m : ℕ, x m) * ∑ m ∈ Finset.range (n + 1), x m * y (n - m) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hcs n
      _ = (∑' m : ℕ, x m) *
            ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), x m * y (n - m) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (∑' m : ℕ, x m) * ((∑ m ∈ Finset.range N, x m) * (∑ k ∈ Finset.range N, y k ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (sum_range_cauchy_le hx0 (fun _ ↦ sq_nonneg _) N) (tsum_nonneg hx0)
      _ ≤ (∑' m : ℕ, x m) * ((∑' m : ℕ, x m) * (∑' k : ℕ, y k ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hx.sum_le_tsum _ fun m _ ↦ hx0 m)
            (hy.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg hx0)) (tsum_nonneg hx0)
      _ = (∑' m : ℕ, x m) ^ 2 * (∑' m : ℕ, y m ^ 2) := by ring
  have hsum : Summable fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 1), x m * y (n - m)) ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun T ↦
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)))
        fun _ _ _ ↦ sq_nonneg _).trans (hfin _)
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)⟩

private lemma dirichletSeqNormSq_cauchyProduct_le {p : ℝ} (hp : 0 ≤ p) {cf cg : ℕ → ℂ}
    (hwf : Summable fun m : ℕ ↦ ‖cf m‖) (hwg : Summable fun m : ℕ ↦ ‖cg m‖)
    (hdf : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * ‖cf m‖ ^ 2)
    (hdg : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * ‖cg m‖ ^ 2) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * ‖cauchyProductSeq cf cg n‖ ^ 2) ∧
      dirichletSeqNormSq p (cauchyProductSeq cf cg) ≤
        2 ^ (p + 1) * (dirichletSeqNormSq p cf * wienerSeqNorm cg ^ 2 +
          wienerSeqNorm cf ^ 2 * dirichletSeqNormSq p cg) := by
  let xf : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (p / 2) * ‖cf m‖
  let yg : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (p / 2) * ‖cg m‖
  have hxf_sq : (fun m : ℕ ↦ xf m ^ 2) = fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * ‖cf m‖ ^ 2 :=
    funext fun m ↦ by
      dsimp [xf]; rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) + 1) ^ (p / 2)) 2,
        ← Real.rpow_mul (by positivity)]; ring_nf
  have hyg_sq : (fun m : ℕ ↦ yg m ^ 2) = fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * ‖cg m‖ ^ 2 :=
    funext fun m ↦ by
      dsimp [yg]; rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) + 1) ^ (p / 2)) 2,
        ← Real.rpow_mul (by positivity)]; ring_nf
  have h1 := summable_and_tsum_cauchyProduct_sq_le (x := fun m ↦ ‖cg m‖) (y := xf)
    (fun _ ↦ norm_nonneg _) hwg (hxf_sq ▸ hdf)
  have h2 := summable_and_tsum_cauchyProduct_sq_le (x := fun m ↦ ‖cf m‖) (y := yg)
    (fun _ ↦ norm_nonneg _) hwf (hyg_sq ▸ hdg)
  let A : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range (n + 1), ‖cg m‖ * xf (n - m)
  let B : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range (n + 1), ‖cf m‖ * yg (n - m)
  have hpt : ∀ n : ℕ, ((n : ℝ) + 1) ^ p * ‖cauchyProductSeq cf cg n‖ ^ 2 ≤
      2 ^ (p + 1) * (A n ^ 2 + B n ^ 2) := fun n ↦ by
    have hw_rpow : ((n : ℝ) + 1) ^ (p / 2) * ‖cauchyProductSeq cf cg n‖ ≤
        2 ^ (p / 2) * (A n + B n) := by
      have hA_eq : A n = ∑ m ∈ Finset.range (n + 1), xf m * ‖cg (n - m)‖ := by
        dsimp [A]
        rw [← Finset.sum_range_reflect (fun m ↦ xf m * ‖cg (n - m)‖) (n + 1)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hmn, mul_comm]
      rw [hA_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
      calc ((n : ℝ) + 1) ^ (p / 2) * ‖cauchyProductSeq cf cg n‖
          ≤ ((n : ℝ) + 1) ^ (p / 2) *
              ∑ m ∈ Finset.range (n + 1), ‖cf m‖ * ‖cg (n - m)‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _))
              (Real.rpow_nonneg (by positivity) _)
        _ = ∑ m ∈ Finset.range (n + 1),
              ((n : ℝ) + 1) ^ (p / 2) * (‖cf m‖ * ‖cg (n - m)‖) := Finset.mul_sum _ _ _
        _ ≤ ∑ m ∈ Finset.range (n + 1),
              2 ^ (p / 2) * (xf m * ‖cg (n - m)‖ + ‖cf m‖ * yg (n - m)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hsum_m : (n : ℝ) + 1 ≤ 2 * max ((m : ℝ) + 1) (((n - m : ℕ) : ℝ) + 1) := by
              have hcast : (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := by
                exact_mod_cast (Nat.add_sub_of_le hmn).symm
              linarith [le_max_left ((m : ℝ) + 1) (((n - m : ℕ) : ℝ) + 1),
                le_max_right ((m : ℝ) + 1) (((n - m : ℕ) : ℝ) + 1)]
            have hrpow_le : ((n : ℝ) + 1) ^ (p / 2) ≤
                2 ^ (p / 2) * (((m : ℝ) + 1) ^ (p / 2) + (((n - m : ℕ) : ℝ) + 1) ^ (p / 2)) := by
              calc ((n : ℝ) + 1) ^ (p / 2)
                  ≤ (2 * max ((m : ℝ) + 1) (((n - m : ℕ) : ℝ) + 1)) ^ (p / 2) :=
                    Real.rpow_le_rpow (by positivity) hsum_m (by linarith)
                _ = 2 ^ (p / 2) * (max ((m : ℝ) + 1) (((n - m : ℕ) : ℝ) + 1)) ^ (p / 2) :=
                    Real.mul_rpow (by positivity) (by positivity)
                _ ≤ 2 ^ (p / 2) *
                    (((m : ℝ) + 1) ^ (p / 2) + (((n - m : ℕ) : ℝ) + 1) ^ (p / 2)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
                    rcases le_total ((m : ℝ) + 1) (((n - m : ℕ) : ℝ) + 1) with hle | hle
                    · rw [max_eq_right hle]
                      linarith [Real.rpow_nonneg (by positivity : 0 ≤ (m : ℝ) + 1) (p / 2)]
                    · rw [max_eq_left hle]
                      linarith [Real.rpow_nonneg
                        (by positivity : 0 ≤ ((n - m : ℕ) : ℝ) + 1) (p / 2)]
            dsimp [xf, yg]
            calc ((n : ℝ) + 1) ^ (p / 2) * (‖cf m‖ * ‖cg (n - m)‖)
                ≤ (2 ^ (p / 2) * (((m : ℝ) + 1) ^ (p / 2) +
                    (((n - m : ℕ) : ℝ) + 1) ^ (p / 2))) * (‖cf m‖ * ‖cg (n - m)‖) :=
                  mul_le_mul_of_nonneg_right hrpow_le (by positivity)
              _ = 2 ^ (p / 2) * (((m : ℝ) + 1) ^ (p / 2) * ‖cf m‖ * ‖cg (n - m)‖ +
                    ‖cf m‖ * ((((n - m : ℕ) : ℝ) + 1) ^ (p / 2) * ‖cg (n - m)‖)) := by ring
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _))
      hw_rpow 2
    have hlhs_sq : (((n : ℝ) + 1) ^ (p / 2) * ‖cauchyProductSeq cf cg n‖) ^ 2 =
        ((n : ℝ) + 1) ^ p * ‖cauchyProductSeq cf cg n‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ (p / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have h2_sq : (2 ^ (p / 2)) ^ 2 * 2 = (2 : ℝ) ^ (p + 1) := by
      rw [← Real.rpow_natCast (2 ^ (p / 2)) 2, ← Real.rpow_mul (by positivity),
        Real.rpow_add zero_lt_two, Real.rpow_one]
      ring_nf
    calc ((n : ℝ) + 1) ^ p * ‖cauchyProductSeq cf cg n‖ ^ 2
        ≤ (2 ^ (p / 2) * (A n + B n)) ^ 2 := hlhs_sq ▸ hsq
      _ = (2 ^ (p / 2)) ^ 2 * (A n + B n) ^ 2 := by ring
      _ ≤ (2 ^ (p / 2)) ^ 2 * (2 * (A n ^ 2 + B n ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A n - B n)]) (sq_nonneg _)
      _ = 2 ^ (p + 1) * (A n ^ 2 + B n ^ 2) := by rw [← mul_assoc, h2_sq]
  have hsum_AB : Summable fun n : ℕ ↦ 2 ^ (p + 1) * (A n ^ 2 + B n ^ 2) :=
    (h1.1.add h2.1).mul_left (2 ^ (p + 1))
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * ‖cauchyProductSeq cf cg n‖ ^ 2 :=
    hsum_AB.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
      hpt
  refine ⟨hsum, ?_⟩
  have h1_le : ∑' n : ℕ, A n ^ 2 ≤ wienerSeqNorm cg ^ 2 * dirichletSeqNormSq p cf := by
    simpa [A, wienerSeqNorm, dirichletSeqNormSq, hxf_sq, mul_comm] using h1.2
  have h2_le : ∑' n : ℕ, B n ^ 2 ≤ wienerSeqNorm cf ^ 2 * dirichletSeqNormSq p cg := by
    simpa [B, wienerSeqNorm, dirichletSeqNormSq, hyg_sq] using h2.2
  calc dirichletSeqNormSq p (cauchyProductSeq cf cg)
      ≤ ∑' n : ℕ, 2 ^ (p + 1) * (A n ^ 2 + B n ^ 2) := hsum.tsum_le_tsum hpt hsum_AB
    _ = 2 ^ (p + 1) * ((∑' n : ℕ, A n ^ 2) + ∑' n : ℕ, B n ^ 2) := by
        rw [tsum_mul_left, Summable.tsum_add h1.1 h2.1]
    _ ≤ 2 ^ (p + 1) * (dirichletSeqNormSq p cf * wienerSeqNorm cg ^ 2 +
          wienerSeqNorm cf ^ 2 * dirichletSeqNormSq p cg) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ h2_le) (Real.rpow_nonneg (by positivity) _)
        linarith [h1_le]

private noncomputable def blaschkeDirichletConst (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => 2 ^ (p + 1) *
      (9 * blaschkeDirichletConst p N + ((3 : ℝ) ^ N) ^ 2 * (1 + blaschkeFactorConstant p))

private lemma blaschkeDirichletConst_pos {p : ℝ} (N : ℕ) :
    0 < blaschkeDirichletConst p N := by
  induction N with
  | zero => exact zero_lt_one
  | succ N ih =>
    dsimp [blaschkeDirichletConst]
    have hK := blaschkeFactorConstant_nonneg p
    positivity

private lemma blaschkeProduct_induct_bound {p : ℝ} (hp : 1 ≤ p) :
    ∀ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A →
      Summable (fun m : ℕ ↦ ‖taylorCoeffSeq (blaschkeProduct u A) m‖) ∧
      wienerSeqNorm (taylorCoeffSeq (blaschkeProduct u A)) ≤ (3 : ℝ) ^ A.card ∧
      Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * ‖taylorCoeffSeq (blaschkeProduct u A) m‖ ^ 2) ∧
      dirichletSeqNormSq p (taylorCoeffSeq (blaschkeProduct u A)) ≤
        blaschkeDirichletConst p A.card * blaschkeZeroDist A ^ (1 - p) := by
  intro u A hA
  induction A using Multiset.induction_on generalizing u with
  | empty =>
    have hconst : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
    have htc (m : ℕ) : taylorCoeffSeq (blaschkeProduct u 0) m = if m = 0 then (u : ℂ) else 0 := by
      dsimp [taylorCoeffSeq]; rw [hconst]; cases m with
      | zero => simp
      | succ k => simp [iteratedDeriv_const]
    have hw_summ : Summable fun m : ℕ ↦ ‖taylorCoeffSeq (blaschkeProduct u 0) m‖ :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun m hm ↦ by
        rw [Finset.mem_singleton] at hm
        rw [htc m, ite_eq_right hm, norm_zero]
    have hw_le : wienerSeqNorm (taylorCoeffSeq (blaschkeProduct u 0)) ≤
        (3 : ℝ) ^ (0 : Multiset ℂ).card := by
      dsimp [wienerSeqNorm]
      rw [tsum_eq_single 0 fun m hm ↦ by rw [htc m, ite_eq_right hm, norm_zero],
        htc 0, ite_eq_left rfl, Circle.norm_coe]
      norm_num
    have hd_summ : Summable fun m : ℕ ↦
        ((m : ℝ) + 1) ^ p * ‖taylorCoeffSeq (blaschkeProduct u 0) m‖ ^ 2 :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun m hm ↦ by
        rw [Finset.mem_singleton] at hm
        rw [htc m, ite_eq_right hm, norm_zero, sq, mul_zero, mul_zero]
    have hd_le : dirichletSeqNormSq p (taylorCoeffSeq (blaschkeProduct u 0)) ≤
        blaschkeDirichletConst p (0 : Multiset ℂ).card * blaschkeZeroDist 0 ^ (1 - p) := by
      dsimp [dirichletSeqNormSq, blaschkeDirichletConst]
      rw [tsum_eq_single 0 fun m hm ↦ by
        rw [htc m, ite_eq_right hm, norm_zero, sq, mul_zero, mul_zero],
        htc 0, ite_eq_left rfl, Circle.norm_coe]
      simp [blaschkeZeroDist_zero]
    exact ⟨hw_summ, hw_le, hd_summ, hd_le⟩
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    obtain ⟨hw_s, hw_s_le, hd_s, hd_s_le⟩ := ih u hA.2
    obtain ⟨hw_a, hw_a_le, hd_a, hd_a_le⟩ := blaschkeFactor_wiener_and_dirichlet_le hp hA.1
    have hprod_eq : blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s :=
      funext (blaschkeProduct_cons u a s)
    have hcd_a : ∀ n : ℕ, ContDiffAt ℂ n (blaschkeFactor a) 0 := fun n ↦ by
      have hfun : blaschkeFactor a =
          (fun z : ℂ ↦ z - a) * fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹ := by
        funext z; simp [blaschkeFactor_def, div_eq_mul_inv]
      rw [hfun]
      exact (contDiff_id.sub contDiff_const).contDiffAt.mul (contDiffAt_inv_one_sub_mul_zero _ n)
    have hcd_s : ∀ n : ℕ, ContDiffAt ℂ n (blaschkeProduct u s) 0 := fun n ↦
      (analyticOnNhd_blaschkeProduct u s 0
        (closedBall_subset_setOf_conj_mul_ne_one hA.2 (mem_closedBall_self zero_le_one))).contDiffAt
    have htc_eq : taylorCoeffSeq (blaschkeProduct u (a ::ₘ s)) =
        cauchyProductSeq (taylorCoeffSeq (blaschkeProduct u s))
          (taylorCoeffSeq (blaschkeFactor a)) := by
      funext n
      rw [hprod_eq, mul_comm (blaschkeFactor a), taylorCoeffSeq_mul hcd_s hcd_a n]
    have hw_prod := wienerSeqNorm_cauchyProduct_le hw_s hw_a
    have hd_prod := dirichletSeqNormSq_cauchyProduct_le (by linarith : 0 ≤ p) hw_s hw_a hd_s hd_a
    rw [← htc_eq] at hw_prod hd_prod
    have hε_pos : 0 < blaschkeZeroDist (a ::ₘ s) :=
      blaschkeZeroDist_pos ((isUnitDiscBlaschkeZeros_cons).mpr hA)
    have h1p_nonpos : 1 - p ≤ 0 := by linarith
    have hε_s : blaschkeZeroDist s ^ (1 - p) ≤ blaschkeZeroDist (a ::ₘ s) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hε_pos (blaschkeZeroDist_cons_le_tail a s) h1p_nonpos
    have hε_a : (1 - ‖a‖) ^ (1 - p) ≤ blaschkeZeroDist (a ::ₘ s) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hε_pos
        (blaschkeZeroDist_le_one_sub_norm (Multiset.mem_cons_self a s)) h1p_nonpos
    refine ⟨hw_prod.1, ?_, hd_prod.1, ?_⟩
    · calc wienerSeqNorm (taylorCoeffSeq (blaschkeProduct u (a ::ₘ s)))
          ≤ wienerSeqNorm (taylorCoeffSeq (blaschkeProduct u s)) *
              wienerSeqNorm (taylorCoeffSeq (blaschkeFactor a)) := hw_prod.2
        _ ≤ (3 : ℝ) ^ s.card * 3 := mul_le_mul hw_s_le hw_a_le
            (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
        _ = (3 : ℝ) ^ (a ::ₘ s).card := by rw [Multiset.card_cons, pow_succ]
    · have hw_a_sq : wienerSeqNorm (taylorCoeffSeq (blaschkeFactor a)) ^ 2 ≤ 9 := by
        have hnn : 0 ≤ wienerSeqNorm (taylorCoeffSeq (blaschkeFactor a)) :=
          tsum_nonneg fun _ ↦ norm_nonneg _
        nlinarith
      have hw_s_sq :
          wienerSeqNorm (taylorCoeffSeq (blaschkeProduct u s)) ^ 2 ≤ ((3 : ℝ) ^ s.card) ^ 2 :=
        pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hw_s_le 2
      have hd_s_bd : dirichletSeqNormSq p (taylorCoeffSeq (blaschkeProduct u s)) ≤
          blaschkeDirichletConst p s.card * blaschkeZeroDist (a ::ₘ s) ^ (1 - p) :=
        hd_s_le.trans (mul_le_mul_of_nonneg_left hε_s (blaschkeDirichletConst_pos _).le)
      have hd_a_bd : dirichletSeqNormSq p (taylorCoeffSeq (blaschkeFactor a)) ≤
          (1 + blaschkeFactorConstant p) * blaschkeZeroDist (a ::ₘ s) ^ (1 - p) :=
        hd_a_le.trans
          (mul_le_mul_of_nonneg_left hε_a (by linarith [blaschkeFactorConstant_nonneg p]))
      calc dirichletSeqNormSq p (taylorCoeffSeq (blaschkeProduct u (a ::ₘ s)))
          ≤ 2 ^ (p + 1) * (dirichletSeqNormSq p (taylorCoeffSeq (blaschkeProduct u s)) *
              wienerSeqNorm (taylorCoeffSeq (blaschkeFactor a)) ^ 2 +
              wienerSeqNorm (taylorCoeffSeq (blaschkeProduct u s)) ^ 2 *
                dirichletSeqNormSq p (taylorCoeffSeq (blaschkeFactor a))) := hd_prod.2
        _ ≤ 2 ^ (p + 1) *
              ((blaschkeDirichletConst p s.card * blaschkeZeroDist (a ::ₘ s) ^ (1 - p)) * 9 +
                ((3 : ℝ) ^ s.card) ^ 2 *
                  ((1 + blaschkeFactorConstant p) * blaschkeZeroDist (a ::ₘ s) ^ (1 - p))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hd_s_bd hw_a_sq (sq_nonneg _)
                (mul_nonneg (blaschkeDirichletConst_pos _).le
                  (Real.rpow_nonneg hε_pos.le _)))
              (mul_le_mul hw_s_sq hd_a_bd (tsum_nonneg fun _ ↦ by positivity) (by positivity)))
              (Real.rpow_nonneg (by positivity) _)
        _ = blaschkeDirichletConst p (a ::ₘ s).card * blaschkeZeroDist (a ::ₘ s) ^ (1 - p) := by
            rw [Multiset.card_cons, blaschkeDirichletConst]; ring

/-- Sharp one-variable finite Blaschke Dirichlet bound for `1 ≤ p`:
`‖B_{u, A}‖_{D_p(𝔻)}^2 ≤ C(p, N) * blaschkeZeroDist A ^ (1 - p)` whenever `A.card = N`. -/
theorem exists_const_dirichlet_blaschkeProduct_bound {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A → A.card = N →
        Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p *
          ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) ∧
        (∑' k : ℕ, ((k : ℝ) + 1) ^ p *
          ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) ≤
          C * blaschkeZeroDist A ^ (1 - p) := by
  refine ⟨blaschkeDirichletConst p N, blaschkeDirichletConst_pos N, fun u A hA hcard ↦ ?_⟩
  obtain ⟨_, _, hd_summ, hd_le⟩ := blaschkeProduct_induct_bound hp u A hA
  exact ⟨hd_summ, hcard ▸ hd_le⟩

private lemma blaschkeProduct_replicate_zero_add_eq (m : ℕ) (r : ℂ) :
    blaschkeProduct 1 (Multiset.replicate m (0 : ℂ) + {r}) =
      (fun w : ℂ ↦ w ^ m) * blaschkeFactor r := by
  funext w
  rw [blaschkeProduct_def, Circle.coe_one, one_mul, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_singleton,
    Multiset.prod_singleton, blaschkeFactor_zero]
  rfl

/-- Counterexample witness showing failure of the uniform `D_p` bound for `0 < p < 1` when `N ≥ 1`:
for `B_r(z) = z^(N - 1) * b_r(z)` (`0 ≤ r < 1`), the `(N - 1)`-th Taylor coefficient gives
`‖B_r‖_{D_p}^2 ≥ N^p * r^2`. -/
theorem dirichlet_blaschkeProduct_replicate_zero_add_ge {p : ℝ} (hp1 : p < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let A : Multiset ℂ := Multiset.replicate (N - 1) (0 : ℂ) + {(r : ℂ)}
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p *
        ‖iteratedDeriv k (blaschkeProduct 1 A) 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) ∧
      (N : ℝ) ^ p * r ^ 2 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ p *
        ‖iteratedDeriv k (blaschkeProduct 1 A) 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2 := by
  intro A
  let m : ℕ := N - 1
  have hA : IsUnitDiscBlaschkeZeros A := fun a ha ↦ by
    rcases Multiset.mem_add.mp ha with ha0 | har
    · rw [Multiset.eq_of_mem_replicate ha0, norm_zero]; exact zero_lt_one
    · rw [Multiset.mem_singleton.mp har, Complex.norm_of_nonneg hr0]; exact hr1
  obtain ⟨R, hR_gt, hB_diffR⟩ := blaschkeProduct_exists_radius_gt_one 1 hA
  obtain ⟨hb_summ, hkb_summ⟩ := blaschkeProduct_taylorCoeff_summable 1 hR_gt hB_diffR
  let b : ℕ → ℂ := fun k ↦ iteratedDeriv k (blaschkeProduct 1 A) 0 / ((k.factorial : ℕ) : ℂ)
  let M : ℝ := ∑' k : ℕ, ‖b k‖
  have hb2_summ : Summable fun k : ℕ ↦ ‖b k‖ ^ 2 :=
    (hb_summ.mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ calc
      ‖b k‖ ^ 2 = ‖b k‖ * ‖b k‖ := sq _
      _ ≤ M * ‖b k‖ := mul_le_mul_of_nonneg_right (hb_summ.le_tsum k fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)
  have hdp_summ : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * ‖b k‖ ^ 2 := by
    have hkb2 : Summable fun k : ℕ ↦ (k : ℝ) * ‖b k‖ ^ 2 :=
      (hkb_summ.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ calc
        (k : ℝ) * ‖b k‖ ^ 2 = ‖b k‖ * ((k : ℝ) * ‖b k‖) := by rw [sq]; ring
        _ ≤ M * ((k : ℝ) * ‖b k‖) := mul_le_mul_of_nonneg_right
            (hb_summ.le_tsum k fun j _ ↦
              norm_nonneg (iteratedDeriv j (blaschkeProduct 1 A) 0 / ((j.factorial : ℕ) : ℂ)))
            (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg (b k)))
    have hsum1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * ‖b k‖ ^ 2 :=
      (hkb2.add hb2_summ).congr fun k ↦ by ring
    refine hsum1.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrp : ((k : ℝ) + 1) ^ p ≤ ((k : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 hp1.le
    rw [Real.rpow_one] at hrp
    exact mul_le_mul_of_nonneg_right hrp (sq_nonneg _)
  have hbm : b m = -(r : ℂ) := by
    dsimp [b]
    rw [show A = Multiset.replicate m (0 : ℂ) + {(r : ℂ)} from rfl,
      blaschkeProduct_replicate_zero_add_eq m (r : ℂ)]
    have hcd1 : ContDiffAt ℂ m (fun w : ℂ ↦ w ^ m) 0 := (contDiff_id.pow m).contDiffAt
    have hcd2 : ContDiffAt ℂ m (blaschkeFactor (r : ℂ)) 0 := by
      have hfun : blaschkeFactor (r : ℂ) =
          (fun z : ℂ ↦ z - (r : ℂ)) * fun z : ℂ ↦ (1 - starRingEnd ℂ (r : ℂ) * z)⁻¹ := by
        funext z; simp [blaschkeFactor_def, div_eq_mul_inv]
      rw [hfun]
      exact (contDiff_id.sub contDiff_const).contDiffAt.mul (contDiffAt_inv_one_sub_mul_zero _ m)
    rw [iteratedDeriv_mul hcd1 hcd2, Finset.sum_eq_single m (fun i _ hi ↦ by
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi, Nat.cast_zero, mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h),
      iteratedDeriv_fun_pow_zero, ite_eq_left rfl, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_self, iteratedDeriv_zero, blaschkeFactor_def]
    have hfac_ne : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp only [zero_sub, mul_zero, sub_zero, div_one, mul_neg]
    field_simp [hfac_ne]
  refine ⟨hdp_summ, ?_⟩
  have hterm : ((m : ℝ) + 1) ^ p * ‖b m‖ ^ 2 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ p * ‖b k‖ ^ 2 :=
    hdp_summ.le_tsum m fun _ _ ↦ by positivity
  have hm1 : ((m : ℝ) + 1) = (N : ℝ) := by
    dsimp [m]; rw [Nat.cast_sub hN, Nat.cast_one]; ring
  rw [hm1, hbm, norm_neg, Complex.norm_of_nonneg hr0] at hterm
  exact hterm

/-- Failure of the uniform `D_p` Blaschke bound for `0 < p < 1` whenever `N ≥ 1`. -/
theorem not_uniform_dirichlet_bound_blaschkeProduct_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ C : ℝ, ∀ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A → A.card = N →
        (∑' k : ℕ, ((k : ℝ) + 1) ^ p *
          ‖iteratedDeriv k (blaschkeProduct u A) 0 / ((k.factorial : ℕ) : ℂ)‖ ^ 2) ≤
          C * blaschkeZeroDist A ^ (1 - p) := by
  rintro ⟨C, hC⟩
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  rcases le_or_gt C 0 with hC0 | hCpos
  · let A : Multiset ℂ := Multiset.replicate (N - 1) (0 : ℂ) + {((1 / 2 : ℝ) : ℂ)}
    have hA : IsUnitDiscBlaschkeZeros A := fun a ha ↦ by
      rcases Multiset.mem_add.mp ha with ha0 | har
      · rw [Multiset.eq_of_mem_replicate ha0, norm_zero]; exact zero_lt_one
      · rw [Multiset.mem_singleton.mp har, Complex.norm_of_nonneg (by norm_num)]; norm_num
    have hcard : A.card = N := by
      dsimp [A]
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
      omega
    have hge := (dirichlet_blaschkeProduct_replicate_zero_add_ge hp1 hN
      (r := 1 / 2) (by norm_num) (by norm_num)).2
    have hle := hC 1 A hA hcard
    have hpos_lhs : (0 : ℝ) < (N : ℝ) ^ p * (1 / 2 : ℝ) ^ 2 := by positivity
    have hnonpos_rhs : C * blaschkeZeroDist A ^ (1 - p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg (blaschkeZeroDist_pos hA).le _)
    linarith
  · let δ : ℝ := min (1 / 2) (((1 / (8 * C)) ^ (1 / (1 - p))))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    let r : ℝ := 1 - δ
    have hr0 : 1 / 2 ≤ r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    let A : Multiset ℂ := Multiset.replicate (N - 1) (0 : ℂ) + {(r : ℂ)}
    have hA : IsUnitDiscBlaschkeZeros A := fun a ha ↦ by
      rcases Multiset.mem_add.mp ha with ha0 | har
      · rw [Multiset.eq_of_mem_replicate ha0, norm_zero]; exact zero_lt_one
      · rw [Multiset.mem_singleton.mp har, Complex.norm_of_nonneg (by linarith)]; exact hr1
    have hcard : A.card = N := by
      dsimp [A]
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
      omega
    have hdist : blaschkeZeroDist A = δ := by
      have h := blaschkeZeroDist_replicate_zero_add (r := r) (by linarith) (N - 1)
      dsimp [A]
      rw [h]; dsimp [r]; ring
    have hge := (dirichlet_blaschkeProduct_replicate_zero_add_ge hp1 hN
      (by linarith) hr1).2
    have hle := hC 1 A hA hcard
    rw [hdist] at hle
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hN) hp0.le
    have hlow : (1 / 4 : ℝ) ≤ (N : ℝ) ^ p * r ^ 2 := by nlinarith
    have hδ_rpow : δ ^ (1 - p) ≤ 1 / (8 * C) := by
      calc δ ^ (1 - p) ≤ (((1 / (8 * C)) ^ (1 / (1 - p)))) ^ (1 - p) :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) h1p_pos.le
        _ = 1 / (8 * C) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1p_pos.ne', Real.rpow_one]
    have hup : C * δ ^ (1 - p) ≤ 1 / 8 := by
      calc C * δ ^ (1 - p) ≤ C * (1 / (8 * C)) := mul_le_mul_of_nonneg_left hδ_rpow hCpos.le
        _ = 1 / 8 := by field_simp [hCpos.ne']
    linarith

end BlaschkeZeroDistAndDp

end Complex
