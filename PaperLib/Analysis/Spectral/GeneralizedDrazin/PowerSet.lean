/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Douglas--Yang Power Exponent, Power Set, and Hyperinvariant Subspaces

Resolvent growth estimates, Neumann series expansions, the Douglas--Yang power exponent and power
set for quasinilpotent bounded linear operators on complex Banach spaces, similarity invariance,
hyperinvariant power submodules, and a nilpotent shear witness on `ℂ × ℂ`.

## Main declarations

* Resolvent and Neumann series: `ContinuousLinearMap.zero_mem_spectrum_of_isQuasinilpotent`,
  `ContinuousLinearMap.inv_norm_le_norm_resolvent`, `ContinuousLinearMap.one_lt_norm_resolvent`,
  `ContinuousLinearMap.tendsto_log_norm_resolvent`, `ContinuousLinearMap.commute_resolvent`,
  `ContinuousLinearMap.div_norm_add_le_norm_resolvent_apply`,
  `ContinuousLinearMap.hasSum_resolvent_of_isQuasinilpotent`,
  `ContinuousLinearMap.resolvent_mem_of_isClosed_subalgebra`.
* Power exponent, power set, and hyperinvariant subspaces: `ContinuousLinearMap.powerExponent`,
  `ContinuousLinearMap.powerSet`, `ContinuousLinearMap.powerExponent_conj`,
  `ContinuousLinearMap.powerSet_conj`, `ContinuousLinearMap.powerSubmodule`,
  `ContinuousLinearMap.exists_proper_nonzero_closed_hyperinvariant_of_powerSet`,
  `ContinuousLinearMap.powerSet_complexShear`,
  `ContinuousLinearMap.exists_proper_nonzero_closed_hyperinvariant_complexShear`.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

/-! ### 1. Resolvent bounds, Neumann series, and commutation for quasinilpotent operators -/

section Resolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Pointwise norm of the resolvent is bounded by operator norm times vector norm. -/
theorem norm_resolvent_apply_le (T : X →L[ℂ] X) (z : ℂ) (x : X) :
    ‖resolvent T z x‖ ≤ ‖resolvent T z‖ * ‖x‖ := le_opNorm (resolvent T z) x

/-- Any bounded operator commuting with `T` commutes with every resolvent `resolvent T z`. -/
theorem commute_resolvent {A T : X →L[ℂ] X} (hAT : Commute A T) (z : ℂ) :
    Commute A (resolvent T z) := by
  have h' := (Algebra.commute_algebraMap_right z A).sub_right hAT
  rw [resolvent]
  by_cases hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) z - T)
  · obtain ⟨u, hu⟩ := hu; rw [← hu] at h' ⊢; rw [Ring.inverse_unit]; exact h'.units_inv_right
  · rw [Ring.inverse_non_unit _ hu]; exact Commute.zero_right A

/-- The Douglas--Yang power exponent `limsup_{z → 0, z ≠ 0} log ‖R(z, T)x‖ / log ‖R(z, T)‖`. -/
noncomputable def powerExponent (T : X →L[ℂ] X) (x : X) : ℝ :=
  Filter.limsup (fun z : ℂ ↦ Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖) (𝓝[≠] 0)

theorem powerExponent_def (T : X →L[ℂ] X) (x : X) :
    powerExponent T x =
      Filter.limsup (fun z : ℂ ↦ Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖)
        (𝓝[≠] 0) := by rfl

/-- The Douglas--Yang power set of `T : X →L[ℂ] X` over nonzero vectors in `X`. -/
def powerSet (T : X →L[ℂ] X) : Set ℝ := {t : ℝ | ∃ x : X, x ≠ 0 ∧ powerExponent T x = t}

theorem powerSet_def (T : X →L[ℂ] X) :
    powerSet T = {t : ℝ | ∃ x : X, x ≠ 0 ∧ powerExponent T x = t} := by rfl

@[simp, grind =] theorem mem_powerSet_iff {T : X →L[ℂ] X} {t : ℝ} :
    t ∈ powerSet T ↔ ∃ x : X, x ≠ 0 ∧ powerExponent T x = t := Iff.rfl

/-- The power exponent of the zero vector vanishes. -/
@[simp] theorem powerExponent_zero (T : X →L[ℂ] X) : powerExponent T 0 = 0 := by
  rw [powerExponent_def]; simp [Real.log_zero, zero_div]

private lemma exists_norm_pow_le_half_pow {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (z : ℂ) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(z⁻¹ • T) ^ n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  have hA : gelfandRadius (z⁻¹ • T) < 1 / 2 := by
    rw [isQuasinilpotent_iff.mp (hT.smul z⁻¹)]; norm_num
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (z⁻¹ • T) hA; exact ⟨C, hC⟩

variable [CompleteSpace X]

private lemma sub_mul_resolvent_of_isQuasinilpotent {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) : (algebraMap ℂ (X →L[ℂ] X) z - T) * resolvent T z = 1 := by
  rw [resolvent, Ring.mul_inverse_cancel _ (hT.isUnit_smul_sub hz)]

/-- On a nontrivial complex Banach space, `0 ∈ spectrum ℂ T` for every quasinilpotent `T`. -/
theorem zero_mem_spectrum_of_isQuasinilpotent [Nontrivial X] {T : X →L[ℂ] X}
    (hT : IsQuasinilpotent T) : (0 : ℂ) ∈ spectrum ℂ T := by
  obtain ⟨z, hz⟩ := spectrum.nonempty T
  rwa [← Set.mem_singleton_iff.mp (isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hT hz)]

/-- Lower bound `‖z‖⁻¹ ≤ ‖resolvent T z‖` (`z ≠ 0`) for quasinilpotent `T` on nontrivial `X`. -/
theorem inv_norm_le_norm_resolvent [Nontrivial X] {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) : ‖z‖⁻¹ ≤ ‖resolvent T z‖ := by
  by_contra! hlt
  have hnorm : ‖z • resolvent T z‖ < 1 := by
    rw [norm_smul]; exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hz)).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz))
  have hfac : (algebraMap ℂ (X →L[ℂ] X) z - T) * (1 - z • resolvent T z) = -T := by
    rw [mul_sub, mul_one, mul_smul_comm, sub_mul_resolvent_of_isQuasinilpotent hT hz,
      Algebra.algebraMap_eq_smul_one, sub_sub_cancel_left]
  exact (spectrum.not_isUnit_of_zero_mem ℂ (zero_mem_spectrum_of_isQuasinilpotent hT))
    ((IsUnit.neg_iff T).mp
      (hfac ▸ (hT.isUnit_smul_sub hz).mul (isUnit_one_sub_of_norm_lt_one hnorm)))

/-- For quasinilpotent `T` on nontrivial `X`, `1 < ‖resolvent T z‖` when `0 < ‖z‖ < 1`. -/
theorem one_lt_norm_resolvent [Nontrivial X] {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) : 1 < ‖resolvent T z‖ :=
  ((one_lt_inv₀ hz0).mpr hz1).trans_le (inv_norm_le_norm_resolvent hT (norm_pos_iff.mp hz0))

private lemma tendsto_log_inv_norm_nhdsNE_zero :
    Tendsto (fun z : ℂ ↦ Real.log ‖z‖⁻¹) (𝓝[≠] 0) atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)

/-- For quasinilpotent `T` on nontrivial `X`, `log ‖resolvent T z‖ → +∞` as `z → 0` (`z ≠ 0`). -/
theorem tendsto_log_norm_resolvent [Nontrivial X] {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) :
    Tendsto (fun z : ℂ ↦ Real.log ‖resolvent T z‖) (𝓝[≠] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_log_inv_norm_nhdsNE_zero
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr hz)) (inv_norm_le_norm_resolvent hT hz)

/-- Pointwise lower bound `‖x‖ / (‖z‖ + ‖T‖) ≤ ‖resolvent T z x‖` for quasinilpotent `T`. -/
theorem div_norm_add_le_norm_resolvent_apply {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) (x : X) : ‖x‖ / (‖z‖ + ‖T‖) ≤ ‖resolvent T z x‖ := by
  refine (div_le_iff₀ (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (norm_nonneg T))).mpr ?_
  have hid : z • resolvent T z x - T (resolvent T z x) = x := by
    have h := congrArg (fun f : X →L[ℂ] X ↦ f x) (sub_mul_resolvent_of_isQuasinilpotent hT hz)
    rwa [Algebra.algebraMap_eq_smul_one, _root_.mul_apply_eq_comp, sub_apply, smul_apply,
      show (1 : X →L[ℂ] X) (resolvent T z x) = resolvent T z x from rfl,
      show (1 : X →L[ℂ] X) x = x from rfl] at h
  calc
    ‖x‖ = ‖z • resolvent T z x - T (resolvent T z x)‖ := by rw [hid]
    _ ≤ ‖z‖ * ‖resolvent T z x‖ + ‖T‖ * ‖resolvent T z x‖ :=
          (norm_sub_le _ _).trans (by rw [norm_smul]; gcongr; exact le_opNorm T _)
    _ = ‖resolvent T z x‖ * (‖z‖ + ‖T‖) := by ring

/-- Neumann series expansion of `resolvent T z` for quasinilpotent `T` and `z ≠ 0`. -/
theorem hasSum_resolvent_of_isQuasinilpotent {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • T ^ n) (resolvent T z) := by
  let A : X →L[ℂ] X := z⁻¹ • T
  obtain ⟨C, hC⟩ := exists_norm_pow_le_half_pow hT z
  have hsumA : Summable (fun n : ℕ ↦ A ^ n) :=
    .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) hC
  have hinv : (algebraMap ℂ (X →L[ℂ] X) z - T) * (z⁻¹ • ∑' n : ℕ, A ^ n) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, show z • (1 : X →L[ℂ] X) - T = z • (1 - A) by
      simp only [A, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul],
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz,
      hsumA.one_sub_mul_tsum_pow, one_smul]
  rw [(hT.isUnit_smul_sub hz).mul_right_inj.mp
    ((sub_mul_resolvent_of_isQuasinilpotent hT hz).trans hinv.symm)]
  exact (hsumA.hasSum.const_smul z⁻¹).congr_fun fun n ↦ by
    simp only [A, smul_pow, inv_pow, smul_smul, pow_succ', mul_inv_rev, mul_comm (z ^ n)⁻¹ z⁻¹]

/-- Pointwise Neumann series expansion of `resolvent T z x` for quasinilpotent `T` and `z ≠ 0`. -/
theorem hasSum_resolvent_apply_of_isQuasinilpotent {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) (x : X) :
    HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • (T ^ n) x) (resolvent T z x) :=
  ((hasSum_resolvent_of_isQuasinilpotent hT hz).map (apply ℂ X x) (apply ℂ X x).continuous
    ).congr_fun fun _ ↦ by simp [apply_apply]

/-- Summability and norm upper bound from the Neumann series of a quasinilpotent operator. -/
theorem norm_resolvent_le_tsum_norm_pow {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) :
    Summable (fun n : ℕ ↦ ‖T ^ n‖ / ‖z‖ ^ (n + 1)) ∧
      ‖resolvent T z‖ ≤ ∑' n : ℕ, ‖T ^ n‖ / ‖z‖ ^ (n + 1) := by
  obtain ⟨C, hC⟩ := exists_norm_pow_le_half_pow hT z
  have hnorm : ∀ n : ℕ, ‖(z ^ (n + 1))⁻¹ • T ^ n‖ = ‖T ^ n‖ / ‖z‖ ^ (n + 1) := fun n ↦ by
    rw [norm_smul, norm_inv, norm_pow, inv_mul_eq_div]
  have hsumm : Summable (fun n : ℕ ↦ ‖T ^ n‖ / ‖z‖ ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [show ‖T ^ n‖ / ‖z‖ ^ (n + 1) = ‖z‖⁻¹ * ‖(z⁻¹ • T) ^ n‖ by
        simp only [smul_pow, norm_smul, norm_inv, norm_pow, pow_succ', mul_inv_rev, div_eq_mul_inv]
        ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC n) (inv_nonneg.mpr (norm_nonneg z)))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (‖z‖⁻¹ * C))
  exact ⟨hsumm, (hasSum_resolvent_of_isQuasinilpotent hT hz).tsum_eq ▸ funext hnorm ▸
    norm_tsum_le_tsum_norm (by simpa only [hnorm] using hsumm)⟩

/-- If `S` is a closed subalgebra of `X →L[ℂ] X` containing quasinilpotent `T`, then
`resolvent T z ∈ S` for every nonzero `z : ℂ`. -/
theorem resolvent_mem_of_isClosed_subalgebra {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {S : Subalgebra ℂ (X →L[ℂ] X)} (hS : IsClosed (S : Set (X →L[ℂ] X)))
    (hTS : T ∈ S) {z : ℂ} (hz : z ≠ 0) : resolvent T z ∈ S :=
  hS.mem_of_tendsto (hasSum_resolvent_of_isQuasinilpotent hT hz).tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ S.sum_mem fun n _ ↦ S.smul_mem (S.pow_mem hTS n) _)

end Resolvent

/-! ### 2. Douglas--Yang power exponent, power set, and hyperinvariant submodules -/

private lemma limsup_le_of_eventually_le_add_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    {u v h : α → ℝ} (hle : ∀ᶠ z in l, u z ≤ v z + h z) (hh : Tendsto h l (𝓝 0))
    (hu_ge : l.IsBoundedUnder (· ≥ ·) u) (hv_le : l.IsBoundedUnder (· ≤ ·) v) :
    Filter.limsup u l ≤ Filter.limsup v l := by
  refine le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le (Filter.IsBoundedUnder.isCoboundedUnder_le hu_ge) ?_
  filter_upwards [hle, Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
    hv_le, hh.eventually_lt_const (half_pos hε)] with z hzu hzv hzh; linarith

private lemma limsup_add_of_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot] {u h : α → ℝ}
    (hh : Tendsto h l (𝓝 0)) (hu_le : l.IsBoundedUnder (· ≤ ·) u)
    (hu_ge : l.IsBoundedUnder (· ≥ ·) u) :
    Filter.limsup (fun z ↦ u z + h z) l = Filter.limsup u l := by
  obtain ⟨M, hM⟩ := hu_le; obtain ⟨m, hm⟩ := hu_ge
  have hh_neg : Tendsto (fun z ↦ -h z) l (𝓝 0) := by simpa using hh.neg
  refine le_antisymm
    (limsup_le_of_eventually_le_add_tendsto_zero (.of_forall fun _ ↦ le_rfl) hh
      (Filter.isBoundedUnder_of_eventually_ge (a := m - 1) <| by
        filter_upwards [Filter.eventually_map.mp hm, hh_neg.eventually_le_const zero_lt_one] with
          z hzm h1; linarith) ⟨M, hM⟩)
    (limsup_le_of_eventually_le_add_tendsto_zero (.of_forall fun _ ↦ by linarith) hh_neg ⟨m, hm⟩
      (Filter.isBoundedUnder_of_eventually_le (a := M + 1) <| by
        filter_upwards [Filter.eventually_map.mp hM, hh.eventually_le_const zero_lt_one] with
          z hzM h1; exact add_le_add hzM h1))

private lemma eventually_norm_lt_one_nhdsNE_zero : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 :=
  Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one))
    fun _ h ↦ by simpa [Metric.mem_ball, dist_zero_right] using h

section PowerExponentProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma tendsto_const_div_log_norm_resolvent [Nontrivial X] {T : X →L[ℂ] X}
    (hT : IsQuasinilpotent T) (c : ℝ) :
    Tendsto (fun z : ℂ ↦ c / Real.log ‖resolvent T z‖) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_log_norm_resolvent hT)

private lemma eventually_one_le_log_norm_resolvent [Nontrivial X] {T : X →L[ℂ] X}
    (hT : IsQuasinilpotent T) : ∀ᶠ z : ℂ in 𝓝[≠] 0, (1 : ℝ) ≤ Real.log ‖resolvent T z‖ :=
  (tendsto_log_norm_resolvent hT).eventually_ge_atTop 1

private lemma norm_resolvent_apply_pos {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {z : ℂ} (hz : z ≠ 0) {x : X} (hx : x ≠ 0) : 0 < ‖resolvent T z x‖ :=
  (div_pos (norm_pos_iff.mpr hx) (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz)
    (norm_nonneg T))).trans_le (div_norm_add_le_norm_resolvent_apply hT hz x)

private lemma eventually_powerQuot_bounds [Nontrivial X] {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {x : X} (hx : x ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0,
      Real.log (‖x‖ / (1 + ‖T‖)) / Real.log ‖resolvent T z‖ ≤
          Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖ ∧
        Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖ ≤
          1 + Real.log ‖x‖ / Real.log ‖resolvent T z‖ := by
  filter_upwards [self_mem_nhdsWithin, eventually_norm_lt_one_nhdsNE_zero,
    eventually_one_le_log_norm_resolvent hT] with z hz hz1 hlog1
  have hzT : 0 < ‖z‖ + ‖T‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (norm_nonneg T)
  have hlog_pos : 0 < Real.log ‖resolvent T z‖ := zero_lt_one.trans_le hlog1
  have hres_pos := (inv_pos.mpr (norm_pos_iff.mpr hz)).trans_le (inv_norm_le_norm_resolvent hT hz)
  have hlow : ‖x‖ / (1 + ‖T‖) ≤ ‖resolvent T z x‖ :=
    (div_le_div_of_nonneg_left (norm_nonneg x) hzT (by linarith)).trans
      (div_norm_add_le_norm_resolvent_apply hT hz x)
  have hupp : Real.log ‖resolvent T z x‖ ≤ Real.log ‖resolvent T z‖ + Real.log ‖x‖ := by
    rw [← Real.log_mul hres_pos.ne' (norm_ne_zero_iff.mpr hx)]
    exact Real.log_le_log (norm_resolvent_apply_pos hT hz hx) (norm_resolvent_apply_le T z x)
  refine ⟨div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (norm_pos_iff.mpr hx) (by positivity)) hlow) hlog_pos.le, ?_⟩
  rw [← div_self hlog_pos.ne', ← add_div]; exact div_le_div_of_nonneg_right hupp hlog_pos.le

/-- Upper boundedness of the Douglas--Yang quotient along `𝓝[≠] 0`. -/
theorem isBoundedUnder_le_powerExponent {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (x : X) :
    (𝓝[≠] (0 : ℂ)).IsBoundedUnder (· ≤ ·)
      (fun z : ℂ ↦ Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖) := by
  rcases subsingleton_or_nontrivial X with _ | _
  · exact Filter.isBoundedUnder_of_eventually_le (a := 0) (.of_forall fun _ ↦ by
      rw [Subsingleton.elim x 0, map_zero, norm_zero, Real.log_zero, zero_div])
  by_cases hx : x = 0
  · subst hx; exact Filter.isBoundedUnder_of_eventually_le (a := 0) (.of_forall fun _ ↦ by simp)
  refine Filter.isBoundedUnder_of_eventually_le (a := 1 + max (Real.log ‖x‖) 0) ?_
  filter_upwards [eventually_powerQuot_bounds hT hx, eventually_one_le_log_norm_resolvent hT] with
    z hz hlog1
  have hdiv : Real.log ‖x‖ / Real.log ‖resolvent T z‖ ≤ max (Real.log ‖x‖) 0 :=
    (div_le_iff₀ (zero_lt_one.trans_le hlog1)).mpr
      ((le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hlog1))
  linarith [hz.2, hdiv]

/-- Lower boundedness of the Douglas--Yang quotient along `𝓝[≠] 0`. -/
theorem isBoundedUnder_ge_powerExponent {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (x : X) :
    (𝓝[≠] (0 : ℂ)).IsBoundedUnder (· ≥ ·)
      (fun z : ℂ ↦ Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖) := by
  rcases subsingleton_or_nontrivial X with _ | _
  · exact Filter.isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun _ ↦ by
      rw [Subsingleton.elim x 0, map_zero, norm_zero, Real.log_zero, zero_div])
  by_cases hx : x = 0
  · subst hx; exact Filter.isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun _ ↦ by simp)
  let c := Real.log (‖x‖ / (1 + ‖T‖))
  refine Filter.isBoundedUnder_of_eventually_ge (a := min c 0) ?_
  filter_upwards [eventually_powerQuot_bounds hT hx, eventually_one_le_log_norm_resolvent hT] with
    z hz hlog1
  have hpos : 0 < Real.log ‖resolvent T z‖ := zero_lt_one.trans_le hlog1
  exact ((le_or_gt 0 c).elim (fun hc0 ↦ (min_le_right c 0).trans (div_nonneg hc0 hpos.le))
    fun _ ↦ (min_le_left c 0).trans ((le_div_iff₀ hpos).mpr (by nlinarith))).trans hz.1

/-- Every vector has nonnegative Douglas--Yang power exponent for a quasinilpotent operator. -/
theorem powerExponent_nonneg {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (x : X) :
    0 ≤ powerExponent T x := by
  rcases subsingleton_or_nontrivial X with _ | _; · rw [Subsingleton.elim x 0, powerExponent_zero]
  by_cases hx : x = 0; · subst hx; simp
  have htend := tendsto_const_div_log_norm_resolvent hT (Real.log (‖x‖ / (1 + ‖T‖)))
  rw [powerExponent_def, ← htend.limsup_eq]
  exact Filter.limsup_le_limsup ((eventually_powerQuot_bounds hT hx).mono fun _ h ↦ h.1)
    htend.isBoundedUnder_ge.isCoboundedUnder_le (isBoundedUnder_le_powerExponent hT x)

/-- Every vector has Douglas--Yang power exponent at most `1` for a quasinilpotent operator. -/
theorem powerExponent_le_one {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (x : X) :
    powerExponent T x ≤ 1 := by
  rcases subsingleton_or_nontrivial X with _ | _
  · rw [Subsingleton.elim x 0, powerExponent_zero]; norm_num
  by_cases hx : x = 0; · subst hx; simp
  rw [powerExponent_def, ← Filter.limsup_const (f := 𝓝[≠] (0 : ℂ)) (1 : ℝ)]
  exact limsup_le_of_eventually_le_add_tendsto_zero
    ((eventually_powerQuot_bounds hT hx).mono fun _ h ↦ h.2)
    (tendsto_const_div_log_norm_resolvent hT (Real.log ‖x‖)) (isBoundedUnder_ge_powerExponent hT x)
    (Filter.isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun _ ↦ le_rfl))

/-- The Douglas--Yang power set of a quasinilpotent operator is contained in `[0, 1]`. -/
theorem powerSet_subset_Icc {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) :
    powerSet T ⊆ Set.Icc 0 1 := fun _ ⟨x, _, hx⟩ ↦
  hx ▸ ⟨powerExponent_nonneg hT x, powerExponent_le_one hT x⟩

/-- Nonzero scalar multiples have the same Douglas--Yang power exponent. -/
theorem powerExponent_smul {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) {c : ℂ} (hc : c ≠ 0)
    (x : X) : powerExponent T (c • x) = powerExponent T x := by
  rcases subsingleton_or_nontrivial X with _ | _; · rw [Subsingleton.elim x 0, smul_zero]
  by_cases hx : x = 0; · subst hx; simp
  have heq : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      Real.log ‖resolvent T z (c • x)‖ / Real.log ‖resolvent T z‖ =
        Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖ +
          Real.log ‖c‖ / Real.log ‖resolvent T z‖ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [map_smul, norm_smul,
      Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_resolvent_apply_pos hT hz hx).ne',
      add_comm, add_div]
  rw [powerExponent_def, powerExponent_def, Filter.limsup_congr heq]
  exact limsup_add_of_tendsto_zero (tendsto_const_div_log_norm_resolvent hT (Real.log ‖c‖))
    (isBoundedUnder_le_powerExponent hT x) (isBoundedUnder_ge_powerExponent hT x)

/-- Subadditivity of the Douglas--Yang power exponent under vector addition. -/
theorem powerExponent_add_le {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (x y : X) :
    powerExponent T (x + y) ≤ max (powerExponent T x) (powerExponent T y) := by
  rcases subsingleton_or_nontrivial X with _ | _
  · rw [Subsingleton.elim (x + y) 0, Subsingleton.elim x 0, powerExponent_zero]
    exact le_max_left _ _
  by_cases hxy : x + y = 0
  · rw [hxy, powerExponent_zero]; exact le_max_of_le_left (powerExponent_nonneg hT x)
  by_cases hx : x = 0; · subst hx; rw [zero_add, powerExponent_zero]; exact le_max_right _ _
  by_cases hy : y = 0; · subst hy; rw [add_zero, powerExponent_zero]; exact le_max_left _ _
  let fx : ℂ → ℝ := fun z ↦ Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖
  let fy : ℂ → ℝ := fun z ↦ Real.log ‖resolvent T z y‖ / Real.log ‖resolvent T z‖
  have hle : ∀ᶠ z : ℂ in 𝓝[≠] 0, Real.log ‖resolvent T z (x + y)‖ / Real.log ‖resolvent T z‖ ≤
      max (fx z) (fy z) + Real.log 2 / Real.log ‖resolvent T z‖ := by
    filter_upwards [self_mem_nhdsWithin, eventually_one_le_log_norm_resolvent hT] with z hz hlog1
    have hlog_pos : 0 < Real.log ‖resolvent T z‖ := zero_lt_one.trans_le hlog1
    have hx_pos := norm_resolvent_apply_pos hT hz hx
    have hy_pos := norm_resolvent_apply_pos hT hz hy
    have hnorm : ‖resolvent T z (x + y)‖ ≤ 2 * max ‖resolvent T z x‖ ‖resolvent T z y‖ := by
      rw [map_add]; exact (norm_add_le _ _).trans (by
        linarith [le_max_left ‖resolvent T z x‖ ‖resolvent T z y‖,
          le_max_right ‖resolvent T z x‖ ‖resolvent T z y‖])
    have hlog_max : Real.log (max ‖resolvent T z x‖ ‖resolvent T z y‖) =
        max (Real.log ‖resolvent T z x‖) (Real.log ‖resolvent T z y‖) := by
      rcases le_total ‖resolvent T z x‖ ‖resolvent T z y‖ with h | h <;>
        simp [h, Real.log_le_log, hx_pos, hy_pos]
    have hmax_div : max (Real.log ‖resolvent T z x‖) (Real.log ‖resolvent T z y‖) /
        Real.log ‖resolvent T z‖ = max (fx z) (fy z) := by
      rcases le_total (Real.log ‖resolvent T z x‖) (Real.log ‖resolvent T z y‖) with h | h <;>
        simp [fx, fy, h, div_le_div_of_nonneg_right, hlog_pos.le]
    rw [← hmax_div, ← add_comm (Real.log 2 / _), ← add_div]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    rw [← hlog_max, ← Real.log_mul (by norm_num) (lt_max_of_lt_left hx_pos).ne']
    exact Real.log_le_log (norm_resolvent_apply_pos hT hz hxy) hnorm
  refine (limsup_le_of_eventually_le_add_tendsto_zero hle
    (tendsto_const_div_log_norm_resolvent hT (Real.log 2))
    (isBoundedUnder_ge_powerExponent hT (x + y))
    ((isBoundedUnder_le_powerExponent hT x).sup (isBoundedUnder_le_powerExponent hT y))).trans_eq ?_
  rw [powerExponent_def, powerExponent_def]
  exact limsup_max
    (Filter.IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_ge_powerExponent hT x))
    (Filter.IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_ge_powerExponent hT y))
    (isBoundedUnder_le_powerExponent hT x) (isBoundedUnder_le_powerExponent hT y)

/-- Commuting bounded operators do not increase the Douglas--Yang power exponent. -/
theorem powerExponent_commute_apply_le {A T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    (hAT : Commute A T) (x : X) : powerExponent T (A x) ≤ powerExponent T x := by
  rcases subsingleton_or_nontrivial X with _ | _
  · rw [Subsingleton.elim (A x) 0, Subsingleton.elim x 0]
  by_cases hAx : A x = 0; · rw [hAx, powerExponent_zero]; exact powerExponent_nonneg hT x
  have hx : x ≠ 0 := fun h0 ↦ hAx (by rw [h0, map_zero])
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr fun h0 ↦ hAx (by rw [h0, zero_apply])
  have hle : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      Real.log ‖resolvent T z (A x)‖ / Real.log ‖resolvent T z‖ ≤
        Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖ +
          Real.log ‖A‖ / Real.log ‖resolvent T z‖ := by
    filter_upwards [self_mem_nhdsWithin, eventually_one_le_log_norm_resolvent hT] with z hz hlog1
    have hcomm : resolvent T z (A x) = A (resolvent T z x) := by
      simpa [_root_.mul_apply_eq_comp] using
        congrArg (fun f : X →L[ℂ] X ↦ f x) (commute_resolvent hAT z).eq.symm
    have hlog_le : Real.log ‖resolvent T z (A x)‖ ≤ Real.log ‖resolvent T z x‖ + Real.log ‖A‖ := by
      rw [add_comm, ← Real.log_mul hA_pos.ne' (norm_resolvent_apply_pos hT hz hx).ne']
      exact Real.log_le_log (norm_resolvent_apply_pos hT hz hAx) (hcomm ▸ le_opNorm A _)
    rw [← add_div]; exact div_le_div_of_nonneg_right hlog_le (zero_lt_one.trans_le hlog1).le
  exact limsup_le_of_eventually_le_add_tendsto_zero hle
    (tendsto_const_div_log_norm_resolvent hT (Real.log ‖A‖))
    (isBoundedUnder_ge_powerExponent hT (A x)) (isBoundedUnder_le_powerExponent hT x)

/-- The Douglas--Yang power submodule `{x : X | x = 0 ∨ powerExponent T x ≤ τ}` associated to
a quasinilpotent operator `T` on a complex Banach space and threshold `τ : ℝ`. -/
noncomputable def powerSubmodule (T : X →L[ℂ] X) (hT : IsQuasinilpotent T)
    (τ : ℝ) : Submodule ℂ X where
  carrier := {x : X | x = 0 ∨ powerExponent T x ≤ τ}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy ↦ by
    by_cases hxy : x + y = 0; · exact Or.inl hxy
    rcases hx with rfl | hx; · rw [zero_add] at hxy ⊢; exact Or.inr (hy.resolve_left hxy)
    rcases hy with rfl | hy; · rw [add_zero] at hxy ⊢; exact Or.inr hx
    exact Or.inr ((powerExponent_add_le hT x y).trans (max_le hx hy))
  smul_mem' := fun c {x} hx ↦ by
    by_cases hc : c = 0; · subst hc; exact Or.inl (zero_smul _ _)
    rcases hx with rfl | hx; · exact Or.inl (smul_zero _)
    exact Or.inr ((powerExponent_smul hT hc x).symm ▸ hx)

@[simp, grind =] theorem mem_powerSubmodule_iff {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    {τ : ℝ} {x : X} :
    x ∈ powerSubmodule T hT τ ↔ x = 0 ∨ powerExponent T x ≤ τ := Iff.rfl

/-- Every Douglas--Yang power submodule is hyperinvariant for `T`. -/
theorem powerSubmodule_mem_invtSubmodule_of_commute {T : X →L[ℂ] X} (hT : IsQuasinilpotent T)
    (τ : ℝ) {A : X →L[ℂ] X} (hAT : Commute A T) :
    powerSubmodule T hT τ ∈ Module.End.invtSubmodule A.toLinearMap := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]; intro x hx
  change A x ∈ powerSubmodule T hT τ; rw [mem_powerSubmodule_iff] at hx ⊢
  by_cases hAx : A x = 0; · exact Or.inl hAx
  rcases hx with rfl | hx; · exact (hAx (map_zero A)).elim
  exact Or.inr ((powerExponent_commute_apply_le hT hAT x).trans hx)

/-- If `τ₁ < τ₂` lie in `powerSet T` and `powerSubmodule T hT τ₁` is closed, then
`powerSubmodule T hT τ₁` is a nontrivial proper closed hyperinvariant subspace for `T`. -/
theorem exists_proper_nonzero_closed_hyperinvariant_of_lt {T : X →L[ℂ] X}
    (hT : IsQuasinilpotent T) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ powerSet T)
    (hτ₂ : τ₂ ∈ powerSet T) (hlt : τ₁ < τ₂)
    (hclosed : IsClosed (powerSubmodule T hT τ₁ : Set X)) :
    ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : X →L[ℂ] X, Commute A T → M ∈ Module.End.invtSubmodule A.toLinearMap := by
  obtain ⟨x₁, hx₁_ne, hx₁_eq⟩ := mem_powerSet_iff.mp hτ₁
  obtain ⟨x₂, hx₂_ne, hx₂_eq⟩ := mem_powerSet_iff.mp hτ₂
  refine ⟨powerSubmodule T hT τ₁, hclosed, fun h ↦ hx₁_ne ?_, fun h ↦ ?_,
    fun _ hAT ↦ powerSubmodule_mem_invtSubmodule_of_commute hT τ₁ hAT⟩
  · exact (Submodule.eq_bot_iff _).mp h x₁ ((mem_powerSubmodule_iff hT).mpr (Or.inr hx₁_eq.le))
  · exact ((mem_powerSubmodule_iff hT).mp (Submodule.eq_top_iff'.mp h x₂)).elim hx₂_ne
      fun hle ↦ by linarith

/-- If `powerSet T` contains two distinct values with closed power submodules, then `T` admits a
nontrivial proper closed hyperinvariant subspace. -/
theorem exists_proper_nonzero_closed_hyperinvariant_of_powerSet {T : X →L[ℂ] X}
    (hT : IsQuasinilpotent T) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ powerSet T)
    (hτ₂ : τ₂ ∈ powerSet T) (hne : τ₁ ≠ τ₂)
    (hclosed₁ : IsClosed (powerSubmodule T hT τ₁ : Set X))
    (hclosed₂ : IsClosed (powerSubmodule T hT τ₂ : Set X)) :
    ∃ M : Submodule ℂ X, IsClosed (M : Set X) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : X →L[ℂ] X, Commute A T → M ∈ Module.End.invtSubmodule A.toLinearMap :=
  (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ exists_proper_nonzero_closed_hyperinvariant_of_lt hT hτ₁ hτ₂ hlt hclosed₁)
    (fun hgt ↦ exists_proper_nonzero_closed_hyperinvariant_of_lt hT hτ₂ hτ₁ hgt hclosed₂)

end PowerExponentProperties

/-! ### 3. Similarity invariance -/

section Similarity

variable {W X Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private lemma norm_comp_comp_le (A : Y →L[ℂ] Z) (B : X →L[ℂ] Y) (C : W →L[ℂ] X) :
    ‖A.comp (B.comp C)‖ ≤ ‖A‖ * ‖C‖ * ‖B‖ := by
  rw [mul_assoc]; exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((opNorm_comp_le _ _).trans (by rw [mul_comm])) (norm_nonneg _))

private lemma resolvent_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (z : ℂ) :
    resolvent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) z =
      e.toContinuousLinearMap.comp ((resolvent T z).comp e.symm.toContinuousLinearMap) := by
  let Φ : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y) := e.conjContinuousAlgEquiv.toAlgEquiv
  change resolvent (Φ T) z = Φ (resolvent T z)
  by_cases hz : z ∈ spectrum ℂ T
  · rw [spectrum.resolvent_zero_of_mem_spectrum hz,
      spectrum.resolvent_zero_of_mem_spectrum ((AlgEquiv.spectrum_eq Φ T).symm ▸ hz), map_zero]
  · have hres : z ∈ resolventSet ℂ T := Set.notMem_compl_iff.mp hz
    have hunit : IsUnit (algebraMap ℂ (Y →L[ℂ] Y) z - Φ T) := by
      have hu := (spectrum.mem_resolventSet_iff.mp hres).map Φ.toMonoidHom
      change IsUnit (Φ (algebraMap ℂ (X →L[ℂ] X) z - T)) at hu
      rwa [map_sub, AlgEquiv.commutes] at hu
    refine hunit.mul_right_inj.mp ?_
    rw [show (algebraMap ℂ (Y →L[ℂ] Y) z - Φ T) * Φ (resolvent T z) =
        Φ ((algebraMap ℂ (X →L[ℂ] X) z - T) * resolvent T z) by
      rw [map_mul, map_sub, AlgEquiv.commutes],
      spectrum.resolvent_eq hres, (spectrum.mem_resolventSet_iff.mp hres).mul_val_inv, map_one,
      spectrum.resolvent_eq (spectrum.mem_resolventSet_iff.mpr hunit), hunit.mul_val_inv]

private lemma isQuasinilpotent_conj (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) :
    IsQuasinilpotent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) :=
  hT.of_eventually_norm_pow_le (C := ‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖)
    (.of_forall fun n ↦ (e.conjContinuousAlgEquiv.toAlgEquiv.map_pow T n).symm ▸
      norm_comp_comp_le _ _ _)

variable [CompleteSpace X] [CompleteSpace Y]

private lemma powerExponent_conj_le {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (e : X ≃L[ℂ] Y)
    (x : X) :
    powerExponent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) (e x) ≤
      powerExponent T x := by
  let T' := e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)
  have hT' : IsQuasinilpotent T' := isQuasinilpotent_conj e hT
  rcases subsingleton_or_nontrivial X with _ | _
  · have : Subsingleton Y := e.symm.injective.subsingleton
    rw [Subsingleton.elim x 0, map_zero, powerExponent_zero, powerExponent_zero]
  have : Nontrivial Y := e.injective.nontrivial
  by_cases hx : x = 0; · subst hx; simp
  have hex : e x ≠ 0 := fun h ↦ hx (e.injective (by simpa using h))
  let C₁ : ℝ := ‖(e : X →L[ℂ] Y)‖; let C₂ : ℝ := ‖(e.symm : Y →L[ℂ] X)‖
  have hC₁ : 0 < C₁ := norm_pos_iff.mpr fun h ↦ hex (by
    simpa using congrArg (fun f : X →L[ℂ] Y ↦ f x) h)
  have hC₂ : 0 < C₂ := norm_pos_iff.mpr fun h ↦ hx (by
    simpa using congrArg (fun f : Y →L[ℂ] X ↦ f (e x)) h)
  have hK : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  let f : ℂ → ℝ := fun z ↦ Real.log ‖resolvent T z x‖ / Real.log ‖resolvent T z‖
  let g : ℂ → ℝ := fun z ↦ Real.log ‖resolvent T' z (e x)‖ / Real.log ‖resolvent T' z‖
  let q : ℂ → ℝ := fun z ↦ Real.log ‖resolvent T' z‖ / Real.log ‖resolvent T z‖
  have hq0 : Tendsto (fun z : ℂ ↦ 1 - q z) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_log_norm_resolvent hT |Real.log (C₁ * C₂)|)
    filter_upwards [self_mem_nhdsWithin, eventually_one_le_log_norm_resolvent hT] with z hz hlog1
    have hlog_pos : 0 < Real.log ‖resolvent T z‖ := zero_lt_one.trans_le hlog1
    have hzn := inv_pos.mpr (norm_pos_iff.mpr hz)
    have hR_pos := hzn.trans_le (inv_norm_le_norm_resolvent hT hz)
    have hR'_pos := hzn.trans_le (inv_norm_le_norm_resolvent hT' hz)
    have h1 : ‖resolvent T' z‖ ≤ C₁ * C₂ * ‖resolvent T z‖ :=
      resolvent_conj e T z ▸ norm_comp_comp_le _ _ _
    have h2 : ‖resolvent T z‖ ≤ C₁ * C₂ * ‖resolvent T' z‖ := by
      have hconj : resolvent T z =
          e.symm.toContinuousLinearMap.comp ((resolvent T' z).comp e.toContinuousLinearMap) := by
        ext w; dsimp [T']; simp [resolvent_conj e T z]
      rw [hconj, mul_comm C₁ C₂]; exact norm_comp_comp_le _ _ _
    have hA : Real.log ‖resolvent T z‖ - Real.log ‖resolvent T' z‖ ≤ Real.log (C₁ * C₂) := by
      rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' hR'_pos.ne']; exact Real.log_le_log hR_pos h2
    have hB : -Real.log (C₁ * C₂) ≤ Real.log ‖resolvent T z‖ - Real.log ‖resolvent T' z‖ := by
      rw [neg_le_sub_iff_le_add, add_comm, ← Real.log_mul hK.ne' hR_pos.ne']
      exact Real.log_le_log hR'_pos h1
    rw [show 1 - q z = (Real.log ‖resolvent T z‖ - Real.log ‖resolvent T' z‖) /
        Real.log ‖resolvent T z‖ by dsimp [q]; field_simp,
      Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨(neg_le_neg (le_abs_self _)).trans hB, hA.trans (le_abs_self _)⟩) hlog_pos.le
  obtain ⟨M, hM⟩ := isBoundedUnder_le_powerExponent hT' (e x)
  obtain ⟨m, hm⟩ := isBoundedUnder_ge_powerExponent hT' (e x)
  have hrem0 : Tendsto (fun z ↦ g z * (1 - q z) + Real.log C₁ / Real.log ‖resolvent T z‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have hgq0 : Tendsto (fun z ↦ g z * (1 - q z)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ ↦ max |M| |m|) _ _).mul hq0.norm)
      filter_upwards [Filter.eventually_map.mp hM, Filter.eventually_map.mp hm] with z hzM hzm
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (norm_nonneg _)
      exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le m).trans hzm),
        hzM.trans ((le_abs_self M).trans (le_max_left _ _))⟩
    simpa using hgq0.add (tendsto_const_div_log_norm_resolvent hT (Real.log C₁))
  have hle : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      g z ≤ f z + (g z * (1 - q z) + Real.log C₁ / Real.log ‖resolvent T z‖) := by
    filter_upwards [self_mem_nhdsWithin, eventually_one_le_log_norm_resolvent hT,
      eventually_one_le_log_norm_resolvent hT'] with z hz hlog1 hlog1'
    have hlog_pos : 0 < Real.log ‖resolvent T z‖ := zero_lt_one.trans_le hlog1
    have hlog'_ne : Real.log ‖resolvent T' z‖ ≠ 0 := (zero_lt_one.trans_le hlog1').ne'
    have happly : resolvent T' z (e x) = e (resolvent T z x) := by simp [T', resolvent_conj]
    have hlog_vec : Real.log ‖resolvent T' z (e x)‖ ≤ Real.log ‖resolvent T z x‖ + Real.log C₁ := by
      rw [add_comm, ← Real.log_mul hC₁.ne' (norm_resolvent_apply_pos hT hz hx).ne']
      exact Real.log_le_log (norm_resolvent_apply_pos hT' hz hex)
        (happly ▸ le_opNorm (e : X →L[ℂ] Y) _)
    have hprod : g z * q z ≤ f z + Real.log C₁ / Real.log ‖resolvent T z‖ := by
      rw [show g z * q z = Real.log ‖resolvent T' z (e x)‖ / Real.log ‖resolvent T z‖ by
        dsimp [g, q]; field_simp, ← add_div]
      exact div_le_div_of_nonneg_right hlog_vec hlog_pos.le
    linarith
  exact limsup_le_of_eventually_le_add_tendsto_zero hle hrem0 ⟨m, hm⟩
    (isBoundedUnder_le_powerExponent hT x)

/-- Similarity invariance of the Douglas--Yang power exponent under continuous linear
equivalences. -/
theorem powerExponent_conj {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (e : X ≃L[ℂ] Y) (x : X) :
    powerExponent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) (e x) =
      powerExponent T x := by
  let T' := e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)
  have hsym : e.symm.toContinuousLinearMap.comp (T'.comp e.symm.symm.toContinuousLinearMap) =
      T := by ext w; dsimp [T']; simp
  refine le_antisymm (powerExponent_conj_le hT e x) ?_
  have h := powerExponent_conj_le (isQuasinilpotent_conj e hT) e.symm (e x)
  rwa [hsym, e.symm_apply_apply] at h

/-- Similarity invariance of the Douglas--Yang power set under continuous linear equivalences. -/
theorem powerSet_conj {T : X →L[ℂ] X} (hT : IsQuasinilpotent T) (e : X ≃L[ℂ] Y) :
    powerSet (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) = powerSet T := by
  ext t; simp only [mem_powerSet_iff]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨e.symm y, fun h0 ↦ hy (e.symm.injective (by simpa using h0)),
      by simpa [h] using (powerExponent_conj hT e (e.symm y)).symm⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨e x, fun h0 ↦ hx (e.injective (by simpa using h0)),
      h ▸ powerExponent_conj hT e x⟩⟩

end Similarity

/-! ### 4. Concrete non-degenerate witness on `ℂ × ℂ` -/

private lemma resolvent_complexShear_apply {z : ℂ} (hz : z ≠ 0) (p : ℂ × ℂ) :
    resolvent complexShear z p = (z⁻¹ * p.1 + (z ^ 2)⁻¹ * p.2, z⁻¹ * p.2) := by
  have h1 : ∀ q : ℂ × ℂ, (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) q = q := fun _ ↦ rfl
  have hS2 : complexShear * complexShear = 0 := ext fun _ ↦ by simp [_root_.mul_apply_eq_comp]
  have hres : resolvent complexShear z =
      z⁻¹ • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) + (z ^ 2)⁻¹ • complexShear :=
    (isQuasinilpotent_complexShear.isUnit_smul_sub hz).mul_right_inj.mp <| by
      rw [sub_mul_resolvent_of_isQuasinilpotent isQuasinilpotent_complexShear hz,
        Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add, smul_mul_assoc, one_mul,
        smul_smul, mul_inv_cancel₀ hz, one_smul, smul_mul_assoc, one_mul, smul_smul,
        mul_smul_comm, mul_one, mul_smul_comm, hS2, smul_zero, add_zero, sq, mul_inv_rev,
        ← mul_assoc, mul_comm z z⁻¹, mul_assoc, mul_inv_cancel₀ hz, mul_one, add_sub_cancel_right]
  have happly := congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ f p) hres
  rw [add_apply, smul_apply, smul_apply, h1, complexShear_apply] at happly
  simpa [Prod.ext_iff] using happly

private lemma norm_resolvent_complexShear_bounds {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    ‖z‖⁻¹ ^ 2 ≤ ‖resolvent complexShear z‖ ∧ ‖resolvent complexShear z‖ ≤ 2 * ‖z‖⁻¹ ^ 2 := by
  have hz : z ≠ 0 := norm_pos_iff.mp hz0
  have hinv_le : ‖z‖⁻¹ ≤ ‖z‖⁻¹ ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left ((one_le_inv₀ hz0).mpr hz1.le)
      (inv_nonneg.mpr hz0.le)
  have h01 : ‖resolvent complexShear z (0, 1)‖ = ‖z‖⁻¹ ^ 2 := by
    rw [resolvent_complexShear_apply hz]
    simp only [mul_zero, zero_add, mul_one, Prod.norm_mk, norm_inv, norm_pow, ← inv_pow,
      max_eq_left hinv_le]
  refine ⟨h01.symm.trans_le
    (by simpa [Prod.norm_mk] using norm_resolvent_apply_le complexShear z (0, 1)),
    opNorm_le_bound _ (by positivity) fun p ↦ ?_⟩
  have hp1 : ‖p.1‖ ≤ ‖p‖ := by simp [Prod.norm_def]
  have hp2 : ‖p.2‖ ≤ ‖p‖ := by simp [Prod.norm_def]
  rw [resolvent_complexShear_apply hz, Prod.norm_mk]
  refine max_le ?_ ((by rw [norm_mul, norm_inv]; gcongr : ‖z⁻¹ * p.2‖ ≤ ‖z‖⁻¹ ^ 2 * ‖p‖).trans
    (by nlinarith [norm_nonneg p, sq_nonneg ‖z‖⁻¹]))
  calc
    ‖z⁻¹ * p.1 + (z ^ 2)⁻¹ * p.2‖ ≤ ‖z⁻¹ * p.1‖ + ‖(z ^ 2)⁻¹ * p.2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ * ‖p.1‖ + ‖z‖⁻¹ ^ 2 * ‖p.2‖ := by simp [norm_inv, norm_pow, inv_pow]
    _ ≤ ‖z‖⁻¹ ^ 2 * ‖p‖ + ‖z‖⁻¹ ^ 2 * ‖p‖ := by gcongr
    _ = 2 * ‖z‖⁻¹ ^ 2 * ‖p‖ := by ring

private lemma tendsto_two_mul_log_inv_div :
    Tendsto (fun z : ℂ ↦ (2 * Real.log ‖z‖⁻¹) / Real.log ‖resolvent complexShear z‖)
      (𝓝[≠] 0) (𝓝 1) := by
  have ht0 : Tendsto (fun z : ℂ ↦ Real.log 2 / (2 * Real.log ‖z‖⁻¹)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_inv_norm_nhdsNE_zero.const_mul_atTop (by norm_num))
  have hdiv : Tendsto (fun z : ℂ ↦ Real.log ‖resolvent complexShear z‖ / (2 * Real.log ‖z‖⁻¹))
      (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ht0) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, eventually_norm_lt_one_nhdsNE_zero] with z hz hz1
      have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hlog_inv : 0 < Real.log ‖z‖⁻¹ := Real.log_pos ((one_lt_inv₀ hz0).mpr hz1)
      have hlog_le : 2 * Real.log ‖z‖⁻¹ ≤ Real.log ‖resolvent complexShear z‖ := by
        rw [← Nat.cast_two, ← Real.log_pow]
        exact Real.log_le_log (by positivity) (norm_resolvent_complexShear_bounds hz0 hz1).1
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using hlog_le)
    · filter_upwards [self_mem_nhdsWithin, eventually_norm_lt_one_nhdsNE_zero] with z hz hz1
      have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hlog_inv : 0 < Real.log ‖z‖⁻¹ := Real.log_pos ((one_lt_inv₀ hz0).mpr hz1)
      have hlog_le : Real.log ‖resolvent complexShear z‖ ≤ Real.log 2 + 2 * Real.log ‖z‖⁻¹ := by
        rw [← Nat.cast_two, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log ((inv_pos.mpr hz0).trans_le
          (inv_norm_le_norm_resolvent isQuasinilpotent_complexShear hz))
          (norm_resolvent_complexShear_bounds hz0 hz1).2
      rw [← div_self (show 2 * Real.log ‖z‖⁻¹ ≠ 0 by positivity), ← add_div, add_comm]
      exact div_le_div_of_nonneg_right hlog_le (by positivity)
  simpa [inv_div] using hdiv.inv₀ one_ne_zero

private lemma powerExponent_complexShear_of_snd_ne_zero {a b : ℂ} (hb : b ≠ 0) :
    powerExponent complexShear (a, b) = 1 := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ * ‖a‖ ≤ ‖b‖ / 2 :=
    (by simpa using ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).mono_left
      nhdsWithin_le_nhds).mul_const ‖a‖ :
      Tendsto (fun z : ℂ ↦ ‖z‖ * ‖a‖) (𝓝[≠] 0) (𝓝 0)).eventually_le_const (half_pos hb0)
  have ht : Tendsto (fun z : ℂ ↦ Real.log (‖b‖ / 2) / Real.log ‖resolvent complexShear z‖ +
      (2 * Real.log ‖z‖⁻¹) / Real.log ‖resolvent complexShear z‖) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add] using (tendsto_const_div_log_norm_resolvent isQuasinilpotent_complexShear
      (Real.log (‖b‖ / 2))).add tendsto_two_mul_log_inv_div
  have hle : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      Real.log (‖b‖ / 2) / Real.log ‖resolvent complexShear z‖ +
          (2 * Real.log ‖z‖⁻¹) / Real.log ‖resolvent complexShear z‖ ≤
        Real.log ‖resolvent complexShear z (a, b)‖ / Real.log ‖resolvent complexShear z‖ := by
    filter_upwards [self_mem_nhdsWithin, hsmall,
      eventually_one_le_log_norm_resolvent isQuasinilpotent_complexShear] with z hz hza hlog1
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_low : (‖b‖ / 2) * ‖z‖⁻¹ ^ 2 ≤ ‖resolvent complexShear z (a, b)‖ := by
      rw [resolvent_complexShear_apply hz, Prod.norm_mk]
      refine le_trans ?_ (le_max_left _ _)
      have htri := norm_sub_norm_le ((z ^ 2)⁻¹ * b) (-(z⁻¹ * a))
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, norm_mul, norm_inv, norm_inv,
        norm_pow, ← inv_pow] at htri
      have hre : (‖b‖ - ‖z‖ * ‖a‖) * ‖z‖⁻¹ ^ 2 = ‖z‖⁻¹ ^ 2 * ‖b‖ - ‖z‖⁻¹ * ‖a‖ :=
        calc (‖b‖ - ‖z‖ * ‖a‖) * ‖z‖⁻¹ ^ 2
            = ‖z‖⁻¹ ^ 2 * ‖b‖ - (‖z‖ * ‖z‖⁻¹) * ‖z‖⁻¹ * ‖a‖ := by ring
          _ = ‖z‖⁻¹ ^ 2 * ‖b‖ - ‖z‖⁻¹ * ‖a‖ := by rw [mul_inv_cancel₀ hz0.ne', one_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hre ▸ htri)
    have hlog_eq : Real.log ((‖b‖ / 2) * ‖z‖⁻¹ ^ 2) = Real.log (‖b‖ / 2) + 2 * Real.log ‖z‖⁻¹ := by
      rw [Real.log_mul (half_pos hb0).ne' (pow_ne_zero 2 (inv_ne_zero hz0.ne')),
        Real.log_pow, Nat.cast_two]
    rw [← add_div, ← hlog_eq]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hnorm_low)
      (zero_lt_one.trans_le hlog1).le
  refine le_antisymm (powerExponent_le_one isQuasinilpotent_complexShear (a, b)) ?_
  rw [powerExponent_def, ← ht.limsup_eq]
  exact Filter.limsup_le_limsup hle ht.isBoundedUnder_ge.isCoboundedUnder_le
    (isBoundedUnder_le_powerExponent isQuasinilpotent_complexShear (a, b))

/-- On `ℂ × ℂ`, `(1, 0)` has Douglas--Yang power exponent `1 / 2` for `complexShear`. -/
theorem powerExponent_complexShear_one_zero : powerExponent complexShear (1, 0) = 1 / 2 := by
  have ht2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_two_mul_log_inv_div
  rw [mul_one] at ht2; rw [powerExponent_def]
  exact (ht2.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : ‖resolvent complexShear z (1, 0)‖ = ‖z‖⁻¹ := by
      rw [resolvent_complexShear_apply hz]; simp [Prod.norm_mk]
    rw [hn]; ring).limsup_eq

/-- On `ℂ × ℂ`, `(0, 1)` has Douglas--Yang power exponent `1` for `complexShear`. -/
theorem powerExponent_complexShear_zero_one : powerExponent complexShear (0, 1) = 1 :=
  powerExponent_complexShear_of_snd_ne_zero one_ne_zero

/-- On `ℂ × ℂ`, the Douglas--Yang power set of `complexShear` is `{1 / 2, 1}`. -/
theorem powerSet_complexShear : powerSet complexShear = {1 / 2, 1} := by
  ext t; simp only [mem_powerSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨(1, 0), by simp, h ▸ powerExponent_complexShear_one_zero⟩)
    (fun h ↦ ⟨(0, 1), by simp, h ▸ powerExponent_complexShear_zero_one⟩)⟩
  rintro ⟨⟨a, b⟩, hab, rfl⟩
  by_cases hb : b = 0
  · subst hb; have ha : a ≠ 0 := fun h0 ↦ hab (by simp [h0])
    left; rw [show (a, (0 : ℂ)) = a • ((1 : ℂ), (0 : ℂ)) by simp,
      powerExponent_smul isQuasinilpotent_complexShear ha, powerExponent_complexShear_one_zero]
  · exact Or.inr (powerExponent_complexShear_of_snd_ne_zero hb)

/-- For `τ = 1 / 2`, the power submodule of `complexShear` is `ker (snd ℂ ℂ ℂ)`, hence closed. -/
theorem isClosed_powerSubmodule_complexShear_half :
    IsClosed (powerSubmodule complexShear isQuasinilpotent_complexShear (1 / 2) : Set (ℂ × ℂ)) := by
  have heq : powerSubmodule complexShear isQuasinilpotent_complexShear (1 / 2) =
      (snd ℂ ℂ ℂ).ker := by
    ext ⟨a, b⟩; simp only [mem_powerSubmodule_iff, LinearMap.mem_ker, Prod.mk_eq_zero]
    change (a = 0 ∧ b = 0) ∨ powerExponent complexShear (a, b) ≤ 1 / 2 ↔ b = 0
    refine ⟨fun h ↦ h.elim And.right fun hle ↦ by
      by_contra hb; rw [powerExponent_complexShear_of_snd_ne_zero hb] at hle; norm_num at hle,
      fun hb ↦ ?_⟩
    subst hb; by_cases ha : a = 0; · exact Or.inl ⟨ha, rfl⟩
    right; rw [show (a, (0 : ℂ)) = a • ((1 : ℂ), (0 : ℂ)) by simp,
      powerExponent_smul isQuasinilpotent_complexShear ha, powerExponent_complexShear_one_zero]
  rw [heq]; exact isClosed_ker (snd ℂ ℂ ℂ)

/-- For `τ = 1`, the power submodule of `complexShear` is `⊤`, hence closed. -/
theorem isClosed_powerSubmodule_complexShear_one :
    IsClosed (powerSubmodule complexShear isQuasinilpotent_complexShear 1 : Set (ℂ × ℂ)) :=
  (Set.eq_univ_of_forall fun p ↦ (mem_powerSubmodule_iff isQuasinilpotent_complexShear).mpr
    (Or.inr (powerExponent_le_one isQuasinilpotent_complexShear p))).symm ▸ isClosed_univ

/-- Concrete witness on `ℂ × ℂ`: `complexShear` admits a nontrivial proper closed hyperinvariant
subspace produced by the Douglas--Yang power-set criterion. -/
theorem exists_proper_nonzero_closed_hyperinvariant_complexShear :
    ∃ M : Submodule ℂ (ℂ × ℂ), IsClosed (M : Set (ℂ × ℂ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Commute A complexShear →
        M ∈ Module.End.invtSubmodule A.toLinearMap :=
  exists_proper_nonzero_closed_hyperinvariant_of_powerSet isQuasinilpotent_complexShear
    (τ₁ := 1 / 2) (τ₂ := 1) (by rw [powerSet_complexShear]; simp)
    (by rw [powerSet_complexShear]; simp) (by norm_num)
    isClosed_powerSubmodule_complexShear_half isClosed_powerSubmodule_complexShear_one

end ContinuousLinearMap
