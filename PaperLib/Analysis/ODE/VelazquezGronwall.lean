/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Velázquez Singular Quadratic Grönwall Inequality and Nonnegativity Sharpness

This module formalizes Velázquez's singular exponential-quadratic Grönwall comparison lemma
(`lem:Gro` in blow-up profile analysis for semilinear heat equations), together with its shifted
time-interval specialization and a sharp counterexample demonstrating that nonnegativity of `H` is
essential:

1. **Threshold constant `ODE.velazquezGronwallBound`**:
   `θ = (1 - δ) * exp R / (8 * C)` for `δ ∈ (0, 1)`, `C > 0`, and `R > 0`.
2. **Singular quadratic Grönwall inequality (`ODE.velazquezGronwall_le`)**:
   If `H : ℝ → ℝ` is continuous and nonnegative on `[0, T_max]` (`T_max > 0`), `0 < ε`, and
   `H τ ≤ ε * exp τ + C * ∫ s in 0..max (τ - R) 0, exp (τ - s) * (H s)^2 /`
   `(1 - exp (-(τ - s - R)))^δ`
   for all `τ ∈ (0, T_max]`, then `H τ ≤ 2 * ε * exp τ` for all `τ ∈ [0, T_max]` satisfying
   `ε * exp τ ≤ θ`.
3. **Shifted-interval specialization (`ODE.velazquezGronwall_shift_le`)**:
   The corresponding bound on `[s₀, s₁]` with `0 < s₁ - s₀`, directly applicable to `L^{2,r}_ρ`
   semigroup estimates on `[s̄, s]`.
4. **Sharpness of nonnegativity (`ODE.velazquezGronwall_counterexample_without_nonneg`)**:
   For all `δ ∈ (0, 1)`, `C, R, θ, ε₀ > 0`, dropping `0 ≤ H` allows continuous functions
   satisfying the integral inequality for all `τ > 0` that exceed `2 * ε * exp τ` while
   `ε * exp τ ≤ θ`.

## Main declarations

* `ODE.velazquezGronwallBound`: explicit threshold `(1 - δ) * exp R / (8 * C)`.
* `ODE.velazquezGronwall_le`: Velázquez singular quadratic Grönwall inequality on `[0, T_max]`.
* `ODE.velazquezGronwall_shift_le`: shifted form on `[s₀, s₁]`.
* `ODE.velazquezGronwall_counterexample_without_nonneg`: sharpness counterexample when `0 ≤ H` is
  omitted.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

section VelazquezGronwall

/-- Explicit threshold `θ(δ, C, R) = (1 - δ) * exp R / (8 * C)` for Velázquez's singular
quadratic Grönwall lemma. -/
noncomputable def velazquezGronwallBound (δ C R : ℝ) : ℝ :=
  (1 - δ) * Real.exp R / (8 * C)

/-- Defining formula for `velazquezGronwallBound`. -/
theorem velazquezGronwallBound_def (δ C R : ℝ) :
    velazquezGronwallBound δ C R = (1 - δ) * Real.exp R / (8 * C) := rfl

/-- Positivity of `velazquezGronwallBound` for `δ < 1` and `0 < C`. -/
theorem velazquezGronwallBound_pos {δ C R : ℝ} (hδ : δ < 1) (hC : 0 < C) :
    0 < velazquezGronwallBound δ C R := by
  rw [velazquezGronwallBound_def]
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ
  positivity

private lemma one_sub_exp_neg_ge_mul {u b : ℝ} (hb : 0 < b) (hu0 : 0 ≤ u) (hub : u ≤ b) :
    ((1 - Real.exp (-b)) / b) * u ≤ 1 - Real.exp (-u) := by
  set t : ℝ := u / b
  have ht0 : 0 ≤ t := div_nonneg hu0 hb.le
  have ht1 : t ≤ 1 := (div_le_one hb).mpr hub
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-b)) h1t ht0 (by ring)
  have harg : (1 - t) • (0 : ℝ) + t • (-b) = -u := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp
  rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hconv
  have hmul : ((1 - Real.exp (-b)) / b) * u = t * (1 - Real.exp (-b)) := by
    simp only [t]; ring
  linarith

private lemma integrable_kernel_shifted {δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) :
    IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-u) / (1 - Real.exp (-u)) ^ δ) volume 0 b := by
  set c : ℝ := (1 - Real.exp (-b)) / b
  have hc : 0 < c := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))) hb
  have hrpow : IntervalIntegrable (fun u : ℝ ↦ c ^ (-δ) * u ^ (-δ)) volume 0 b := by
    refine (intervalIntegral.intervalIntegrable_rpow' ?_).const_mul _
    linarith
  have hm : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp (-u) / (1 - Real.exp (-u)) ^ δ) (volume.restrict (uIoc 0 b)) := by
    have hmeas : Measurable (fun u : ℝ ↦ Real.exp (-u) / (1 - Real.exp (-u)) ^ δ) := by
      refine Measurable.div (Real.continuous_exp.comp continuous_neg).measurable ?_
      exact Measurable.pow_const
        (measurable_const.sub (Real.continuous_exp.comp continuous_neg).measurable) δ
    exact hmeas.aestronglyMeasurable.restrict
  refine hrpow.mono_fun' hm ?_
  rw [uIoc_of_le hb.le]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
  have h1u : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1))
  have hle : c * u ≤ 1 - Real.exp (-u) := one_sub_exp_neg_ge_mul hb hu.1.le hu.2
  have hpow : (1 - Real.exp (-u)) ^ (-δ) ≤ (c * u) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc hu.1) hle (by linarith)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg h1u.le _)), div_eq_mul_inv, ← Real.rpow_neg h1u.le]
  calc Real.exp (-u) * (1 - Real.exp (-u)) ^ (-δ)
      ≤ 1 * (1 - Real.exp (-u)) ^ (-δ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
          (Real.rpow_nonneg h1u.le _)
    _ = (1 - Real.exp (-u)) ^ (-δ) := one_mul _
    _ ≤ (c * u) ^ (-δ) := hpow
    _ = c ^ (-δ) * u ^ (-δ) := Real.mul_rpow hc.le hu.1.le

private lemma integral_kernel_shifted_le {δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..b, Real.exp (-u) / (1 - Real.exp (-u)) ^ δ ≤ 1 / (1 - δ) := by
  let F : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) ^ (1 - δ) / (1 - δ)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hF_cont : ContinuousOn F (Icc 0 b) := by
    refine ContinuousOn.div_const (ContinuousOn.rpow ?_ continuousOn_const ?_) _
    · fun_prop
    · intro u _; exact Or.inr h1δ
  have hF_deriv : ∀ u ∈ Ioo 0 b,
      HasDerivAt F (Real.exp (-u) / (1 - Real.exp (-u)) ^ δ) u := by
    intro u hu
    have h1u : 0 < 1 - Real.exp (-u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1))
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp.const_sub 1
    have hrpow := (hinner.rpow_const (p := 1 - δ) (Or.inl h1u.ne')).div_const (1 - δ)
    refine hrpow.congr_deriv ?_
    have hexp : (1 - δ) - 1 = -δ := by ring
    rw [hexp, Real.rpow_neg h1u.le, div_eq_mul_inv]
    field_simp
  have hint := integrable_kernel_shifted hδ0 hδ1 hb
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (a := 0) (b := b) (f := F) (f' := fun u ↦ Real.exp (-u) / (1 - Real.exp (-u)) ^ δ)
    (fa := 0) (fb := F b) hb (fun u hu ↦ hF_deriv u hu) hint ?_ ?_
  · rw [hftc, sub_zero]
    have h1b_ge : 1 - Real.exp (-b) ≤ 1 := by linarith [Real.exp_pos (-b)]
    have h1b_nn : 0 ≤ 1 - Real.exp (-b) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hpow_le : (1 - Real.exp (-b)) ^ (1 - δ) ≤ (1 : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow h1b_nn h1b_ge h1δ.le
    rw [Real.one_rpow] at hpow_le
    exact div_le_div_of_nonneg_right hpow_le h1δ.le
  · have hc0 : ContinuousWithinAt F (Icc 0 b) 0 := hF_cont 0 (left_mem_Icc.mpr hb.le)
    have hc1 : ContinuousWithinAt F (Ioo 0 b) 0 := hc0.mono Ioo_subset_Icc_self
    have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow h1δ.ne']
    rw [ContinuousWithinAt, hF0] at hc1
    exact hc1.mono_left (nhdsWithin_Ioo_eq_nhdsGT hb).symm.le
  · have hcb : ContinuousWithinAt F (Icc 0 b) b := hF_cont b (right_mem_Icc.mpr hb.le)
    exact (hcb.mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsLT hb).symm.le

private lemma integrable_kernel_tau {δ τ R : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hRτ : R < τ) :
    IntervalIntegrable
      (fun s : ℝ ↦ Real.exp s / (1 - Real.exp (-(τ - s - R))) ^ δ) volume 0 (τ - R) := by
  have hb : 0 < τ - R := sub_pos.mpr hRτ
  have hfun : (fun s : ℝ ↦ Real.exp s / (1 - Real.exp (-(τ - s - R))) ^ δ) =
      fun s ↦ Real.exp (τ - R) *
        (Real.exp (-((τ - R) - s)) / (1 - Real.exp (-((τ - R) - s))) ^ δ) := by
    ext s
    have hexp : Real.exp s = Real.exp (τ - R) * Real.exp (-((τ - R) - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub : τ - s - R = (τ - R) - s := by ring
    rw [hexp, hsub, mul_div_assoc]
  rw [hfun]
  refine IntervalIntegrable.const_mul ?_ _
  simpa using ((integrable_kernel_shifted hδ0 hδ1 hb).comp_sub_left (τ - R)).symm

private lemma integral_kernel_tau_le {δ τ R : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hRτ : R < τ) :
    ∫ s in (0 : ℝ)..(τ - R), Real.exp s / (1 - Real.exp (-(τ - s - R))) ^ δ ≤
      Real.exp (τ - R) / (1 - δ) := by
  have hb : 0 < τ - R := sub_pos.mpr hRτ
  have hfun : (fun s : ℝ ↦ Real.exp s / (1 - Real.exp (-(τ - s - R))) ^ δ) =
      fun s ↦ Real.exp (τ - R) *
        (Real.exp (-((τ - R) - s)) / (1 - Real.exp (-((τ - R) - s))) ^ δ) := by
    ext s
    have hexp : Real.exp s = Real.exp (τ - R) * Real.exp (-((τ - R) - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub : τ - s - R = (τ - R) - s := by ring
    rw [hexp, hsub, mul_div_assoc]
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ Real.exp (-u) / (1 - Real.exp (-u)) ^ δ) (τ - R)]
  simp only [sub_zero, sub_self]
  calc Real.exp (τ - R) * ∫ u in (0 : ℝ)..(τ - R), Real.exp (-u) / (1 - Real.exp (-u)) ^ δ
      ≤ Real.exp (τ - R) * (1 / (1 - δ)) :=
        mul_le_mul_of_nonneg_left (integral_kernel_shifted_le hδ0 hδ1 hb) (Real.exp_pos _).le
    _ = Real.exp (τ - R) / (1 - δ) := by ring

/-- **Velázquez singular quadratic Grönwall inequality (`lem:Gro`).**
If `H` is continuous and nonnegative on `[0, T_max]` (`0 < T_max`), `0 < ε`, and
`H` satisfies the singular integral inequality on `(0, T_max]`, then `H τ ≤ 2 * ε * exp τ` for
every `τ ∈ [0, T_max]` with `ε * exp τ ≤ velazquezGronwallBound δ C R`. -/
theorem velazquezGronwall_le {δ C R ε T_max : ℝ} {H : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) (hR : 0 < R)
    (hε0 : 0 < ε) (hT : 0 < T_max)
    (hH_cont : ContinuousOn H (Icc 0 T_max))
    (hH_nn : ∀ τ ∈ Icc 0 T_max, 0 ≤ H τ)
    (hineq : ∀ τ ∈ Ioc 0 T_max,
      H τ ≤ ε * Real.exp τ +
        C * ∫ s in (0 : ℝ)..max (τ - R) 0,
          Real.exp (τ - s) * (H s) ^ 2 / (1 - Real.exp (-(τ - s - R))) ^ δ)
    {τ : ℝ} (hτ_mem : τ ∈ Icc 0 T_max) (hτθ : ε * Real.exp τ ≤ velazquezGronwallBound δ C R) :
    H τ ≤ 2 * ε * Real.exp τ := by
  set θ : ℝ := velazquezGronwallBound δ C R
  have hH_le_R : ∀ t ∈ Ioc 0 (min R T_max), H t ≤ ε * Real.exp t := by
    intro t ht
    have ht_mem : t ∈ Ioc 0 T_max := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hmax : max (t - R) 0 = 0 := max_eq_right (sub_nonpos.mpr (ht.2.trans (min_le_left _ _)))
    have ht_ineq := hineq t ht_mem
    rw [hmax, intervalIntegral.integral_same, mul_zero, add_zero] at ht_ineq
    exact ht_ineq
  have hH0 : H 0 ≤ ε := by
    have htendH : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) :=
      ((hH_cont 0 (left_mem_Icc.mpr hT.le)).mono Ioo_subset_Icc_self).tendsto.mono_left
        (nhdsWithin_Ioo_eq_nhdsGT hT).symm.le
    have htendE : Tendsto (fun t : ℝ ↦ ε * Real.exp t) (𝓝[>] 0) (𝓝 ε) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ ε * Real.exp t) 0 :=
        continuousAt_const.mul Real.continuous_exp.continuousAt
      simpa [Real.exp_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] 0, H t ≤ ε * Real.exp t := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hR hT)) fun t ht ↦ ?_
      exact hH_le_R t ⟨ht.1, ht.2.le⟩
    exact le_of_tendsto_of_tendsto htendH htendE hev
  by_contra hbad
  push Not at hbad
  let S : Set ℝ := {t ∈ Icc 0 T_max | ε * Real.exp t ≤ θ ∧ 2 * ε * Real.exp t ≤ H t}
  have hS_ne : S.Nonempty := ⟨τ, hτ_mem, hτθ, hbad.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Icc 0 T_max) := isClosed_Icc
    have h2 : IsClosed {t : ℝ | ε * Real.exp t ≤ θ} :=
      isClosed_le (continuous_const.mul Real.continuous_exp) continuous_const
    have h3eq : {t ∈ Icc 0 T_max | 2 * ε * Real.exp t ≤ H t} =
        Icc 0 T_max ∩ (fun t : ℝ ↦ H t - 2 * ε * Real.exp t) ⁻¹' Ici 0 := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
    have h3 : IsClosed {t ∈ Icc 0 T_max | 2 * ε * Real.exp t ≤ H t} := by
      have hsub : ContinuousOn (fun t : ℝ ↦ H t - 2 * ε * Real.exp t) (Icc 0 T_max) :=
        hH_cont.sub ((continuous_const.mul continuous_const).mul Real.continuous_exp).continuousOn
      rw [h3eq]
      exact hsub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSeq : S = (Icc 0 T_max ∩ {t : ℝ | ε * Real.exp t ≤ θ}) ∩
        {t ∈ Icc 0 T_max | 2 * ε * Real.exp t ≤ H t} := by
      ext t
      simp only [S, mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hSeq]
    exact (h1.inter h2).inter h3
  set τ₁ : ℝ := sInf S
  have hτ₁_mem : τ₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ₁_gt_R : R < τ₁ := by
    by_contra hle
    push Not at hle
    have hlt_exp : H τ₁ < 2 * ε * Real.exp τ₁ := by
      rcases eq_or_lt_of_le hτ₁_mem.1.1 with h0 | hpos
      · rw [← h0, Real.exp_zero, mul_one]; linarith
      · have := hH_le_R τ₁ ⟨hpos, le_min hle hτ₁_mem.1.2⟩
        linarith [mul_pos hε0 (Real.exp_pos τ₁)]
    linarith [hτ₁_mem.2.2]
  have hτ₁_Ioc : τ₁ ∈ Ioc 0 T_max := ⟨hR.trans hτ₁_gt_R, hτ₁_mem.1.2⟩
  have hH_lt_on : ∀ s ∈ Ico 0 τ₁, H s < 2 * ε * Real.exp s := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ₁_mem.1.2⟩,
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2.le) hε0.le).trans hτ₁_mem.2.1, hge⟩
    exact (csInf_le hS_bdd hs_mem).not_gt hs.2
  have hH_le_sub : ∀ s ∈ Icc 0 (τ₁ - R), H s ≤ 2 * ε * Real.exp s :=
    fun s hs ↦ (hH_lt_on s ⟨hs.1, hs.2.trans_lt (sub_lt_self τ₁ hR)⟩).le
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp s / (1 - Real.exp (-(τ₁ - s - R))) ^ δ) volume 0 (τ₁ - R) :=
    integrable_kernel_tau hδ0.le hδ1 hτ₁_gt_R
  have hint_upper : IntervalIntegrable
      (fun s : ℝ ↦ 4 * ε ^ 2 * Real.exp τ₁ *
        (Real.exp s / (1 - Real.exp (-(τ₁ - s - R))) ^ δ)) volume 0 (τ₁ - R) :=
    hint_rhs.const_mul _
  have hint_lhs : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (τ₁ - s) * (H s) ^ 2 / (1 - Real.exp (-(τ₁ - s - R))) ^ δ)
      volume 0 (τ₁ - R) := by
    have hτR_pos : 0 ≤ τ₁ - R := (sub_pos.mpr hτ₁_gt_R).le
    have hτR_le : τ₁ - R ≤ T_max := (sub_lt_self τ₁ hR).le.trans hτ₁_mem.1.2
    have hsm : AEStronglyMeasurable
        (fun s : ℝ ↦ Real.exp (τ₁ - s) * (H s) ^ 2 / (1 - Real.exp (-(τ₁ - s - R))) ^ δ)
        (volume.restrict (uIoc 0 (τ₁ - R))) := by
      rw [uIoc_of_le hτR_pos]
      have hH_sm : AEStronglyMeasurable H (volume.restrict (Ioc 0 (τ₁ - R))) :=
        (hH_cont.mono (Icc_subset_Icc_right hτR_le)).aestronglyMeasurable measurableSet_Icc
          |>.mono_set Ioc_subset_Icc_self
      have hnum : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (τ₁ - s) * (H s) ^ 2)
          (volume.restrict (Ioc 0 (τ₁ - R))) :=
        ((Continuous.aestronglyMeasurable (by fun_prop)).restrict).mul (hH_sm.pow 2)
      have hden_meas : Measurable (fun s : ℝ ↦ ((1 - Real.exp (-(τ₁ - s - R))) ^ δ)⁻¹) :=
        (Measurable.pow_const
          (measurable_const.sub (Real.continuous_exp.comp (by fun_prop)).measurable) δ).inv
      exact (hnum.mul hden_meas.aestronglyMeasurable.restrict).congr
        (ae_of_all _ fun s ↦ (div_eq_mul_inv _ _).symm)
    refine hint_upper.mono_fun' hsm ?_
    rw [uIoc_of_le hτR_pos]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hs_cc : s ∈ Icc 0 (τ₁ - R) := ⟨hs.1.le, hs.2⟩
    have hs_T : s ∈ Icc 0 T_max := ⟨hs_cc.1, hs_cc.2.trans hτR_le⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · dsimp only
      simp [Real.zero_rpow hδ0.ne']
    · have hdenom_pos : 0 < (1 - Real.exp (-(τ₁ - s - R))) ^ δ :=
        Real.rpow_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) _
      have hH_sq : (H s) ^ 2 ≤ (2 * ε * Real.exp s) ^ 2 :=
        pow_le_pow_left₀ (hH_nn s hs_T) (hH_le_sub s hs_cc) 2
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        hdenom_pos.le), mul_div_assoc', div_le_div_iff_of_pos_right hdenom_pos]
      calc Real.exp (τ₁ - s) * (H s) ^ 2
          ≤ Real.exp (τ₁ - s) * (2 * ε * Real.exp s) ^ 2 :=
            mul_le_mul_of_nonneg_left hH_sq (Real.exp_pos _).le
        _ = 4 * ε ^ 2 * Real.exp τ₁ * Real.exp s := by
            have he : Real.exp (τ₁ - s) * Real.exp s ^ 2 = Real.exp τ₁ * Real.exp s := by
              rw [sq, ← mul_assoc, ← Real.exp_add, show (τ₁ - s) + s = τ₁ by ring]
            calc Real.exp (τ₁ - s) * (2 * ε * Real.exp s) ^ 2
                = 4 * ε ^ 2 * (Real.exp (τ₁ - s) * Real.exp s ^ 2) := by ring
              _ = 4 * ε ^ 2 * Real.exp τ₁ * Real.exp s := by rw [he]; ring
  have hint_mono :
      ∫ s in (0 : ℝ)..(τ₁ - R),
          Real.exp (τ₁ - s) * (H s) ^ 2 / (1 - Real.exp (-(τ₁ - s - R))) ^ δ ≤
        ∫ s in (0 : ℝ)..(τ₁ - R),
          4 * ε ^ 2 * Real.exp τ₁ * (Real.exp s / (1 - Real.exp (-(τ₁ - s - R))) ^ δ) := by
    refine intervalIntegral.integral_mono_on (sub_pos.mpr hτ₁_gt_R).le hint_lhs hint_upper
      fun s hs ↦ ?_
    have hs_T : s ∈ Icc 0 T_max := ⟨hs.1, hs.2.trans ((sub_lt_self τ₁ hR).le.trans hτ₁_mem.1.2)⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [Real.zero_rpow hδ0.ne']
    · have hdenom_pos : 0 < (1 - Real.exp (-(τ₁ - s - R))) ^ δ :=
        Real.rpow_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) _
      have hH_sq : (H s) ^ 2 ≤ (2 * ε * Real.exp s) ^ 2 :=
        pow_le_pow_left₀ (hH_nn s hs_T) (hH_le_sub s hs) 2
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hdenom_pos]
      calc Real.exp (τ₁ - s) * (H s) ^ 2
          ≤ Real.exp (τ₁ - s) * (2 * ε * Real.exp s) ^ 2 :=
            mul_le_mul_of_nonneg_left hH_sq (Real.exp_pos _).le
        _ = 4 * ε ^ 2 * Real.exp τ₁ * Real.exp s := by
            have he : Real.exp (τ₁ - s) * Real.exp s ^ 2 = Real.exp τ₁ * Real.exp s := by
              rw [sq, ← mul_assoc, ← Real.exp_add, show (τ₁ - s) + s = τ₁ by ring]
            calc Real.exp (τ₁ - s) * (2 * ε * Real.exp s) ^ 2
                = 4 * ε ^ 2 * (Real.exp (τ₁ - s) * Real.exp s ^ 2) := by ring
              _ = 4 * ε ^ 2 * Real.exp τ₁ * Real.exp s := by rw [he]; ring
  have hmax_eq : max (τ₁ - R) 0 = τ₁ - R := max_eq_left (sub_pos.mpr hτ₁_gt_R).le
  have hineq₁ := hineq τ₁ hτ₁_Ioc
  rw [hmax_eq] at hineq₁
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hint_bound :
      C * ∫ s in (0 : ℝ)..(τ₁ - R),
          Real.exp (τ₁ - s) * (H s) ^ 2 / (1 - Real.exp (-(τ₁ - s - R))) ^ δ ≤
        (1 / 2 : ℝ) * (ε * Real.exp τ₁) := by
    calc C * ∫ s in (0 : ℝ)..(τ₁ - R),
            Real.exp (τ₁ - s) * (H s) ^ 2 / (1 - Real.exp (-(τ₁ - s - R))) ^ δ
        ≤ C * ∫ s in (0 : ℝ)..(τ₁ - R),
            4 * ε ^ 2 * Real.exp τ₁ * (Real.exp s / (1 - Real.exp (-(τ₁ - s - R))) ^ δ) :=
          mul_le_mul_of_nonneg_left hint_mono hC.le
      _ = C * (4 * ε ^ 2 * Real.exp τ₁ *
            ∫ s in (0 : ℝ)..(τ₁ - R), Real.exp s / (1 - Real.exp (-(τ₁ - s - R))) ^ δ) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ C * (4 * ε ^ 2 * Real.exp τ₁ * (Real.exp (τ₁ - R) / (1 - δ))) := by
          gcongr
          exact integral_kernel_tau_le hδ0.le hδ1 hτ₁_gt_R
      _ = (4 * C * Real.exp (-R) / (1 - δ)) * (ε * Real.exp τ₁) * (ε * Real.exp τ₁) := by
          have hexp :
              Real.exp τ₁ * Real.exp (τ₁ - R) = Real.exp (-R) * Real.exp τ₁ * Real.exp τ₁ := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc C * (4 * ε ^ 2 * Real.exp τ₁ * (Real.exp (τ₁ - R) / (1 - δ)))
              = (4 * C / (1 - δ)) * ε ^ 2 * (Real.exp τ₁ * Real.exp (τ₁ - R)) := by ring
            _ = (4 * C / (1 - δ)) * ε ^ 2 * (Real.exp (-R) * Real.exp τ₁ * Real.exp τ₁) := by
                rw [hexp]
            _ = (4 * C * Real.exp (-R) / (1 - δ)) * (ε * Real.exp τ₁) * (ε * Real.exp τ₁) := by
                ring
      _ ≤ (4 * C * Real.exp (-R) / (1 - δ)) * θ * (ε * Real.exp τ₁) := by
          gcongr
          exact hτ₁_mem.2.1
      _ = (1 / 2 : ℝ) * (ε * Real.exp τ₁) := by
          have hcoef : (4 * C * Real.exp (-R) / (1 - δ)) * θ = 1 / 2 := by
            simp only [θ, velazquezGronwallBound_def]
            rw [Real.exp_neg]
            field_simp
            norm_num
          rw [hcoef]
  linarith [hτ₁_mem.2.2, mul_pos hε0 (Real.exp_pos τ₁)]

/-- **Shifted-interval Velázquez singular quadratic Grönwall inequality.**
If `g` is continuous and nonnegative on `[s₀, s₁]` with `s₀ < s₁`, `0 < ε`, and
`g τ ≤ ε * exp (τ - s₀) + C * ∫ t in s₀..max s₀ (τ - R),`
`exp (τ - t) * (g t)^2 / (1 - exp (-(τ - t - R)))^δ` for all `τ ∈ (s₀, s₁]`, then
`g τ ≤ 2 * ε * exp (τ - s₀)` whenever `ε * exp (τ - s₀) ≤ velazquezGronwallBound δ C R`. -/
theorem velazquezGronwall_shift_le {δ C R ε s₀ s₁ : ℝ} {g : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) (hR : 0 < R)
    (hε0 : 0 < ε) (hs : s₀ < s₁)
    (hg_cont : ContinuousOn g (Icc s₀ s₁))
    (hg_nn : ∀ τ ∈ Icc s₀ s₁, 0 ≤ g τ)
    (hineq : ∀ τ ∈ Ioc s₀ s₁,
      g τ ≤ ε * Real.exp (τ - s₀) +
        C * ∫ t in s₀..max s₀ (τ - R),
          Real.exp (τ - t) * (g t) ^ 2 / (1 - Real.exp (-(τ - t - R))) ^ δ)
    {τ : ℝ} (hτ_mem : τ ∈ Icc s₀ s₁)
    (hτθ : ε * Real.exp (τ - s₀) ≤ velazquezGronwallBound δ C R) :
    g τ ≤ 2 * ε * Real.exp (τ - s₀) := by
  let H : ℝ → ℝ := fun u ↦ g (s₀ + u)
  have hH_cont : ContinuousOn H (Icc 0 (s₁ - s₀)) := by
    refine hg_cont.comp (continuous_const.add continuous_id).continuousOn ?_
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hH_nn : ∀ u ∈ Icc 0 (s₁ - s₀), 0 ≤ H u := fun u hu ↦
    hg_nn (s₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hineqH : ∀ u ∈ Ioc 0 (s₁ - s₀),
      H u ≤ ε * Real.exp u +
        C * ∫ s in (0 : ℝ)..max (u - R) 0,
          Real.exp (u - s) * (H s) ^ 2 / (1 - Real.exp (-(u - s - R))) ^ δ := by
    intro u hu
    have hτ' : s₀ + u ∈ Ioc s₀ s₁ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hgτ := hineq (s₀ + u) hτ'
    have hshift :
        ∫ t in s₀..max s₀ (s₀ + u - R),
          Real.exp (s₀ + u - t) * (g t) ^ 2 / (1 - Real.exp (-(s₀ + u - t - R))) ^ δ =
        ∫ s in (0 : ℝ)..max (u - R) 0,
          Real.exp (u - s) * (H s) ^ 2 / (1 - Real.exp (-(u - s - R))) ^ δ := by
      have hmax : max s₀ (s₀ + u - R) = s₀ + max (u - R) 0 := by
        rw [add_sub_assoc, max_comm (u - R) 0]
        conv_lhs => arg 1; rw [← add_zero s₀]
        rw [← add_max s₀ 0 (u - R)]
      rw [hmax]
      conv_lhs =>
        arg 2
        rw [← add_zero s₀]
      rw [← intervalIntegral.integral_comp_add_left
        (fun t ↦ Real.exp (s₀ + u - t) * (g t) ^ 2 / (1 - Real.exp (-(s₀ + u - t - R))) ^ δ)
        s₀ (a := 0) (b := max (u - R) 0)]
      congr 1 with s
      simp only [H]
      have h1 : s₀ + u - (s₀ + s) = u - s := by ring
      rw [h1]
    rw [hshift] at hgτ
    simpa [H] using hgτ
  have hres := velazquezGronwall_le hδ0 hδ1 hC hR hε0 (sub_pos.mpr hs) hH_cont hH_nn hineqH
    (τ := τ - s₀) ⟨sub_nonneg.mpr hτ_mem.1, sub_le_sub_right hτ_mem.2 s₀⟩ hτθ
  simpa [H] using hres

private lemma integrable_counterexample_kernel {δ t R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hRt : R < t) {H : ℝ → ℝ} (hH : Continuous H) :
    IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ)
      volume 0 (t - R) := by
  have htR : 0 ≤ t - R := (sub_pos.mpr hRt).le
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t - R)).exists_bound_of_continuousOn
    (hH.continuousOn)
  have hint_ker := integrable_kernel_tau hδ0.le hδ1 hRt
  have hint_up : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp t * B ^ 2 * (Real.exp s / (1 - Real.exp (-(t - s - R))) ^ δ))
      volume 0 (t - R) := hint_ker.const_mul _
  have hsm : AEStronglyMeasurable
      (fun s : ℝ ↦ Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ)
      (volume.restrict (uIoc 0 (t - R))) := by
    have hmeas : Measurable
        (fun s : ℝ ↦ Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ) := by
      refine Measurable.div ?_ ?_
      · exact (Real.continuous_exp.comp (by fun_prop)).measurable.mul (hH.measurable.pow_const 2)
      · exact Measurable.pow_const
          (measurable_const.sub (Real.continuous_exp.comp (by fun_prop)).measurable) δ
    exact hmeas.aestronglyMeasurable.restrict
  refine hint_up.mono_fun' hsm ?_
  rw [uIoc_of_le htR]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · dsimp only
    simp [Real.zero_rpow hδ0.ne']
  · have hden : 0 < (1 - Real.exp (-(t - s - R))) ^ δ :=
      Real.rpow_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) _
    have hHs : |H s| ≤ B := hB s ⟨hs.1.le, hs.2⟩
    have hHsq : (H s) ^ 2 ≤ B ^ 2 := sq_le_sq' (neg_le_of_abs_le hHs) (le_of_abs_le hHs)
    have hexp_le : Real.exp (t - s) ≤ Real.exp t * Real.exp s := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hs.1])
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      hden.le), mul_div_assoc', div_le_div_iff_of_pos_right hden]
    calc Real.exp (t - s) * (H s) ^ 2
        ≤ (Real.exp t * Real.exp s) * B ^ 2 :=
          mul_le_mul hexp_le hHsq (sq_nonneg _) (by positivity)
      _ = Real.exp t * B ^ 2 * Real.exp s := by ring

/-- **Sharpness of nonnegativity in Velázquez's singular Grönwall lemma (`lem:Gro`).**
For all `δ ∈ (0, 1)`, `C, R, θ, ε₀ > 0`, without `0 ≤ H`, there exist `ε ∈ (0, ε₀)`, `τ > 0`, and
a globally continuous function `H : ℝ → ℝ` satisfying the singular integral inequality for **all**
`t > 0` and `ε * exp τ ≤ θ`, while `2 * ε * exp τ < H τ`. -/
theorem velazquezGronwall_counterexample_without_nonneg {δ C R θ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) (hR : 0 < R) (hθ : 0 < θ) (hε₀ : 0 < ε₀) :
    ∃ ε > 0, ε < ε₀ ∧ ∃ τ > 0, ε * Real.exp τ ≤ θ ∧
      ∃ H : ℝ → ℝ, Continuous H ∧
        (∀ t > 0,
          H t ≤ ε * Real.exp t +
            C * ∫ s in (0 : ℝ)..max (t - R) 0,
              Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ) ∧
        2 * ε * Real.exp τ < H τ := by
  set r₀ : ℝ := min 1 (R / 2)
  have hr₀_pos : 0 < r₀ := lt_min one_pos (half_pos hR)
  have hr₀_le : r₀ ≤ R / 2 := min_le_right _ _
  set τ₀ : ℝ := R + r₀
  set ε : ℝ := min (ε₀ / 2) (θ * Real.exp (-τ₀) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by positivity)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hτ₀_θ : ε * Real.exp τ₀ ≤ θ := by
    have h1 : ε ≤ θ * Real.exp (-τ₀) / 2 := min_le_right _ _
    calc ε * Real.exp τ₀
        ≤ (θ * Real.exp (-τ₀) / 2) * Real.exp τ₀ :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = θ / 2 := by
          rw [mul_div_right_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ θ := half_le_self hθ.le
  set M : ℝ := max (ε * Real.exp R * (R / 2 + 1)) (Real.sqrt (4 * ε * Real.exp τ₀ / (C * r₀)))
  have hM_pos : 0 < M := lt_max_of_lt_left (by positivity)
  have hM_line : ε * Real.exp R * (R / 2) ≤ M + ε * Real.exp R := by
    have h1 : ε * Real.exp R * (R / 2 + 1) ≤ M := le_max_left _ _
    nlinarith [mul_pos hε_pos (Real.exp_pos R)]
  have hM_sq : 4 * ε * Real.exp τ₀ / (C * r₀) ≤ M ^ 2 := by
    have h1 : Real.sqrt (4 * ε * Real.exp τ₀ / (C * r₀)) ≤ M := le_max_right _ _
    calc 4 * ε * Real.exp τ₀ / (C * r₀)
        = (Real.sqrt (4 * ε * Real.exp τ₀ / (C * r₀))) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hCM_const : 4 * ε * Real.exp τ₀ ≤ C * M ^ 2 * r₀ := by
    have h1 := (div_le_iff₀ (mul_pos hC hr₀_pos)).mp hM_sq
    linarith
  have hCM_lin : 2 * ε * Real.exp τ₀ / r₀ ≤ C * M ^ 2 := by
    rw [div_le_iff₀ hr₀_pos]
    linarith [show 0 ≤ ε * Real.exp τ₀ by positivity]
  have hCM_three : 3 * ε * Real.exp τ₀ ≤ C * M ^ 2 * r₀ := by
    linarith [show 0 ≤ ε * Real.exp τ₀ by positivity]
  let H : ℝ → ℝ := fun t ↦
    if t ≤ R / 2 then -M
    else if t ≤ R then -M + (ε * Real.exp R + M) * ((t - R / 2) / (R / 2))
    else if t ≤ τ₀ then ε * Real.exp t * (1 + 2 * (t - R) / r₀)
    else max 0 (3 * ε * Real.exp τ₀ * (1 - (t - τ₀)))
  have hH_cont : Continuous H := by
    have h1 : Continuous (fun _ : ℝ ↦ -M) := continuous_const
    have h2 : Continuous (fun t : ℝ ↦ -M + (ε * Real.exp R + M) * ((t - R / 2) / (R / 2))) := by
      fun_prop
    have h3 : Continuous (fun t : ℝ ↦ ε * Real.exp t * (1 + 2 * (t - R) / r₀)) := by fun_prop
    have h4 : Continuous (fun t : ℝ ↦ max 0 (3 * ε * Real.exp τ₀ * (1 - (t - τ₀)))) := by
      fun_prop
    refine h1.if (fun t ht ↦ ?_) (h2.if (fun t ht ↦ ?_) (h3.if (fun t ht ↦ ?_) h4))
    · have hR2 : t = R / 2 := by
        simpa [frontier_Iic] using (show t ∈ frontier (Iic (R / 2)) from ht)
      rw [hR2]
      have hle : R / 2 ≤ R := by linarith
      rw [ite_eq_left hle, sub_self, zero_div, mul_zero, add_zero]
    · have hR_eq : t = R := by
        simpa [frontier_Iic] using (show t ∈ frontier (Iic R) from ht)
      rw [hR_eq]
      have hle : R ≤ τ₀ := by simp only [τ₀]; linarith
      rw [ite_eq_left hle]
      have hne : (R / 2 : ℝ) ≠ 0 := (half_pos hR).ne'
      field_simp [hne, hr₀_pos.ne']
      ring
    · have hτ_eq : t = τ₀ := by
        simpa [frontier_Iic] using (show t ∈ frontier (Iic τ₀) from ht)
      rw [hτ_eq]
      have hsub : τ₀ - R = r₀ := by simp only [τ₀]; ring
      rw [hsub, sub_self, sub_zero, mul_div_cancel_right₀ _ hr₀_pos.ne']
      have hnn : 0 ≤ 3 * ε * Real.exp τ₀ * 1 := by positivity
      rw [max_eq_right hnn]
      ring
  have hH_val_R2 : ∀ s, s ≤ R / 2 → H s = -M := fun s hs ↦ ite_eq_left hs
  have hint_lower_on : ∀ t b : ℝ, R < t → 0 ≤ b → b ≤ min r₀ (t - R) →
      M ^ 2 * b ≤ ∫ s in (0 : ℝ)..b,
        Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ := by
    intro t b hRt hb0 hbm
    have hb_r0 : b ≤ r₀ := hbm.trans (min_le_left _ _)
    have hb_tR : b ≤ t - R := hbm.trans (min_le_right _ _)
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ M ^ 2) volume 0 b :=
      intervalIntegrable_const
    have hint_t := integrable_counterexample_kernel hδ0 hδ1 hRt hH_cont
    have hint_b : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ)
        volume 0 b :=
      hint_t.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le (sub_pos.mpr hRt).le]; exact ⟨hb0, hb_tR⟩))
    rw [intervalIntegral.integral_of_le hb0,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hmono : ∫ s in Ioo 0 b, (M ^ 2 : ℝ) ≤ ∫ s in Ioo 0 b,
        Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ := by
      refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun s hs ↦ ?_
      · exact hconst_int.1.mono_set Ioo_subset_Ioc_self
      · exact hint_b.1.mono_set Ioo_subset_Ioc_self
      · have hsR2 : s ≤ R / 2 := hs.2.le.trans (hb_r0.trans hr₀_le)
        rw [hH_val_R2 s hsR2, neg_sq]
        have harg_pos : 0 < t - s - R := by linarith [hs.2, hb_tR]
        have hexp1 : 1 ≤ Real.exp (t - s) := Real.one_le_exp (by linarith [hR, harg_pos])
        have hden_pos : 0 < (1 - Real.exp (-(t - s - R))) ^ δ :=
          Real.rpow_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) _
        have hden_le : (1 - Real.exp (-(t - s - R))) ^ δ ≤ 1 := by
          have hbase : 1 - Real.exp (-(t - s - R)) ≤ 1 := by linarith [Real.exp_pos (-(t - s - R))]
          have hbase_nn : 0 ≤ 1 - Real.exp (-(t - s - R)) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          exact Real.rpow_le_one hbase_nn hbase hδ0.le
        rw [le_div_iff₀ hden_pos]
        calc M ^ 2 * (1 - Real.exp (-(t - s - R))) ^ δ
            ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hden_le (sq_nonneg M)
          _ = 1 * M ^ 2 := by ring
          _ ≤ Real.exp (t - s) * M ^ 2 := mul_le_mul_of_nonneg_right hexp1 (sq_nonneg M)
    have hconst_eval : ∫ _ in Ioo 0 b, (M ^ 2 : ℝ) = M ^ 2 * b := by
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb0]
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rwa [hconst_eval] at hmono
  refine ⟨ε, hε_pos, hε_lt, τ₀, by positivity, hτ₀_θ, H, hH_cont, fun t ht ↦ ?_, ?_⟩
  · by_cases ht1 : t ≤ R / 2
    · have hH_eq : H t = -M := ite_eq_left ht1
      rw [hH_eq, max_eq_right (by linarith), intervalIntegral.integral_same, mul_zero, add_zero]
      linarith [hM_pos, mul_pos hε_pos (Real.exp_pos t)]
    · push Not at ht1
      by_cases ht2 : t ≤ R
      · have hmax : max (t - R) 0 = 0 := max_eq_right (sub_nonpos.mpr ht2)
        have hH_eq : H t = -M + (ε * Real.exp R + M) * ((t - R / 2) / (R / 2)) := by
          dsimp only [H]
          rw [ite_eq_right ht1.not_ge, ite_eq_left ht2]
        rw [hH_eq, hmax, intervalIntegral.integral_same, mul_zero, add_zero]
        have hline_eq : -M + (ε * Real.exp R + M) * ((t - R / 2) / (R / 2)) =
            ε * Real.exp R - ((ε * Real.exp R + M) / (R / 2)) * (R - t) := by
          have hne : (R / 2 : ℝ) ≠ 0 := (half_pos hR).ne'
          field_simp [hne]
          ring
        have hslope : ε * Real.exp R ≤ (ε * Real.exp R + M) / (R / 2) := by
          rw [le_div_iff₀ (half_pos hR)]
          linarith
        have hexp_ineq : 1 - (R - t) ≤ Real.exp (-(R - t)) := by
          linarith [Real.add_one_le_exp (-(R - t))]
        calc -M + (ε * Real.exp R + M) * ((t - R / 2) / (R / 2))
            = ε * Real.exp R - ((ε * Real.exp R + M) / (R / 2)) * (R - t) := hline_eq
          _ ≤ ε * Real.exp R - (ε * Real.exp R) * (R - t) := by
              gcongr
          _ = ε * Real.exp R * (1 - (R - t)) := by ring
          _ ≤ ε * Real.exp R * Real.exp (-(R - t)) :=
              mul_le_mul_of_nonneg_left hexp_ineq (by positivity)
          _ = ε * Real.exp t := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · push Not at ht2
        have hmax : max (t - R) 0 = t - R := max_eq_left (sub_pos.mpr ht2).le
        rw [hmax]
        by_cases ht3 : t ≤ τ₀
        · have hH_eq : H t = ε * Real.exp t * (1 + 2 * (t - R) / r₀) := by
            dsimp only [H]
            rw [ite_eq_right ht1.not_ge, ite_eq_right ht2.not_ge, ite_eq_left ht3]
          rw [hH_eq]
          have hbm : t - R ≤ min r₀ (t - R) := le_min (by linarith) le_rfl
          have hlow := hint_lower_on t (t - R) ht2 (sub_pos.mpr ht2).le hbm
          have hC_low : C * (M ^ 2 * (t - R)) ≤ C * ∫ s in (0 : ℝ)..(t - R),
              Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ :=
            mul_le_mul_of_nonneg_left hlow hC.le
          have hlin : ε * Real.exp t * (2 * (t - R) / r₀) ≤ C * (M ^ 2 * (t - R)) := by
            calc ε * Real.exp t * (2 * (t - R) / r₀)
                = (2 * ε * Real.exp t / r₀) * (t - R) := by ring
              _ ≤ (2 * ε * Real.exp τ₀ / r₀) * (t - R) := by
                  gcongr
              _ ≤ (C * M ^ 2) * (t - R) := by
                  gcongr
              _ = C * (M ^ 2 * (t - R)) := by ring
          calc ε * Real.exp t * (1 + 2 * (t - R) / r₀)
              = ε * Real.exp t + ε * Real.exp t * (2 * (t - R) / r₀) := by ring
            _ ≤ ε * Real.exp t + C * (M ^ 2 * (t - R)) := by linarith
            _ ≤ ε * Real.exp t + C * ∫ s in (0 : ℝ)..(t - R),
                  Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ := by
                linarith
        · push Not at ht3
          have hH_eq : H t = max 0 (3 * ε * Real.exp τ₀ * (1 - (t - τ₀))) := by
            dsimp only [H]
            rw [ite_eq_right ht1.not_ge, ite_eq_right ht2.not_ge,
              ite_eq_right ht3.not_ge]
          rw [hH_eq]
          have hr₀_tR : r₀ ≤ t - R := by linarith
          have hint_t := integrable_counterexample_kernel hδ0 hδ1 ht2 hH_cont
          have htR_uIcc : uIcc 0 (t - R) = Icc 0 (t - R) := uIcc_of_le (sub_pos.mpr ht2).le
          have hint_0r := hint_t.mono_set
            (uIcc_subset_uIcc_left (by rw [htR_uIcc]; exact ⟨hr₀_pos.le, hr₀_tR⟩))
          have hint_rt := hint_t.mono_set
            (uIcc_subset_uIcc_right (by rw [htR_uIcc]; exact ⟨hr₀_pos.le, hr₀_tR⟩))
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0r hint_rt
          have htail_nn : 0 ≤ ∫ s in r₀..(t - R),
              Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ := by
            refine intervalIntegral.integral_nonneg hr₀_tR fun s hs ↦ ?_
            refine div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
            exact Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.2]))) _
          have hlow := hint_lower_on t r₀ ht2 hr₀_pos.le (le_min le_rfl hr₀_tR)
          have hC_low : C * M ^ 2 * r₀ ≤ C * ∫ s in (0 : ℝ)..(t - R),
              Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ := by
            rw [← hsplit]
            calc C * M ^ 2 * r₀ = C * (M ^ 2 * r₀) := by ring
              _ ≤ C * ∫ s in (0 : ℝ)..r₀,
                    Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ :=
                  mul_le_mul_of_nonneg_left hlow hC.le
              _ ≤ C * ((∫ s in (0 : ℝ)..r₀,
                      Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ) +
                    ∫ s in r₀..(t - R),
                      Real.exp (t - s) * (H s) ^ 2 / (1 - Real.exp (-(t - s - R))) ^ δ) := by
                  gcongr; linarith
          have hH_le : max 0 (3 * ε * Real.exp τ₀ * (1 - (t - τ₀))) ≤ 3 * ε * Real.exp τ₀ := by
            refine max_le (by positivity) ?_
            nlinarith [show 0 ≤ 3 * ε * Real.exp τ₀ by positivity,
              show 1 - (t - τ₀) ≤ 1 by linarith]
          linarith [show 0 ≤ ε * Real.exp t by positivity]
  · have h1 : ¬ τ₀ ≤ R / 2 := by linarith
    have h2 : ¬ τ₀ ≤ R := by linarith
    have hH_eq : H τ₀ = ε * Real.exp τ₀ * (1 + 2 * (τ₀ - R) / r₀) := by
      dsimp only [H]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left le_rfl]
    rw [hH_eq]
    have hsub : τ₀ - R = r₀ := by simp only [τ₀]; ring
    rw [hsub, mul_div_cancel_right₀ _ hr₀_pos.ne']
    linarith [mul_pos hε_pos (Real.exp_pos τ₀)]

end VelazquezGronwall

end ODE
