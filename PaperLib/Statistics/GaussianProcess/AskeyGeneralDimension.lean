/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.GaussianProcess.CompactlySupportedCorrelation

import PaperLib.Analysis.SpecialFunctions.CosinePower
import PaperLib.Statistics.GaussianProcess.AskeyEvenDensity
import PaperLib.Statistics.GaussianProcess.AskeyKernelReduction
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# General-Dimension Askey Correlation Membership

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that the Askey (truncated power) radial correlation function
`askeyCorrelation a τ` belongs to the Euclidean isotropic correlation class $\Phi_d$ for every
spatial dimension $d \in \mathbb{N}$, scale parameter $a > 0$, and shape exponent
$\tau \ge (d + 1) / 2$.

## Main results

* `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_of_dim_add_one_div_two`: membership
  at the critical exponent $\tau = (d + 1) / 2$ in $\Phi_d$.
* `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_general`: membership
  $\varphi_{\mathrm{Ask}}(\cdot; a, \tau) \in \Phi_d$ for all $\tau \ge (d + 1) / 2$.

## References

* R. Askey, *Radial characteristic functions*, Math. Research Center Report 1262, Univ. of
  Wisconsin–Madison, 1973.
* H. Wendland, *Piecewise polynomial, positive definite and compactly supported radial functions
  of minimal degree*, Adv. Comput. Math. **4** (1995), 389–396, doi:10.1007/bf02123482.
* T. Gneiting, *Compactly supported correlation functions*, J. Multivariate Anal. **83** (2002),
  no. 2, 493–508, doi:10.1006/jmva.2001.2056.
* H. Wendland, *Scattered Data Approximation*, Cambridge Monogr. Appl. Comput. Math., vol. 17,
  Cambridge Univ. Press, 2004, doi:10.1017/cbo9780511617539.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace ProbabilityTheory

section Helpers

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n k : ℕ} {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hkn : k ≤ n) (hcd : ContDiffOn ℝ n f U) :
    ContinuousOn (iteratedDeriv k f) U := by
  have hwithin : ContinuousOn (iteratedDerivWithin k f U) U :=
    hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hkn) hU.uniqueDiffOn
  exact hwithin.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen hU hx).symm

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hcd : ContDiffAt ℝ (k + 1) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  have huniq : UniqueDiffOn ℝ (insert x (Set.univ : Set ℝ)) := by simp
  have hwithin : DifferentiableWithinAt ℝ (iteratedDerivWithin k f Set.univ) Set.univ x :=
    hcd.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self k) huniq
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    simpa only [iteratedDerivWithin_univ] using hwithin.differentiableAt Filter.univ_mem
  exact hdiff.hasDerivAt

private lemma intervalIntegral_triangle_swap {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → ℝ}
    (hint : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)))) :
    (∫ s in a..b, ∫ v in a..s, K s v) = ∫ v in a..b, ∫ s in v..b, K s v := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry F) hint
  have hrow_ae : ∀ᵐ s ∂μ, Integrable (fun v : ℝ ↦ F (s, v)) μ :=
    (MeasureTheory.integrable_prod_iff hint.aestronglyMeasurable).mp hint |>.1
  have hcol_ae : ∀ᵐ v ∂μ, Integrable (fun s : ℝ ↦ F (s, v)) μ :=
    (MeasureTheory.integrable_prod_iff' hint.aestronglyMeasurable).mp hint |>.1
  have hlhs_eq :
      (∫ s in a..b, ∫ v in a..s, K s v) = ∫ s : ℝ, (∫ v : ℝ, F (s, v) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hrow_ae, ae_restrict_mem measurableSet_Ioo] with s hs_int hs_mem
    have has : a ≤ s := hs_mem.1.le
    have hsb : s ≤ b := hs_mem.2.le
    have hIoo : IntegrableOn (fun v : ℝ ↦ F (s, v)) (Set.Ioo a b) volume := hs_int
    have hint_as : IntervalIntegrable (fun v : ℝ ↦ F (s, v)) volume a s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le has).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_right hsb))
    have hint_sb : IntervalIntegrable (fun v : ℝ ↦ F (s, v)) volume s b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_left has))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_as hint_sb
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hadd
    have hleft : (∫ v in a..s, F (s, v)) = ∫ v in a..s, K s v := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with v hv
      rw [Set.uIoc_of_le has] at hv
      simp [F, hv.2]
    have hright : (∫ v in s..b, F (s, v)) = 0 := by
      have hcongr : (∫ v in s..b, F (s, v)) = ∫ _ in s..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with v hv
        rw [Set.uIoc_of_le hsb] at hv
        simp [F, not_le.mpr hv.1]
      rw [hcongr, intervalIntegral.integral_zero]
    change (∫ v in a..s, K s v) = ∫ v in Set.Ioo a b, F (s, v)
    rw [← hadd, hleft, hright, add_zero]
  have hrhs_eq :
      (∫ v in a..b, ∫ s in v..b, K s v) = ∫ v : ℝ, (∫ s : ℝ, F (s, v) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hcol_ae, ae_restrict_mem measurableSet_Ioo] with v hv_int hv_mem
    have hav : a ≤ v := hv_mem.1.le
    have hvb : v ≤ b := hv_mem.2.le
    have hIoo : IntegrableOn (fun s : ℝ ↦ F (s, v)) (Set.Ioo a b) volume := hv_int
    have hint_av : IntervalIntegrable (fun s : ℝ ↦ F (s, v)) volume a v :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hav).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_right hvb))
    have hint_vb : IntervalIntegrable (fun s : ℝ ↦ F (s, v)) volume v b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hvb).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_left hav))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_av hint_vb
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hadd
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ v := ae_iff.mpr (by simp)
    have hleft : (∫ s in a..v, F (s, v)) = 0 := by
      have hcongr : (∫ s in a..v, F (s, v)) = ∫ _ in a..v, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with s hne_s hs
        rw [Set.uIoc_of_le hav] at hs
        simp [F, not_le.mpr (lt_of_le_of_ne hs.2 hne_s)]
      rw [hcongr, intervalIntegral.integral_zero]
    have hright : (∫ s in v..b, F (s, v)) = ∫ s in v..b, K s v := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le hvb] at hs
      simp [F, hs.1.le]
    change (∫ s in v..b, K s v) = ∫ s in Set.Ioo a b, F (s, v)
    rw [← hadd, hleft, zero_add, hright]
  exact hlhs_eq.trans (hswap.trans hrhs_eq.symm)

private lemma integrable_triangle_of_bound_right {a b : ℝ} {K : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ} (hmeas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))))
    (hB_int : IntegrableOn B (Set.Ioo a b) volume)
    (hbd : ∀ s ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, v ≤ s → ‖K s v‖ ≤ B v) :
    Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hB_prod : Integrable (fun p : ℝ × ℝ ↦ B p.2) (μ.prod μ) := by
    have hB_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ B p.2) (μ.prod μ) :=
      hB_int.aestronglyMeasurable.comp_snd
    refine (MeasureTheory.integrable_prod_iff' hB_meas).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun v ↦ integrable_const (B v)
    · have heq : (fun v : ℝ ↦ ∫ _ : ℝ, ‖B v‖ ∂μ) = fun v : ℝ ↦ μ.real Set.univ * ‖B v‖ := by
        ext v; simp [integral_const, smul_eq_mul]
      rw [heq]
      exact hB_int.norm.const_mul (μ.real Set.univ)
  have hind_eq : (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0) =
      ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (Function.uncurry K) := by
    ext p; simp [Set.indicator_apply, Function.uncurry]
  have hind_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0) (μ.prod μ) := by
    rw [hind_eq]
    exact hmeas.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  refine hB_prod.mono' hind_meas ?_
  have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Set.Ioo a b ×ˢ Set.Ioo a b := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hae_mem] with p hp
  by_cases hle : p.2 ≤ p.1
  · simp only [hle, ↓reduceIte]
    exact hbd p.1 hp.1 p.2 hp.2 hle
  · simp only [hle, ↓reduceIte, norm_zero]
    exact le_trans (norm_nonneg _) (hbd p.2 hp.2 p.2 hp.2 le_rfl)

private lemma integral_sub_inv_sqrt_mul_sub_inv_sqrt {t z : ℝ} (htz : t < z) :
    (∫ y : ℝ in t..z, (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) = Real.pi := by
  have hzt : 0 < z - t := sub_pos.mpr htz
  have hsub := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1) (c := z - t) (d := t)
    (f := fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)))
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
  rw [← hsub]
  have hcongr : (∫ u : ℝ in (0 : ℝ)..1,
        ((z - t) * u + t - t) ^ (-(1 / 2 : ℝ)) * (z - ((z - t) * u + t)) ^ (-(1 / 2 : ℝ))) =
      (z - t)⁻¹ * ∫ u : ℝ in (0 : ℝ)..1,
        u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hae] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_oo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    have hdiff1 : (z - t) * u + t - t = (z - t) * u := by ring
    have hdiff2 : z - ((z - t) * u + t) = (z - t) * (1 - u) := by ring
    have hinv_eq : (z - t) ^ (-(1 / 2 : ℝ)) * (z - t) ^ (-(1 / 2 : ℝ)) = (z - t)⁻¹ := by
      rw [← Real.rpow_add hzt, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [hdiff1, hdiff2, Real.mul_rpow hzt.le hu_oo.1.le,
      Real.mul_rpow hzt.le (sub_nonneg.mpr hu_oo.2.le),
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    calc ((z - t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) *
          ((z - t) ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ)))
        = ((z - t) ^ (-(1 / 2 : ℝ)) * (z - t) ^ (-(1 / 2 : ℝ))) *
            (u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (z - t)⁻¹ * (u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))) := by rw [hinv_eq]
  rw [hcongr, ← mul_assoc, mul_inv_cancel₀ hzt.ne', one_mul,
    TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num),
    ProbabilityTheory.beta_one_half_one_half]

private lemma intervalIntegrable_sub_inv_sqrt_mul_sub_inv_sqrt {t z : ℝ} (htz : t < z) :
    IntervalIntegrable (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)))
      volume t z := by
  let mid : ℝ := (t + z) / 2
  have htm : t ≤ mid := by dsimp [mid]; linarith
  have hmz : mid ≤ z := by dsimp [mid]; linarith
  have hhalf_pos : 0 < (z - t) / 2 := by linarith
  have hint_left : IntervalIntegrable
      (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) volume t mid := by
    have hdom_shift : IntervalIntegrable
        (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ))) volume t mid := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := mid - t)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right t
      rw [zero_add, sub_add_cancel] at h0
      exact h0
    have hdom : IntervalIntegrable
        (fun y : ℝ ↦ ((z - t) / 2) ^ (-(1 / 2 : ℝ)) * (y - t) ^ (-(1 / 2 : ℝ))) volume t mid :=
      hdom_shift.const_mul _
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)))
        (volume.restrict (Set.uIoc t mid)) := by
      rw [Set.uIoc_of_le htm, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hc : ContinuousOn
          (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) (Set.Ioo t mid) :=
        ((continuous_id.sub continuous_const).continuousOn.rpow_const
          fun y (hy : y ∈ Set.Ioo t mid) ↦ Or.inl (sub_pos.mpr hy.1).ne').mul
          ((continuous_const.sub continuous_id).continuousOn.rpow_const
            fun y (hy : y ∈ Set.Ioo t mid) ↦ Or.inl (sub_pos.mpr (lt_of_lt_of_le hy.2 hmz)).ne')
      exact hc.aestronglyMeasurable measurableSet_Ioo
    refine hdom.mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le htm] at hy
    have hzy : (z - t) / 2 ≤ z - y := by dsimp [mid] at hy; linarith [hy.2]
    have hr : (z - y) ^ (-(1 / 2 : ℝ)) ≤ ((z - t) / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hzy (by norm_num)
    have hnn : 0 ≤ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy.1.le) _)
        (Real.rpow_nonneg (by linarith [hy.2, hmz]) _)
    rw [Real.norm_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (sub_nonneg.mpr hy.1.le) _)
  have hint_right : IntervalIntegrable
      (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) volume mid z := by
    have hdom_shift : IntervalIntegrable
        (fun y : ℝ ↦ (z - y) ^ (-(1 / 2 : ℝ))) volume mid z := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := z - mid)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left z
      rw [sub_zero, show z - (z - mid) = mid by ring] at h0
      exact h0.symm
    have hdom : IntervalIntegrable
        (fun y : ℝ ↦ ((z - t) / 2) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) volume mid z :=
      hdom_shift.const_mul _
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)))
        (volume.restrict (Set.uIoc mid z)) := by
      rw [Set.uIoc_of_le hmz, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hc : ContinuousOn
          (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) (Set.Ioo mid z) :=
        ((continuous_id.sub continuous_const).continuousOn.rpow_const
          fun y (hy : y ∈ Set.Ioo mid z) ↦ Or.inl (sub_pos.mpr (lt_of_le_of_lt htm hy.1)).ne').mul
          ((continuous_const.sub continuous_id).continuousOn.rpow_const
            fun y (hy : y ∈ Set.Ioo mid z) ↦ Or.inl (sub_pos.mpr hy.2).ne')
      exact hc.aestronglyMeasurable measurableSet_Ioo
    refine hdom.mono_fun' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le hmz] at hy
    have hyt : (z - t) / 2 ≤ y - t := by dsimp [mid] at hy; linarith [hy.1]
    have hr : (y - t) ^ (-(1 / 2 : ℝ)) ≤ ((z - t) / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hyt (by norm_num)
    have hnn : 0 ≤ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hy.1, htm]) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
  exact hint_left.trans hint_right

private lemma integrable_triangle_beta_half (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then (p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ)) else 0)
      ((volume.restrict (Set.Ioo t 1)).prod (volume.restrict (Set.Ioo t 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo t 1)
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 then (p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ)) else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hm : Measurable F :=
      Measurable.ite (measurableSet_le continuous_snd.measurable continuous_fst.measurable)
        (((continuous_snd.sub continuous_const).measurable.pow_const _).mul
          ((continuous_fst.sub continuous_snd).measurable.pow_const _)) measurable_const
    exact hm.aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff hF_meas]
  have hrow : ∀ z ∈ Set.Ioo t 1, Integrable (fun y : ℝ ↦ F (z, y)) μ ∧
      (∫ y : ℝ, ‖F (z, y)‖ ∂μ) = Real.pi := by
    intro z hz
    have hIoo_tz : IntegrableOn
        (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) (Set.Ioo t z) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.1.le).mp
        (intervalIntegrable_sub_inv_sqrt_mul_sub_inv_sqrt hz.1)
    have hF_ind : ∀ᵐ y : ℝ ∂μ, F (z, y) =
        (Set.Ioo t z).indicator
          (fun y : ℝ ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ))) y := by
      have hae_ne : ∀ᵐ y : ℝ ∂μ, y ≠ z := ae_restrict_of_ae (ae_iff.mpr (by simp))
      dsimp only [μ]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with y hy hyz
      by_cases hyz_lt : y < z
      · simp [F, hyz_lt.le, Set.indicator_of_mem (s := Set.Ioo t z) ⟨hy.1, hyz_lt⟩]
      · have hgt : z < y := lt_of_le_of_ne (not_lt.mp hyz_lt) hyz.symm
        simp [F, not_le.mpr hgt,
          Set.indicator_of_notMem (s := Set.Ioo t z) fun h ↦ (not_lt.mpr h.2.le) hgt]
    have hInt_F : Integrable (fun y : ℝ ↦ F (z, y)) μ :=
      ((hIoo_tz.integrable_indicator measurableSet_Ioo).mono_measure
        Measure.restrict_le_self).congr (hF_ind.mono fun _ h ↦ h.symm)
    have hnorm_eq : (∫ y : ℝ, ‖F (z, y)‖ ∂μ) =
        ∫ y : ℝ in t..z, (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) := by
      calc (∫ y : ℝ, ‖F (z, y)‖ ∂μ)
          = ∫ y : ℝ, ‖(Set.Ioo t z).indicator
              (fun w : ℝ ↦ (w - t) ^ (-(1 / 2 : ℝ)) * (z - w) ^ (-(1 / 2 : ℝ))) y‖ ∂μ :=
            integral_congr_ae (hF_ind.mono fun y hy ↦ congrArg norm hy)
        _ = ∫ y : ℝ in Set.Ioo t 1, (Set.Ioo t z).indicator
              (fun w : ℝ ↦ (w - t) ^ (-(1 / 2 : ℝ)) * (z - w) ^ (-(1 / 2 : ℝ))) y := by
            refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
            rw [Set.indicator_apply]
            split_ifs with hy_mem
            · have hnn : 0 ≤ (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) :=
                mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy_mem.1.le) _)
                  (Real.rpow_nonneg (sub_nonneg.mpr hy_mem.2.le) _)
              exact Real.norm_of_nonneg hnn
            · exact norm_zero
        _ = ∫ y : ℝ in Set.Ioo t z,
              (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) := by
            rw [setIntegral_indicator measurableSet_Ioo,
              Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hz.2.le)]
        _ = ∫ y : ℝ in t..z, (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) := by
            rw [intervalIntegral.integral_of_le hz.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact ⟨hInt_F, hnorm_eq.trans (integral_sub_inv_sqrt_mul_sub_inv_sqrt hz.1)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (hrow z hz).1
  · have hpi_int : IntegrableOn (fun _ : ℝ ↦ Real.pi) (Set.Ioo t 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact hpi_int.congr_fun (fun z hz ↦ (hrow z hz).2.symm) measurableSet_Ioo

end Helpers

section EvenDimension

private noncomputable def Fm (m : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) z

private lemma aestronglyMeasurable_askeyEvenDensity_Ioo {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 ≤ t) :
    AEStronglyMeasurable (askeyEvenDensity m) (volume.restrict (Set.Ioo t 1)) :=
  ((continuousOn_askeyEvenDensity hm).mono
    (Set.Ioo_subset_Ioo_left ht)).aestronglyMeasurable measurableSet_Ioo

private lemma askeyEvenDensity_le_on_Ioo {m : ℕ} {t C : ℝ} (ht : 0 < t)
    (hC0 : 0 ≤ C) (hC : ∀ s ∈ Set.Ioo (0 : ℝ) 1, askeyEvenDensity m s ≤ C * s ^ (-(m : ℝ)))
    {s : ℝ} (hs : s ∈ Set.Ioo t 1) :
    askeyEvenDensity m s ≤ C * t ^ (-(m : ℝ)) :=
  (hC s ⟨lt_trans ht hs.1, hs.2⟩).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht hs.1.le (neg_nonpos.mpr (Nat.cast_nonneg m))) hC0)

private lemma abel_inversion_Fm {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z : ℝ in t..1, Fm m z =
      2 * askeyEvenGamma m * ∫ s : ℝ in t..1, (s - t) ^ (1 / 2 : ℝ) * askeyEvenDensity m s := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo t 1)
  obtain ⟨BF, _, hBF⟩ := exists_bound_signedIteratedDeriv_askeyEvenResidual hm ht
  let K₁ : ℝ → ℝ → ℝ := fun z y ↦
    (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) * Fm m z
  -- Step 1: Fubini swap for `K₁` on the triangle `t < y ≤ z < 1`.
  have hK₁_int : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K₁ p.1 p.2 else 0)
      (μ.prod μ) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K₁ p.1 p.2 else 0) (μ.prod μ) := by
      have hFm_oo : AEStronglyMeasurable (Fm m) μ :=
        ((continuousOn_signedIteratedDeriv_askeyEvenResidual hm).mono
          (Set.Ioo_subset_Ioo_left ht.1.le)).aestronglyMeasurable measurableSet_Ioo
      have hpow_m : Measurable (fun p : ℝ × ℝ ↦
          (p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ))) :=
        ((continuous_snd.sub continuous_const).measurable.pow_const _).mul
          ((continuous_fst.sub continuous_snd).measurable.pow_const _)
      exact ((hpow_m.aestronglyMeasurable.mul hFm_oo.comp_fst).indicator
        (isClosed_le continuous_snd continuous_fst).measurableSet).congr
          (Eventually.of_forall fun p ↦ by simp [K₁, Set.indicator_apply])
    refine ((integrable_triangle_beta_half t).const_mul BF).mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Set.Ioo t 1 ×ˢ Set.Ioo t 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae] with p hp
    by_cases hle : p.2 ≤ p.1
    · simp only [hle, ↓reduceIte, K₁, Real.norm_eq_abs]
      have hFm_bd : |Fm m p.1| ≤ BF := hBF p.1 hp.1
      have hnn : 0 ≤ (p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.2.1.le) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hle) _)
      rw [abs_mul, abs_of_nonneg hnn]
      calc (p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * |Fm m p.1|
          ≤ (p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * BF :=
            mul_le_mul_of_nonneg_left hFm_bd hnn
        _ = BF * ((p.2 - t) ^ (-(1 / 2 : ℝ)) * (p.1 - p.2) ^ (-(1 / 2 : ℝ))) := by ring
    · simp [hle]
  have hswap1 := intervalIntegral_triangle_swap ht.2.le hK₁_int
  have hway1 : (∫ z : ℝ in t..1, ∫ y : ℝ in t..z, K₁ z y) = Real.pi * ∫ z : ℝ in t..1, Fm m z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ z : ℝ ∂volume, z ≠ t ∧ z ≠ 1 :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hae] with z ⟨hzt, _⟩ hz
    rw [Set.uIoc_of_le ht.2.le] at hz
    have htz : t < z := lt_of_le_of_ne hz.1.le (Ne.symm hzt)
    change (∫ y : ℝ in t..z, (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) * Fm m z) =
      Real.pi * Fm m z
    rw [intervalIntegral.integral_mul_const, integral_sub_inv_sqrt_mul_sub_inv_sqrt htz]
  -- Step 2: Substitute the Abel transform identity `J_m(y) = π γ_m ∫_y^1 g_{2m}(s) ds`.
  have hway2_mid : (∫ y : ℝ in t..1, ∫ z : ℝ in y..1, K₁ z y) =
      (Real.pi * askeyEvenGamma m) * ∫ y : ℝ in t..1, ∫ s : ℝ in y..1,
        (y - t) ^ (-(1 / 2 : ℝ)) * askeyEvenDensity m s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hae] with y hy1 hy
    rw [Set.uIoc_of_le ht.2.le] at hy
    have hy_oo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 hy.1, lt_of_le_of_ne hy.2 hy1⟩
    change (∫ z : ℝ in y..1, (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) * Fm m z) = _
    have hpull1 : (∫ z : ℝ in y..1,
        (y - t) ^ (-(1 / 2 : ℝ)) * (z - y) ^ (-(1 / 2 : ℝ)) * Fm m z) =
        (y - t) ^ (-(1 / 2 : ℝ)) * askeyEvenAbelTransform m y := by
      rw [askeyEvenAbelTransform_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ by dsimp [Fm]; ring
    have hpull2 : (∫ s : ℝ in y..1, (y - t) ^ (-(1 / 2 : ℝ)) * askeyEvenDensity m s) =
        (y - t) ^ (-(1 / 2 : ℝ)) * ∫ s : ℝ in y..1, askeyEvenDensity m s :=
      intervalIntegral.integral_const_mul _ _
    rw [hpull1, hpull2, (askeyEvenAbelTransform_eq_integral_density hm hy_oo).2]
    ring
  -- Step 3: Fubini swap for `K₂(s, y) = (y - t)^(-1/2) g_{2m}(s)` and cancel `π`.
  obtain ⟨C, hC0, hC⟩ := askeyEvenDensity_le hm
  let Bg : ℝ := C * t ^ (-(m : ℝ))
  let K₂ : ℝ → ℝ → ℝ := fun s y ↦ (y - t) ^ (-(1 / 2 : ℝ)) * askeyEvenDensity m s
  have hK₂_int : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K₂ p.1 p.2 else 0)
      (μ.prod μ) := by
    have hg_meas : AEStronglyMeasurable (askeyEvenDensity m) μ :=
      aestronglyMeasurable_askeyEvenDensity_Ioo hm ht.1.le
    have hmeas : AEStronglyMeasurable (Function.uncurry K₂) (μ.prod μ) :=
      ((continuous_snd.sub continuous_const).measurable.pow_const _).aestronglyMeasurable.mul
        hg_meas.comp_fst
    have hB_int :
        IntegrableOn (fun y : ℝ ↦ Bg * (y - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo t 1) volume := by
      have hshift := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - t)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right t
      rw [zero_add, sub_add_cancel] at hshift
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).mp (hshift.const_mul Bg)
    refine integrable_triangle_of_bound_right hmeas hB_int fun s hs y hy _ ↦ ?_
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 hs.1, hs.2⟩
    have hg_nn : 0 ≤ askeyEvenDensity m s := askeyEvenDensity_nonneg hm hs_oo
    have hg_le : askeyEvenDensity m s ≤ Bg :=
      askeyEvenDensity_le_on_Ioo ht.1 hC0 hC hs
    have hrpow_nn : 0 ≤ (y - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hy.1.le) _
    have hK2_nn : 0 ≤ K₂ s y := mul_nonneg hrpow_nn hg_nn
    dsimp only [K₂] at hK2_nn ⊢
    rw [Real.norm_of_nonneg hK2_nn, mul_comm Bg]
    exact mul_le_mul_of_nonneg_left hg_le hrpow_nn
  have hswap2 := (intervalIntegral_triangle_swap ht.2.le hK₂_int).symm
  have hway2_fin : (∫ s : ℝ in t..1, ∫ y : ℝ in t..s, K₂ s y) =
      2 * ∫ s : ℝ in t..1, (s - t) ^ (1 / 2 : ℝ) * askeyEvenDensity m s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le ht.2.le] at hs
    dsimp only [K₂]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self,
      integral_rpow (by norm_num), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      Real.zero_rpow (by norm_num), sub_zero]
    ring
  have hpi_eq : Real.pi * ∫ z : ℝ in t..1, Fm m z =
      Real.pi * (2 * askeyEvenGamma m *
        ∫ s : ℝ in t..1, (s - t) ^ (1 / 2 : ℝ) * askeyEvenDensity m s) := by
    calc Real.pi * ∫ z : ℝ in t..1, Fm m z
        = ∫ z : ℝ in t..1, ∫ y : ℝ in t..z, K₁ z y := hway1.symm
      _ = ∫ y : ℝ in t..1, ∫ z : ℝ in y..1, K₁ z y := hswap1
      _ = (Real.pi * askeyEvenGamma m) * ∫ y : ℝ in t..1, ∫ s : ℝ in y..1, K₂ s y := hway2_mid
      _ = (Real.pi * askeyEvenGamma m) * ∫ s : ℝ in t..1, ∫ y : ℝ in t..s, K₂ s y := by rw [hswap2]
      _ = Real.pi * (2 * askeyEvenGamma m *
            ∫ s : ℝ in t..1, (s - t) ^ (1 / 2 : ℝ) * askeyEvenDensity m s) := by
          rw [hway2_fin]; ring
  exact mul_left_cancel₀ Real.pi_pos.ne' hpi_eq

private lemma integral_iteratedDeriv_Rm_eq {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j < m)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ z : ℝ in t..1,
        (-1 : ℝ) ^ (j + 1) * iteratedDeriv (j + 1) (askeyEvenResidual m) z) =
      (-1 : ℝ) ^ j * iteratedDeriv j (askeyEvenResidual m) t := by
  have ht1 : t < 1 := ht.2
  let f : ℝ → ℝ := fun z ↦ (-1 : ℝ) ^ j * iteratedDeriv j (askeyEvenResidual m) z
  let f' : ℝ → ℝ :=
    fun z ↦ -((-1 : ℝ) ^ (j + 1) * iteratedDeriv (j + 1) (askeyEvenResidual m) z)
  have hderiv : ∀ z ∈ Set.Ioo t 1, HasDerivAt f (f' z) z := by
    intro z hz
    have hz_oo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 hz.1, hz.2⟩
    refine ((hasDerivAt_iteratedDeriv_of_contDiffAt
      (contDiffAt_askeyEvenResidual hm hz_oo (j + 1))).const_mul ((-1 : ℝ) ^ j)).congr_deriv ?_
    dsimp [f']; rw [pow_succ]; ring
  have hcont_it : ContinuousOn (iteratedDeriv (j + 1) (askeyEvenResidual m)) (Set.Ioo 0 1) := by
    have hcd : ContDiffOn ℝ (j + 2 : ℕ) (askeyEvenResidual m) (Set.Ioo 0 1) := fun z hz ↦
      (contDiffAt_askeyEvenResidual hm hz (j + 2)).contDiffWithinAt
    exact continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioo (by omega) hcd
  have hint_f' : IntervalIntegrable f' volume t 1 := by
    have htend0 : Tendsto f' (𝓝[<] 1) (𝓝 0) := by
      have ht_j := tendsto_iteratedDeriv_askeyEvenResidual_zero hm (Nat.succ_le_of_lt hj)
      simpa [f'] using (ht_j.const_mul ((-1 : ℝ) ^ (j + 1))).neg
    have hlt1 : ∀ᶠ z in 𝓝[<] 1, f' z ∈ Metric.ball (0 : ℝ) 1 :=
      htend0 (Metric.ball_mem_nhds 0 one_pos)
    rw [Filter.eventually_iff, mem_nhdsWithin] at hlt1
    obtain ⟨u, hu_open, hu_mem, hu_sub⟩ := hlt1
    obtain ⟨l, r, h1, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu_open.mem_nhds hu_mem)
    let c : ℝ := max t l
    have hlc : l ≤ c := le_max_right _ _
    have hc1 : c < 1 := max_lt ht1 h1.1
    have hf'_cont : ContinuousOn f' (Set.Icc t c) :=
      (continuousOn_const.mul (hcont_it.mono fun z (hz : z ∈ Set.Icc t c) ↦
        ⟨lt_of_lt_of_le ht.1 hz.1, lt_of_le_of_lt hz.2 hc1⟩)).neg
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
    have hB' : ∀ z ∈ Set.Ioo t 1, ‖f' z‖ ≤ max B 1 := by
      intro z hz
      by_cases hzc : z ≤ c
      · exact (hB z ⟨hz.1.le, hzc⟩).trans (le_max_left _ _)
      · push Not at hzc
        have hzu : z ∈ u := hlr ⟨lt_of_le_of_lt hlc hzc, lt_trans hz.2 h1.2⟩
        exact ((mem_ball_zero_iff.mp (hu_sub ⟨hzu, hz.2⟩)).le).trans (le_max_right _ _)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht1.le]
    have hmeas : AEStronglyMeasurable f' (volume.restrict (Set.Ioo t 1)) :=
      ((continuousOn_const.mul
        (hcont_it.mono (Set.Ioo_subset_Ioo_left ht.1.le))).neg).aestronglyMeasurable
          measurableSet_Ioo
    refine (integrableOn_const (C := max B 1) (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hB' z hz
  have ha : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
    ((hasDerivAt_iteratedDeriv_of_contDiffAt
      (contDiffAt_askeyEvenResidual hm ht (j + 1))).continuousAt.const_mul
        ((-1 : ℝ) ^ j)).tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    simpa [f] using (tendsto_iteratedDeriv_askeyEvenResidual_zero hm hj.le).const_mul
      ((-1 : ℝ) ^ j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht1 hderiv hint_f' ha hb
  have heq : (∫ z : ℝ in t..1, f' z) =
      -(∫ z : ℝ in t..1, (-1 : ℝ) ^ (j + 1) * iteratedDeriv (j + 1) (askeyEvenResidual m) z) := by
    simp [f']
  linarith [hftc, heq]

private noncomputable def cEven (m r : ℕ) : ℝ :=
  (2 * askeyEvenGamma m) / ∏ i ∈ Finset.Ico 1 (r + 1), ((i : ℝ) + 1 / 2)

private lemma cEven_zero (m : ℕ) : cEven m 0 = 2 * askeyEvenGamma m := by
  simp [cEven]

private lemma cEven_succ (m r : ℕ) :
    cEven m (r + 1) = cEven m r / ((r : ℝ) + 3 / 2) := by
  rw [cEven, cEven, Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1),
    show ((r + 1 : ℕ) : ℝ) + 1 / 2 = (r : ℝ) + 3 / 2 by push_cast; ring, div_div]

private lemma cEven_sub_one {m : ℕ} (hm : 1 ≤ m) : cEven m (m - 1) = 1 := by
  rw [cEven, Nat.sub_add_cancel hm, askeyEvenGamma_eq_half_mul_Ico hm]
  have hprod_ne : (∏ i ∈ Finset.Ico 1 m, ((i : ℝ) + 1 / 2)) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ by positivity).ne'
  field_simp [hprod_ne]

private lemma even_kernel_rep_aux {m : ℕ} (hm : 1 ≤ m) :
    ∀ r : ℕ, r ≤ m - 1 → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (-1 : ℝ) ^ (m - 1 - r) * iteratedDeriv (m - 1 - r) (askeyEvenResidual m) t =
        cEven m r * ∫ s : ℝ in t..1, (s - t) ^ ((r : ℝ) + 1 / 2) * askeyEvenDensity m s := by
  intro r
  induction r with
  | zero =>
    intro _ t ht
    rw [Nat.sub_zero, cEven_zero]
    have hint_base := integral_iteratedDeriv_Rm_eq hm (by omega : m - 1 < m) ht
    rw [Nat.sub_add_cancel hm] at hint_base
    have habel := abel_inversion_Fm hm ht
    simpa [Fm, Nat.cast_zero, zero_add] using hint_base.symm.trans habel
  | succ r ih =>
    intro hr t ht
    have hrm : r ≤ m - 1 := by omega
    have hk_lt : m - 1 - (r + 1) < m := by omega
    have hint_step := integral_iteratedDeriv_Rm_eq hm hk_lt ht
    have hk_succ : m - 1 - (r + 1) + 1 = m - 1 - r := by omega
    rw [hk_succ] at hint_step
    -- Step 1: Integrate the induction hypothesis from `t` to `1`.
    have heq_ih :
        (∫ u : ℝ in t..1,
          (-1 : ℝ) ^ (m - 1 - r) * iteratedDeriv (m - 1 - r) (askeyEvenResidual m) u) =
        cEven m r * ∫ u : ℝ in t..1, ∫ s : ℝ in u..1,
          (s - u) ^ ((r : ℝ) + 1 / 2) * askeyEvenDensity m s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
      filter_upwards [hae] with u hu1 hu
      rw [Set.uIoc_of_le ht.2.le] at hu
      exact ih hrm u ⟨lt_trans ht.1 hu.1, lt_of_le_of_ne hu.2 hu1⟩
    -- Step 2: Apply Fubini on the triangle `t < u ≤ s < 1` and evaluate the inner power integral.
    obtain ⟨C, hC0, hC⟩ := askeyEvenDensity_le hm
    let μ : Measure ℝ := volume.restrict (Set.Ioo t 1)
    let Bg : ℝ := C * t ^ (-(m : ℝ))
    let K : ℝ → ℝ → ℝ := fun s u ↦ (s - u) ^ ((r : ℝ) + 1 / 2) * askeyEvenDensity m s
    have hK_int : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0)
        (μ.prod μ) := by
      have hg_meas : AEStronglyMeasurable (askeyEvenDensity m) μ :=
        aestronglyMeasurable_askeyEvenDensity_Ioo hm ht.1.le
      have hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
        ((continuous_fst.sub continuous_snd).measurable.pow_const _).aestronglyMeasurable.mul
          hg_meas.comp_fst
      have hB_int : IntegrableOn (fun _ : ℝ ↦ Bg) (Set.Ioo t 1) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine integrable_triangle_of_bound_right hmeas hB_int fun s hs u hu hus ↦ ?_
      have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 hs.1, hs.2⟩
      have hg_nn : 0 ≤ askeyEvenDensity m s := askeyEvenDensity_nonneg hm hs_oo
      have hsu_nn : 0 ≤ s - u := sub_nonneg.mpr hus
      have hsu_le1 : s - u ≤ 1 := by linarith [hs.2, hu.1, ht.1]
      have hrpow_le1 : (s - u) ^ ((r : ℝ) + 1 / 2) ≤ 1 :=
        Real.rpow_le_one hsu_nn hsu_le1 (by positivity)
      have hg_le : askeyEvenDensity m s ≤ Bg :=
        askeyEvenDensity_le_on_Ioo ht.1 hC0 hC hs
      have hK_nn : 0 ≤ K s u := mul_nonneg (Real.rpow_nonneg hsu_nn _) hg_nn
      dsimp only [K] at hK_nn ⊢
      rw [Real.norm_of_nonneg hK_nn]
      calc (s - u) ^ ((r : ℝ) + 1 / 2) * askeyEvenDensity m s
          ≤ 1 * Bg := mul_le_mul hrpow_le1 hg_le hg_nn zero_le_one
        _ = Bg := one_mul _
    have hswap := (intervalIntegral_triangle_swap ht.2.le hK_int).symm
    have hinner : (∫ s : ℝ in t..1, ∫ u : ℝ in t..s, K s u) =
        (1 / ((r : ℝ) + 3 / 2)) * ∫ s : ℝ in t..1,
          (s - t) ^ (((r + 1 : ℕ) : ℝ) + 1 / 2) * askeyEvenDensity m s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [K]
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ ((r : ℝ) + 1 / 2)) s,
        sub_self, integral_rpow (Or.inl (by linarith [show (0 : ℝ) ≤ r by positivity]))]
      have hexp_pos : (0 : ℝ) < (r : ℝ) + 3 / 2 := by positivity
      rw [show (r : ℝ) + 1 / 2 + 1 = (r : ℝ) + 3 / 2 by ring,
        Real.zero_rpow hexp_pos.ne', sub_zero,
        show (r : ℝ) + 3 / 2 = ((r + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
      ring
    calc (-1 : ℝ) ^ (m - 1 - (r + 1)) * iteratedDeriv (m - 1 - (r + 1)) (askeyEvenResidual m) t
        = ∫ u : ℝ in t..1,
            (-1 : ℝ) ^ (m - 1 - r) * iteratedDeriv (m - 1 - r) (askeyEvenResidual m) u :=
          hint_step.symm
      _ = cEven m r * ∫ u : ℝ in t..1, ∫ s : ℝ in u..1, K s u := heq_ih
      _ = cEven m r * ∫ s : ℝ in t..1, ∫ u : ℝ in t..s, K s u := by rw [hswap]
      _ = cEven m (r + 1) * ∫ s : ℝ in t..1,
            (s - t) ^ (((r + 1 : ℕ) : ℝ) + 1 / 2) * askeyEvenDensity m s := by
          rw [hinner, cEven_succ]; ring

private lemma even_kernel_rep {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - Real.sqrt z) ^ ((((2 * m : ℕ) : ℝ) - 1) / 2) =
      (2 : ℝ) ^ (-((m : ℝ) - 1 / 2)) * (1 - z) ^ ((((2 * m : ℕ) : ℝ) - 1) / 2) +
        ∫ y : ℝ in z..1, (y - z) ^ ((((2 * m : ℕ) : ℝ) - 1) / 2) * askeyEvenDensity m y := by
  have hmain := even_kernel_rep_aux hm (m - 1) le_rfl z hz
  rw [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero, cEven_sub_one hm, one_mul,
    Nat.cast_sub hm, Nat.cast_one, show (m : ℝ) - 1 + 1 / 2 = (m : ℝ) - 1 / 2 by ring,
    askeyEvenResidual_eq_sub hz] at hmain
  have hexp : (((2 * m : ℕ) : ℝ) - 1) / 2 = (m : ℝ) - 1 / 2 := by push_cast; ring
  rw [hexp]
  linarith

private lemma isIsotropicCorrelation_askeyCorrelation_even (m : ℕ) (hm : 1 ≤ m) {a : ℝ}
    (ha : 0 < a) :
    IsIsotropicCorrelation (2 * m) (askeyCorrelation a ((m : ℝ) + 1 / 2)) := by
  have hunit : IsIsotropicCorrelation (2 * m) (askeyCorrelation 1 ((m : ℝ) + 1 / 2)) := by
    have hd : 2 ≤ 2 * m := by omega
    have htau : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    rw [← htau]
    refine isIsotropicCorrelation_askeyCorrelation_of_kernel_rep hd
      ((2 : ℝ) ^ (-((m : ℝ) - 1 / 2))) (by positivity) (askeyEvenDensity m)
      (fun y hy ↦ askeyEvenDensity_nonneg hm hy) (continuousOn_askeyEvenDensity hm)
      (integrableOn_askeyEvenDensity hm) fun z hz ↦ even_kernel_rep hm hz
  have heq : askeyCorrelation a ((m : ℝ) + 1 / 2) =
      fun r ↦ askeyCorrelation 1 ((m : ℝ) + 1 / 2) (r / a) := by
    ext r
    simp only [askeyCorrelation_def, div_one]
    congr 3
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_right (div_nonpos_of_nonpos_of_nonneg hr ha.le), zero_div]
    · rw [max_eq_left hr, max_eq_left (div_nonneg hr ha.le)]
  rw [heq]
  exact hunit.comp_div_const ha

end EvenDimension

/-- **General-dimension critical Askey correlation membership**: for every $d \in \mathbb{N}$ and
$a > 0$, `askeyCorrelation a (((d : ℝ) + 1) / 2)` belongs to $\Phi_d$. -/
theorem isIsotropicCorrelation_askeyCorrelation_of_dim_add_one_div_two
    (d : ℕ) {a : ℝ} (ha : 0 < a) :
    IsIsotropicCorrelation d (askeyCorrelation a (((d : ℝ) + 1) / 2)) := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [add_zero, Nat.cast_zero, zero_add]
      refine ⟨continuousOn_askeyCorrelation a (by norm_num), askeyCorrelation_zero a _, ?_⟩
      refine ⟨by
        ext x y
        change star (askeyCorrelation a (1 / 2) ‖y - x‖) = askeyCorrelation a (1 / 2) ‖x - y‖
        rw [star_trivial, norm_sub_rev], fun v ↦ ?_⟩
      have hconst : ∀ x y : EuclideanSpace ℝ (Fin 0),
          askeyCorrelation a (1 / 2) ‖x - y‖ = 1 := by
        intro x y
        rw [Subsingleton.elim x y, sub_self, norm_zero, askeyCorrelation_zero]
      have hsq : (v.sum fun i vi ↦ v.sum fun j vj ↦
          star vi * askeyCorrelation a (1 / 2) ‖i - j‖ * vj) =
          (v.sum fun _ vi ↦ vi) ^ 2 := by
        simp only [hconst, mul_one, star_trivial, Finsupp.sum, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq]
      exact sq_nonneg _
    · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [show m + m = 2 * m by ring,
        show (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring]
      exact isIsotropicCorrelation_askeyCorrelation_even m hm ha
  · rw [show (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 by push_cast; ring]
    exact isIsotropicCorrelation_askeyCorrelation_odd m ha

/-- **General-dimension Askey correlation membership**: for every $d \in \mathbb{N}$, $a > 0$, and
$\tau \ge (d + 1) / 2$, `askeyCorrelation a τ` belongs to $\Phi_d$. -/
theorem isIsotropicCorrelation_askeyCorrelation_general
    (d : ℕ) {a τ : ℝ} (ha : 0 < a) (hτ : ((d : ℝ) + 1) / 2 ≤ τ) :
    IsIsotropicCorrelation d (askeyCorrelation a τ) :=
  isIsotropicCorrelation_askeyCorrelation_of_le ha (by positivity) hτ
    (isIsotropicCorrelation_askeyCorrelation_of_dim_add_one_div_two d ha)

end ProbabilityTheory

end
