/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BeckerUnivalence
public import PaperLib.Analysis.Complex.GraphDomainBMO
public import PaperLib.Analysis.Complex.LacunaryBloch

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Simply Connected Non-$\mathrm{BMO}$ Domain Witness

This module specializes `PaperLib.Complex.lacunaryBlochSeries` from
`PaperLib.Analysis.Complex.LacunaryBloch` at scale $\varepsilon = 1/10$ to define
`Complex.nonBMOLogDeriv` and integrates $\exp \circ \mathrm{nonBMOLogDeriv}$ via
`PaperLib.Complex.becker_univalent_closedUHP` to obtain a conformal bijection
`Complex.nonBMOConformalMap` from $\mathbb{H}$ onto `Complex.nonBMODomain` sending
$\infty \to \infty$, proving `¬ Complex.IsBMODomainUHP Complex.nonBMODomain`
(`Complex.exists_not_isBMODomainUHP`).

## Main declarations

* `Complex.nonBMOLogDeriv`: scale-`1 / 10` localized lacunary Bloch function $\Phi_{1/10}$.
* `Complex.nonBMOConformalMap`, `Complex.nonBMODomain`: Becker conformal map associated with
  `Complex.nonBMOLogDeriv` and its image domain, with `_def` lemmas.
* `Complex.isBlochUHP_nonBMOLogDeriv`, `Complex.not_isBMOAUHP_nonBMOLogDeriv`:
  `nonBMOLogDeriv ∈ B(ℍ) \ BMOA(ℍ)`.
* `Complex.differentiableOn_nonBMOConformalMap`, `Complex.bijOn_nonBMOConformalMap`,
  `Complex.tendsto_nonBMOConformalMap_cobounded`, `Complex.exp_nonBMOLogDeriv_eq_deriv`:
  conformal-map properties of `nonBMOConformalMap : ℍ → nonBMODomain`.
* `Complex.not_isBMODomainUHP_nonBMODomain`, `Complex.exists_not_isBMODomainUHP`:
  `nonBMODomain` is not a $\mathrm{BMO}$ domain.
-/

@[expose] public section
noncomputable section

open Bornology Filter Finset Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Interval NNReal Real

namespace Complex
open PaperLib.Complex

/-! ### 1. Conformal Map Definition and Bloch Membership -/

/-- Localized base-4 lacunary Bloch function $\Phi_{1/10} \in \mathcal{B}(\mathbb{H}) \setminus
\mathrm{BMOA}(\mathbb{H})$ used in Becker's conformal domain witness. -/
def nonBMOLogDeriv : ℂ → ℂ := lacunaryBlochSeries (1 / 10)

/-- Conformal map $F(z) = \int_i^z \exp(\Phi(w))\,dw$ associated with `nonBMOLogDeriv`. -/
def nonBMOConformalMap (z : ℂ) : ℂ :=
  wedgeIntegral I z (fun w ↦ exp (nonBMOLogDeriv w))

/-- Planar domain $\Omega = F(\mathbb{H})$ that is not a $\mathrm{BMO}$ domain. -/
def nonBMODomain : Set ℂ := nonBMOConformalMap '' {z : ℂ | 0 < z.im}

lemma nonBMOConformalMap_def (z : ℂ) :
    nonBMOConformalMap z = wedgeIntegral I z (fun w ↦ exp (nonBMOLogDeriv w)) := rfl

lemma nonBMODomain_def : nonBMODomain = nonBMOConformalMap '' {z : ℂ | 0 < z.im} := rfl

@[simp] lemma nonBMOConformalMap_I : nonBMOConformalMap I = 0 := by
  simp [nonBMOConformalMap_def, wedgeIntegral]

private lemma norm_exp_nonBMOLogDeriv_le_rpow {x t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖exp (nonBMOLogDeriv ((x : ℂ) + (t : ℂ) * I))‖ ≤ 3 * t ^ (-(1 / 50 : ℝ)) := by
  have h := norm_exp_lacunaryBlochSeries_le_rpow (ε := 1 / 10) (by norm_num) (x := x) ht0 ht1
  rw [show (1 / 10 : ℝ) / 5 = 1 / 50 by norm_num] at h
  dsimp [nonBMOLogDeriv]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (by norm_num : (1 / 50 : ℝ) ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9]))
    (Real.rpow_nonneg ht0.le _))

/-- `nonBMOLogDeriv` belongs to the upper half-plane Bloch space $B(\mathbb{H})$. -/
theorem isBlochUHP_nonBMOLogDeriv : IsBlochUHP nonBMOLogDeriv :=
  isBlochUHP_lacunaryBlochSeries (by norm_num : (0 : ℝ) ≤ 1 / 10)

/-! ### 2. Uniform Coercivity and Conformal Univalence via Becker's Criterion -/

private lemma norm_exp_sub_one_le_three_mul {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖exp w - 1‖ ≤ 3 * ‖w‖ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) * w)) (w * exp ((t : ℂ) * w)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const w
      exact ((hasDerivAt_exp ((t : ℂ) * w)).comp t h1).congr_deriv (mul_comm _ _)
  have hint : IntervalIntegrable (fun s : ℝ ↦ w * exp ((s : ℂ) * w)) volume 0 1 :=
    (continuous_const.mul
      (continuous_exp.comp (continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖w * exp ((s : ℂ) * w)‖ ≤ 3 * ‖w‖ := fun s hs ↦ by
    have hs1 : |s| ≤ 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hre : (((s : ℂ) * w).re) ≤ 1 := by
      calc (((s : ℂ) * w).re) ≤ ‖(s : ℂ) * w‖ := le_trans (le_abs_self _) (abs_re_le_norm _)
        _ = |s| * ‖w‖ := by rw [norm_mul, norm_real, Real.norm_eq_abs]
        _ ≤ 1 * 1 := mul_le_mul hs1 hw (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hexp : ‖exp ((s : ℂ) * w)‖ ≤ 3 := by
      rw [norm_exp]
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact (Real.exp_le_exp.mpr hre).trans he1
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg w)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_nonBMOConformalMap_sub_le {z : ℂ} (hz : 0 ≤ z.im) :
    ‖nonBMOConformalMap z - (z - I)‖ ≤ (3 / 50 : ℝ) * ‖z‖ + 6 := by
  set f : ℂ → ℂ := fun w ↦ exp (nonBMOLogDeriv w)
  have hf_cont : ContinuousOn f {w : ℂ | 0 ≤ w.im} :=
    continuous_exp.comp_continuousOn (continuousOn_lacunaryBlochSeries (1 / 10))
  have hconst_id : z - I =
      (∫ _x : ℝ in (0 : ℝ)..z.re, (1 : ℂ)) + I * (∫ _y : ℝ in (1 : ℝ)..z.im, (1 : ℂ)) := by
    simp only [intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
    apply Complex.ext <;> simp
  have hint_h : IntervalIntegrable (fun x : ℝ ↦ f (x + I)) volume 0 z.re :=
    (hf_cont.comp (by fun_prop) (fun x _ ↦ by simp)).intervalIntegrable
  have hint_v : IntervalIntegrable (fun y : ℝ ↦ f (z.re + y * I)) volume 1 z.im :=
    (hf_cont.comp (by fun_prop) fun y hy ↦ by
      have hy0 : 0 ≤ y := by cases Set.mem_uIcc.mp hy <;> linarith
      simp [hy0]).intervalIntegrable
  have hsub_eq : nonBMOConformalMap z - (z - I) =
      (∫ x : ℝ in (0 : ℝ)..z.re, (f (x + I) - 1)) +
        I * (∫ y : ℝ in (1 : ℝ)..z.im, (f (z.re + y * I) - 1)) := by
    rw [nonBMOConformalMap_def]
    change wedgeIntegral I z f - (z - I) = _
    rw [wedgeIntegral]
    have h1 := intervalIntegral.integral_sub hint_h (intervalIntegrable_const (c := (1 : ℂ)))
    have h2 := intervalIntegral.integral_sub hint_v (intervalIntegrable_const (c := (1 : ℂ)))
    simp only [I_re, I_im, ofReal_one, one_mul, smul_eq_mul, hconst_id, h1, h2]
    ring
  have hf_sub_one : ∀ w : ℂ, 1 ≤ w.im → ‖f w - 1‖ ≤ 3 / 100 := fun w hw ↦ by
    have hΦ : ‖nonBMOLogDeriv w‖ ≤ 1 / 100 :=
      (norm_lacunaryBlochSeries_le_of_im_ge_one (ε := 1 / 10) (by norm_num) hw).trans_eq
        (by norm_num)
    calc ‖f w - 1‖ ≤ 3 * ‖nonBMOLogDeriv w‖ :=
          norm_exp_sub_one_le_three_mul (hΦ.trans (by norm_num))
      _ ≤ 3 * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hΦ (by norm_num)
      _ = 3 / 100 := by ring
  have hh_norm : ‖∫ x : ℝ in (0 : ℝ)..z.re, (f (x + I) - 1)‖ ≤ (3 / 100 : ℝ) * ‖z‖ := by
    have h1 : ‖∫ x : ℝ in (0 : ℝ)..z.re, (f (x + I) - 1)‖ ≤ (3 / 100 : ℝ) * |z.re - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
        hf_sub_one (x + I) (by simp)
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_re_le_norm z) (by norm_num))
  have hv_norm : ‖∫ y : ℝ in (1 : ℝ)..z.im, (f (z.re + y * I) - 1)‖ ≤
      (3 / 100 : ℝ) * ‖z‖ + 6 := by
    by_cases hzim1 : 1 ≤ z.im
    · have h1 : ‖∫ y : ℝ in (1 : ℝ)..z.im, (f (z.re + y * I) - 1)‖ ≤
          (3 / 100 : ℝ) * |z.im - 1| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
          rw [Set.uIoc_of_le hzim1] at hy
          exact hf_sub_one (z.re + y * I) (by simp [hy.1.le])
      rw [abs_of_nonneg (by linarith)] at h1
      have him_le : z.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm z)
      linarith
    · push Not at hzim1
      rw [intervalIntegral.integral_symm, norm_neg]
      have hg_int : IntervalIntegrable (fun y : ℝ ↦ (3 : ℝ) * y ^ (-(1 / 50 : ℝ)) + 1)
          volume z.im 1 :=
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 50))).const_mul
          3).add intervalIntegrable_const
      have hpw : ∀ y ∈ Set.Ioc z.im 1,
          ‖f (z.re + y * I) - 1‖ ≤ (3 : ℝ) * y ^ (-(1 / 50 : ℝ)) + 1 := fun y hy ↦ by
        have hy_pos : 0 < y := lt_of_le_of_lt hz hy.1
        calc ‖f (z.re + y * I) - 1‖ ≤ ‖f (z.re + y * I)‖ + 1 := by
              simpa using norm_sub_le (f (z.re + y * I)) 1
          _ ≤ 3 * y ^ (-(1 / 50 : ℝ)) + 1 :=
              add_le_add (norm_exp_nonBMOLogDeriv_le_rpow hy_pos hy.2) le_rfl
      have h1 := intervalIntegral.norm_integral_le_of_norm_le hzim1.le
        (Filter.Eventually.of_forall hpw) hg_int
      have hval : ∫ y : ℝ in z.im..1, ((3 : ℝ) * y ^ (-(1 / 50 : ℝ)) + 1) ≤ 6 := by
        have hrpow_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(1 / 50 : ℝ))) volume z.im 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        rw [intervalIntegral.integral_add (hrpow_int.const_mul 3) intervalIntegrable_const,
          intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 50))),
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have hnn : 0 ≤ z.im ^ (-(1 / 50 : ℝ) + 1) := Real.rpow_nonneg hz _
        have h1_pow : (1 : ℝ) ^ (-(1 / 50 : ℝ) + 1) = 1 := Real.one_rpow _
        rw [h1_pow]
        have hexp_val : (-(1 / 50 : ℝ) + 1) = 49 / 50 := by norm_num
        rw [hexp_val] at hnn ⊢
        linarith [(by positivity : 0 ≤ (3 / 100 : ℝ) * ‖z‖)]
      have hnn_z : 0 ≤ (3 / 100 : ℝ) * ‖z‖ := by positivity
      linarith
  rw [hsub_eq]
  calc ‖(∫ x : ℝ in (0 : ℝ)..z.re, (f (x + I) - 1)) +
          I * (∫ y : ℝ in (1 : ℝ)..z.im, (f (z.re + y * I) - 1))‖
      ≤ ‖∫ x : ℝ in (0 : ℝ)..z.re, (f (x + I) - 1)‖ +
          ‖I * ∫ y : ℝ in (1 : ℝ)..z.im, (f (z.re + y * I) - 1)‖ := norm_add_le _ _
    _ = ‖∫ x : ℝ in (0 : ℝ)..z.re, (f (x + I) - 1)‖ +
          ‖∫ y : ℝ in (1 : ℝ)..z.im, (f (z.re + y * I) - 1)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ (3 / 100 : ℝ) * ‖z‖ + ((3 / 100 : ℝ) * ‖z‖ + 6) := add_le_add hh_norm hv_norm
    _ = (3 / 50 : ℝ) * ‖z‖ + 6 := by ring

private lemma tendsto_beckerReflection_nonBMO_cobounded :
    Tendsto (beckerReflection nonBMOConformalMap nonBMOLogDeriv) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.mpr fun B ↦ ?_
  set B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hBB₀ : B ≤ B₀ := le_max_left _ _
  have hlarge : ∀ᶠ z : ℂ in cobounded ℂ, 4 * B₀ + 40 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with z hz
  have _hznn : 0 ≤ ‖z‖ := norm_nonneg z
  by_cases hzim : 0 ≤ z.im
  · rw [beckerReflection_of_im_nonneg hzim]
    have hsub := norm_nonBMOConformalMap_sub_le hzim
    have htri : ‖z‖ - 1 - ‖nonBMOConformalMap z - (z - I)‖ ≤ ‖nonBMOConformalMap z‖ := by
      have h1 : ‖z - I‖ ≤ ‖nonBMOConformalMap z‖ + ‖nonBMOConformalMap z - (z - I)‖ := by
        have := norm_add_le (nonBMOConformalMap z) (z - I - nonBMOConformalMap z)
        rwa [add_sub_cancel, norm_sub_rev (z - I) (nonBMOConformalMap z)] at this
      have h2 : ‖z‖ - 1 ≤ ‖z - I‖ := by simpa [norm_I] using norm_sub_norm_le z I
      linarith
    linarith
  · have hzim_neg : z.im < 0 := not_le.mp hzim
    rw [beckerReflection_of_im_neg hzim_neg]
    have hcz_pos : 0 < (conj z).im := by simpa using neg_pos.mpr hzim_neg
    have hF_sub := norm_nonBMOConformalMap_sub_le hcz_pos.le
    rw [norm_conj] at hF_sub
    by_cases hcz1 : 1 ≤ (conj z).im
    · have hΦcz : ‖nonBMOLogDeriv (conj z)‖ ≤ 1 / 100 :=
        (norm_lacunaryBlochSeries_le_of_im_ge_one (ε := 1 / 10) (by norm_num) hcz1).trans_eq
          (by norm_num)
      have hexp_sub : ‖exp (nonBMOLogDeriv (conj z)) - 1‖ ≤ 3 / 100 :=
        (norm_exp_sub_one_le_three_mul (hΦcz.trans (by norm_num))).trans (by linarith)
      have hdecomp : nonBMOConformalMap (conj z) +
          (z - conj z) * exp (nonBMOLogDeriv (conj z)) =
          (z - I) + (nonBMOConformalMap (conj z) - (conj z - I)) +
            (z - conj z) * (exp (nonBMOLogDeriv (conj z)) - 1) := by ring
      rw [hdecomp]
      have hsub_z : ‖z - conj z‖ ≤ 2 * ‖z‖ := by
        calc ‖z - conj z‖ ≤ ‖z‖ + ‖conj z‖ := norm_sub_le _ _
          _ = 2 * ‖z‖ := by rw [norm_conj]; ring
      have hrem_norm : ‖(nonBMOConformalMap (conj z) - (conj z - I)) +
          (z - conj z) * (exp (nonBMOLogDeriv (conj z)) - 1)‖ ≤ (12 / 100 : ℝ) * ‖z‖ + 6 := by
        have htri := norm_add_le (nonBMOConformalMap (conj z) - (conj z - I))
          ((z - conj z) * (exp (nonBMOLogDeriv (conj z)) - 1))
        rw [norm_mul (z - conj z)] at htri
        calc ‖(nonBMOConformalMap (conj z) - (conj z - I)) +
                (z - conj z) * (exp (nonBMOLogDeriv (conj z)) - 1)‖
            ≤ ‖nonBMOConformalMap (conj z) - (conj z - I)‖ +
                ‖z - conj z‖ * ‖exp (nonBMOLogDeriv (conj z)) - 1‖ := htri
          _ ≤ ((3 / 50 : ℝ) * ‖z‖ + 6) + (2 * ‖z‖) * (3 / 100 : ℝ) :=
              add_le_add hF_sub (mul_le_mul hsub_z hexp_sub (norm_nonneg _) (by positivity))
          _ = (12 / 100 : ℝ) * ‖z‖ + 6 := by ring
      have hzI : ‖z‖ - 1 ≤ ‖z - I‖ := by simpa [norm_I] using norm_sub_norm_le z I
      have hrev := norm_sub_norm_le (z - I)
        (-((nonBMOConformalMap (conj z) - (conj z - I)) +
          (z - conj z) * (exp (nonBMOLogDeriv (conj z)) - 1)))
      simp only [sub_neg_eq_add, norm_neg] at hrev
      rw [add_assoc]
      linarith
    · push Not at hcz1
      have hexp_rpow : ‖(z - conj z) * exp (nonBMOLogDeriv (conj z))‖ ≤ 6 := by
        set y : ℝ := (conj z).im
        have hy0 : 0 < y := hcz_pos
        have hy1 : y ≤ 1 := hcz1.le
        have hcz_eq : conj z = (z.re : ℂ) + (y : ℂ) * I := by
          apply Complex.ext <;> simp [y]
        have hsub_norm : ‖z - conj z‖ = 2 * y := by
          have heq : z - conj z = ((-2 * y : ℝ) : ℂ) * I := by
            apply Complex.ext
            · simp
            · simp only [sub_im, conj_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; dsimp [y]
              ring
          rw [heq, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs,
            abs_of_neg (by linarith)]
          ring
        rw [norm_mul, hsub_norm, hcz_eq]
        have hrp := norm_exp_nonBMOLogDeriv_le_rpow (x := z.re) hy0 hy1
        have hy_rpow : y * y ^ (-(1 / 50 : ℝ)) ≤ 1 := by
          have heq_p : y * y ^ (-(1 / 50 : ℝ)) = y ^ (49 / 50 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one y]
            rw [← Real.rpow_add hy0]; norm_num
          rw [heq_p]
          exact Real.rpow_le_one hy0.le hy1 (by norm_num)
        calc 2 * y * ‖exp (nonBMOLogDeriv ((z.re : ℂ) + (y : ℂ) * I))‖
            ≤ 2 * y * (3 * y ^ (-(1 / 50 : ℝ))) :=
              mul_le_mul_of_nonneg_left hrp (by positivity)
          _ = 6 * (y * y ^ (-(1 / 50 : ℝ))) := by ring
          _ ≤ 6 * 1 := mul_le_mul_of_nonneg_left hy_rpow (by norm_num)
          _ = 6 := mul_one 6
      have hcz_norm : ‖conj z - I‖ ≥ ‖z‖ - 1 := by
        have := norm_sub_norm_le (conj z) I
        rwa [norm_conj, norm_I] at this
      have hF_low : ‖nonBMOConformalMap (conj z)‖ ≥ (47 / 50 : ℝ) * ‖z‖ - 7 := by
        have hrev := norm_sub_norm_le (conj z - I)
          (-(nonBMOConformalMap (conj z) - (conj z - I)))
        simp only [sub_neg_eq_add, norm_neg, add_sub_cancel] at hrev
        linarith
      have hrev2 := norm_sub_norm_le (nonBMOConformalMap (conj z))
        (-((z - conj z) * exp (nonBMOLogDeriv (conj z))))
      simp only [sub_neg_eq_add, norm_neg] at hrev2
      linarith

private lemma nonBMOConformalMap_properties :
    DifferentiableOn ℂ nonBMOConformalMap {z : ℂ | 0 < z.im} ∧
      InjOn nonBMOConformalMap {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → exp (nonBMOLogDeriv z) = deriv nonBMOConformalMap z) ∧
      Tendsto nonBMOConformalMap (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) := by
  have hb : (0 : ℝ) ≤ I.im := by simp
  have hΦ_cont : ContinuousOn nonBMOLogDeriv {z : ℂ | 0 ≤ z.im} :=
    continuousOn_lacunaryBlochSeries (1 / 10)
  have hΦ_diff : DifferentiableOn ℂ nonBMOLogDeriv {z : ℂ | 0 < z.im} :=
    fun z hz ↦ (hasDerivAt_lacunaryBlochSeries (1 / 10) hz).differentiableAt.differentiableWithinAt
  have hΦ_deriv :
      ∀ z : ℂ, 0 < z.im → HasDerivAt nonBMOLogDeriv (lacunaryBlochSeriesDeriv (1 / 10) z) z :=
    fun _ hz ↦ hasDerivAt_lacunaryBlochSeries (1 / 10) hz
  have hΦ'_cont :
      ContinuousOn (fun z : ℂ ↦ (z.im : ℂ) * lacunaryBlochSeriesDeriv (1 / 10) z)
        {z : ℂ | 0 ≤ z.im} :=
    (continuous_ofReal.comp continuous_im).continuousOn.mul
      (continuousOn_lacunaryBlochSeriesDeriv (1 / 10))
  have hbecker :
      ∀ z : ℂ, 0 < z.im → 2 * z.im * ‖lacunaryBlochSeriesDeriv (1 / 10) z‖ < 1 :=
    fun z hz ↦ by
      have h := im_mul_norm_lacunaryBlochSeriesDeriv_le (ε := 1 / 10) (by norm_num) hz.le
      linarith
  have h := becker_univalent_closedUHP hb hΦ_cont hΦ_diff hΦ_deriv hΦ'_cont hbecker
    tendsto_beckerReflection_nonBMO_cobounded
  simpa only [← nonBMOConformalMap_def] using h

/-- `nonBMOConformalMap` is holomorphic on $\mathbb{H}$. -/
theorem differentiableOn_nonBMOConformalMap :
    DifferentiableOn ℂ nonBMOConformalMap {z : ℂ | 0 < z.im} :=
  nonBMOConformalMap_properties.1

/-- `nonBMOConformalMap` maps $\mathbb{H}$ bijectively onto `nonBMODomain`. -/
theorem bijOn_nonBMOConformalMap :
    BijOn nonBMOConformalMap {z : ℂ | 0 < z.im} nonBMODomain :=
  nonBMOConformalMap_properties.2.1.bijOn_image

/-- `nonBMOConformalMap` sends $\infty$ in $\mathbb{H}$ to $\infty$. -/
theorem tendsto_nonBMOConformalMap_cobounded :
    Tendsto nonBMOConformalMap (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) :=
  nonBMOConformalMap_properties.2.2.2

/-- `nonBMOLogDeriv` is a holomorphic branch of $\log(\mathrm{deriv}\,\mathrm{nonBMOConformalMap})$
on $\mathbb{H}$. -/
theorem exp_nonBMOLogDeriv_eq_deriv {z : ℂ} (hz : 0 < z.im) :
    exp (nonBMOLogDeriv z) = deriv nonBMOConformalMap z :=
  nonBMOConformalMap_properties.2.2.1 z hz

/-! ### 3. Failure of $\mathrm{BMOA}(\mathbb{H})$ and Failure of $\mathrm{BMO}$ Domain Property -/

/-- `nonBMOLogDeriv` does **not** belong to $\mathrm{BMOA}(\mathbb{H})$. -/
theorem not_isBMOAUHP_nonBMOLogDeriv : ¬ IsBMOAUHP nonBMOLogDeriv :=
  not_isBMOAUHP_lacunaryBlochSeries (by norm_num : (0 : ℝ) < 1 / 10)

/-- `nonBMODomain` is **not** a $\mathrm{BMO}$ domain (`¬ IsBMODomainUHP nonBMODomain`). -/
theorem not_isBMODomainUHP_nonBMODomain : ¬ IsBMODomainUHP nonBMODomain := by
  intro hBMO
  exact not_isBMOAUHP_nonBMOLogDeriv
    (hBMO nonBMOConformalMap differentiableOn_nonBMOConformalMap bijOn_nonBMOConformalMap
      tendsto_nonBMOConformalMap_cobounded nonBMOLogDeriv isBlochUHP_nonBMOLogDeriv.1
      fun _ hz ↦ exp_nonBMOLogDeriv_eq_deriv hz)

/-- Unconditional (under standard Lean axioms) existence of a simply connected conformal image of
$\mathbb{H}$
that is **not** a $\mathrm{BMO}$ domain (non-tautology witness for `Complex.IsBMODomainUHP`). -/
theorem exists_not_isBMODomainUHP :
    ∃ Ω : Set ℂ,
      (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        BijOn F {z : ℂ | 0 < z.im} Ω ∧
        Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ)) ∧
      ¬ IsBMODomainUHP Ω :=
  ⟨nonBMODomain, ⟨nonBMOConformalMap, differentiableOn_nonBMOConformalMap,
    bijOn_nonBMOConformalMap, tendsto_nonBMOConformalMap_cobounded⟩,
    not_isBMODomainUHP_nonBMODomain⟩

end Complex
