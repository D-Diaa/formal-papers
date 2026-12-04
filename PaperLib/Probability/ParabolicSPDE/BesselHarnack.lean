/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ParabolicSPDE.BesselCalculus
public import PaperLib.Probability.ParabolicSPDE.BesselKernel

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Radial Monotonicity and Tail Harnack Shift Inequalities for Shifted Bessel Kernels

This module establishes (under standard Lean axioms) radial monotonicity away from the origin and
uniform tail Harnack shift inequalities for Euclidean shifted Bessel potential kernels
$G_s^{(\lambda)}$ (`shiftedBesselKernel lam s`), standard Bessel kernels $G_s$
(`besselKernel s`), and their radial gradient weights $H_s^{(\lambda)}$ (`besselRadGrad lam s`) on
any real inner product space `E`.

## Main results

* `PaperLib.ProbabilityTheory.shiftedBesselKernel_le_of_norm_le`: radial monotonicity of
  `shiftedBesselKernel lam s` for `0 < lam`, `0 < s`, `x ≠ 0`, and `‖x‖ ≤ ‖y‖`.
* `PaperLib.ProbabilityTheory.besselKernel_le_of_norm_le`: radial monotonicity of `besselKernel s`.
* `PaperLib.ProbabilityTheory.besselRadGrad_le_of_norm_le`: radial monotonicity of
  `besselRadGrad lam s`.
* `PaperLib.ProbabilityTheory.exists_shiftedBesselKernel_shift_le`: uniform tail Harnack shift bound
  `G_s^{(λ)}(z - h) ≤ C * G_s^{(λ)}(z)` for `‖h‖ ≤ R` and `r₀ ≤ ‖z‖` (`0 ≤ R < r₀`).
* `PaperLib.ProbabilityTheory.exists_besselKernel_shift_le`: uniform tail Harnack shift bound for
  `besselKernel s`.
* `PaperLib.ProbabilityTheory.exists_besselRadGrad_shift_le`: uniform tail Harnack shift bound for
  `besselRadGrad lam s`.
* `PaperLib.ProbabilityTheory.exists_rpow_mul_shiftedBesselKernel_shift_le_of_lt`,
  `PaperLib.ProbabilityTheory.exists_rpow_mul_besselRadGrad_shift_le_of_lt`,
  `PaperLib.ProbabilityTheory.exists_rpow_mul_besselRadGrad_shift_le_shiftedBesselKernel_of_lt`,
  `PaperLib.ProbabilityTheory.exists_rpow_mul_shiftedBesselKernel_shift_le_besselRadGrad_of_lt`:
  strict-decay cross-parameter shift inequalities `‖z - h‖ ^ β * K₂(z - h) ≤ C * K₁(z)` for
  `0 < lam₁ < lam₂`, `s₁, s₂ > 0`, `β : ℝ`, `‖h‖ ≤ R`, and `r₀ ≤ ‖z‖` (`0 ≤ R < r₀`).

## References

* N. V. Krylov, *An analytic approach to SPDEs*, in *Stochastic Partial Differential Equations:
  Six Perspectives*, Amer. Math. Soc., 1999 (DOI `10.1090/surv/064/05`).
* N. V. Krylov, *Some Properties of Traces for Stochastic and Deterministic Parabolic Weighted
  Sobolev Spaces*, J. Funct. Anal., 2001 (DOI `10.1006/jfan.2000.3728`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton Univ.
  Press, 1971 (DOI `10.1515/9781400883882`).
-/

public section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped Real

namespace PaperLib.ProbabilityTheory

section HarnackShifts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial monotonicity of `shiftedBesselKernel`: `‖x‖ ≤ ‖y‖` with `x ≠ 0` implies
`G_s^{(λ)}(y) ≤ G_s^{(λ)}(x)`. -/
theorem shiftedBesselKernel_le_of_norm_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    {x y : E} (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    shiftedBesselKernel lam s y ≤ shiftedBesselKernel lam s x := by
  have hy : y ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (le_antisymm (hxy.trans (by simp [h0]))
    (norm_nonneg x)))
  rw [shiftedBesselKernel_def, shiftedBesselKernel_def]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_rpow_exp_heatKernel_of_ne_zero (s / 2 - 1) hlam hy)
    (integrableOn_rpow_exp_heatKernel_of_ne_zero (s / 2 - 1) hlam hx)
    measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le)
  have hK : TauCeti.heatKernel t y ≤ TauCeti.heatKernel t x := by
    rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
    gcongr
  exact mul_le_mul_of_nonneg_left hK (by positivity)

/-- Radial monotonicity of `besselKernel`: `‖x‖ ≤ ‖y‖` with `x ≠ 0` implies
`G_s(y) ≤ G_s(x)`. -/
theorem besselKernel_le_of_norm_le {s : ℝ} (hs : 0 < s) {x y : E} (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    besselKernel s y ≤ besselKernel s x := by
  rw [← shiftedBesselKernel_one s y, ← shiftedBesselKernel_one s x]
  exact shiftedBesselKernel_le_of_norm_le zero_lt_one hs hx hxy

/-- Radial monotonicity of `besselRadGrad`: `‖x‖ ≤ ‖y‖` with `x ≠ 0` implies
`H_s^{(λ)}(y) ≤ H_s^{(λ)}(x)`. -/
theorem besselRadGrad_le_of_norm_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    {x y : E} (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    besselRadGrad lam s y ≤ besselRadGrad lam s x := by
  have hy : y ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (le_antisymm (hxy.trans (by simp [h0]))
    (norm_nonneg x)))
  rw [besselRadGrad_def, besselRadGrad_def]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_besselRadGradSubordinate hlam hy)
    (integrableOn_besselRadGradSubordinate hlam hx)
    measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le)
  have hK : TauCeti.heatKernel t y ≤ TauCeti.heatKernel t x := by
    rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
    gcongr
  gcongr

private noncomputable def besselSubordRad (d : ℕ) (lam α r : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(lam * t)) *
    ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)))

private lemma besselSubordRad_nonneg (d : ℕ) (lam α r : ℝ) :
    0 ≤ besselSubordRad d lam α r :=
  setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity

private lemma integrableOn_besselSubordRad (d : ℕ) (α : ℝ) {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * Real.exp (-(lam * t)) *
      ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)))) (Ioi 0) volume := by
  set c : ℝ := r ^ 2 / 4
  have hc : 0 < c := by positivity
  have hdom : IntegrableOn (fun t : ℝ ↦ (4 * π) ^ (-(d : ℝ) / 2) *
      (t ^ (α - (d : ℝ) / 2) * Real.exp (-(lam * t)) * Real.exp (-(c / t)))) (Ioi 0) volume :=
    (integrableOn_Ioi_rpow_mul_exp_neg_sub (α - (d : ℝ) / 2) hlam hc).const_mul
      ((4 * π) ^ (-(d : ℝ) / 2))
  refine hdom.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le]
  have hpow : t ^ α * t ^ (-(d : ℝ) / 2) = t ^ (α - (d : ℝ) / 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hexp : -r ^ 2 / (4 * t) = -(c / t) := by simp [c]; ring
  rw [hexp, ← hpow]
  ring

private lemma besselSubordRad_le_of_le (d : ℕ) (α : ℝ) {lam r₁ r₂ : ℝ}
    (hlam : 0 < lam) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    besselSubordRad d lam α r₂ ≤ besselSubordRad d lam α r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  refine setIntegral_mono_on (integrableOn_besselSubordRad d α hlam hr₂)
    (integrableOn_besselSubordRad d α hlam hr₁) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  gcongr

private lemma shiftedBesselKernel_eq_besselSubordRad (lam s : ℝ) (x : E) :
    shiftedBesselKernel lam s x =
      (Real.Gamma (s / 2))⁻¹ *
        besselSubordRad (Module.finrank ℝ E) lam (s / 2 - 1) ‖x‖ := by
  rw [shiftedBesselKernel_def, besselSubordRad]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [TauCeti.heatKernel_apply]

private lemma besselRadGrad_eq_besselSubordRad (lam s : ℝ) (x : E) :
    besselRadGrad lam s x =
      ((Real.Gamma (s / 2))⁻¹ * (2 : ℝ)⁻¹) *
        besselSubordRad (Module.finrank ℝ E) lam (s / 2 - 2) ‖x‖ := by
  rw [besselRadGrad_def, besselSubordRad, mul_assoc, ← integral_const_mul (2 : ℝ)⁻¹]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [TauCeti.heatKernel_apply]
  have hpow : t ^ (s / 2 - 2) = t ^ (s / 2 - 1) * t⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
  rw [hpow, mul_inv]
  ring

private lemma besselSubordRad_lower_bound (d : ℕ) (α : ℝ) {lam δ r₀ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, r₀ ≤ r →
      c * r ^ (α - (d : ℝ) / 2 + 1) *
          Real.exp (-((1 + δ / 2) * Real.sqrt lam * r)) ≤
        besselSubordRad d lam α r := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.2 hlam
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam.le
  set γ : ℝ := α - (d : ℝ) / 2
  set c₀ : ℝ := min ((2 * μ)⁻¹ ^ γ) (((1 + δ) / (2 * μ)) ^ γ)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  set c : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * c₀ * (δ / (2 * μ))
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀.trans_le hr
  set a : ℝ := r / (2 * μ)
  set b : ℝ := (1 + δ) * r / (2 * μ)
  have ha : 0 < a := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    have : r < (1 + δ) * r := by nlinarith
    exact div_lt_div_of_pos_right this (by positivity)
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ ha.trans ht.1
  have hInt := integrableOn_besselSubordRad d α hlam hr_pos
  have hmono : ∫ t in Ioc a b, t ^ α * Real.exp (-(lam * t)) *
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t))) ≤
      besselSubordRad d lam α r :=
    setIntegral_mono_set hInt
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)
      hsub.eventuallySubset
  have hpt : ∀ t ∈ Ioc a b,
      (4 * π) ^ (-(d : ℝ) / 2) * c₀ * r ^ γ *
          Real.exp (-((1 + δ / 2) * μ * r)) ≤
        t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t))) := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans ht.1
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le]
    have hpow : t ^ α * t ^ (-(d : ℝ) / 2) = t ^ γ := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hexp_bound : lam * t + r ^ 2 / (4 * t) ≤ (1 + δ / 2) * μ * r := by
      have h1 : lam * t ≤ lam * b := mul_le_mul_of_nonneg_left ht.2 hlam.le
      have h2 : r ^ 2 / (4 * t) ≤ r ^ 2 / (4 * a) :=
        div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith [ht.1])
      have h1' : lam * b = (1 + δ) / 2 * μ * r := by
        dsimp only [b]; rw [← hμ_sq]; field_simp
      have h2' : r ^ 2 / (4 * a) = 1 / 2 * μ * r := by
        dsimp only [a]; field_simp; ring
      linarith
    have hexp : Real.exp (-((1 + δ / 2) * μ * r)) ≤
        Real.exp (-(lam * t)) * Real.exp (-r ^ 2 / (4 * t)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : -(lam * t) + -r ^ 2 / (4 * t) = -(lam * t + r ^ 2 / (4 * t)) := by ring
      linarith
    have ht_pow : c₀ * r ^ γ ≤ t ^ γ := by
      rcases le_or_gt 0 γ with hγ | hγ
      · have h1 : a ^ γ ≤ t ^ γ := Real.rpow_le_rpow ha.le ht.1.le hγ
        have h2 : a ^ γ = (2 * μ)⁻¹ ^ γ * r ^ γ := by
          dsimp only [a]; rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hr_pos.le]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (h2.symm ▸ h1)
      · have h1 : b ^ γ ≤ t ^ γ := Real.rpow_le_rpow_of_nonpos ht0 ht.2 hγ.le
        have h2 : b ^ γ = ((1 + δ) / (2 * μ)) ^ γ * r ^ γ := by
          dsimp only [b]
          rw [show (1 + δ) * r / (2 * μ) = ((1 + δ) / (2 * μ)) * r by ring,
            Real.mul_rpow (by positivity) hr_pos.le]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          (h2.symm ▸ h1)
    calc (4 * π) ^ (-(d : ℝ) / 2) * c₀ * r ^ γ * Real.exp (-((1 + δ / 2) * μ * r))
        = (4 * π) ^ (-(d : ℝ) / 2) * (c₀ * r ^ γ) *
            Real.exp (-((1 + δ / 2) * μ * r)) := by ring
      _ ≤ (4 * π) ^ (-(d : ℝ) / 2) * t ^ γ *
            (Real.exp (-(lam * t)) * Real.exp (-r ^ 2 / (4 * t))) := by gcongr
      _ = t ^ α * Real.exp (-(lam * t)) *
            ((4 * π) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t))) := by
          rw [← hpow]; ring
  have hconst_le := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    (hInt.mono_set hsub) measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)] at hconst_le
  have hlen : b - a = δ / (2 * μ) * r := by dsimp only [a, b]; ring
  rw [hlen] at hconst_le
  refine le_trans ?_ (hconst_le.trans hmono)
  have hpow : r ^ (γ + 1) = r * r ^ γ := by
    rw [Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
  rw [show α - (d : ℝ) / 2 + 1 = γ + 1 from rfl, hpow]
  dsimp only [c]
  linarith [le_of_eq (show (4 * π) ^ (-(d : ℝ) / 2) * c₀ * (δ / (2 * μ)) * (r * r ^ γ) *
      Real.exp (-((1 + δ / 2) * μ * r)) =
      δ / (2 * μ) * r * ((4 * π) ^ (-(d : ℝ) / 2) * c₀ * r ^ γ *
      Real.exp (-((1 + δ / 2) * μ * r))) by ring)]

private lemma shiftMargin_pos {R r₀ : ℝ} (hR : 0 ≤ R) (hr₀ : R < r₀) :
    0 < r₀ - R ∧ 0 < r₀ ∧ 0 < (r₀ - R) / r₀ :=
  ⟨sub_pos.2 hr₀, hR.trans_lt hr₀, div_pos (sub_pos.2 hr₀) (hR.trans_lt hr₀)⟩

private lemma shiftRatio_le_one {R r₀ : ℝ} (hR : 0 ≤ R) (hr₀ : R < r₀) : (r₀ - R) / r₀ ≤ 1 := by
  rw [div_le_one (hR.trans_lt hr₀)]
  linarith

private lemma shiftRatio_mul_le {R r₀ r r' : ℝ} (hR : 0 ≤ R) (hr₀ : R < r₀)
    (hr : r₀ ≤ r) (hrr' : r - R ≤ r') : (r₀ - R) / r₀ * r ≤ r' := by
  have hr₀_pos : 0 < r₀ := hR.trans_lt hr₀
  have hdiff : r - R - (r₀ - R) / r₀ * r = R * (r - r₀) / r₀ := by field_simp; ring
  have hnn : 0 ≤ R * (r - r₀) / r₀ := div_nonneg (mul_nonneg hR (sub_nonneg.2 hr)) hr₀_pos.le
  linarith

private lemma sq_sub_le_two_mul {R r r' : ℝ} (hrR : 0 ≤ r - R) (hrr' : r - R ≤ r') :
    r ^ 2 - r' ^ 2 ≤ 2 * r * R := by
  have hsq : (r - R) ^ 2 ≤ r' ^ 2 := by nlinarith
  nlinarith [sq_nonneg R]

private lemma besselSubordRad_Ioi_shift_le (d : ℕ) (α : ℝ) {lam R r₀ r r' : ℝ}
    (hlam : 0 < lam) (hR : 0 ≤ R) (hr₀ : R < r₀) (hr : r₀ ≤ r) (hrr' : r - R ≤ r') :
    ∫ t in Ioi ((r₀ - R) / r₀ * r / (4 * Real.sqrt lam)),
        t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
      Real.exp (2 * Real.sqrt lam * R / ((r₀ - R) / r₀)) * besselSubordRad d lam α r := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.2 hlam
  obtain ⟨_, hr₀_pos, hθ⟩ := shiftMargin_pos hR hr₀
  set θ : ℝ := (r₀ - R) / r₀
  have hr_pos : 0 < r := hr₀_pos.trans_le hr
  have hr'_pos : 0 < r' := by linarith
  set t₀ : ℝ := θ * r / (4 * μ)
  have ht₀ : 0 < t₀ := by positivity
  have hInt' := integrableOn_besselSubordRad d α hlam hr'_pos
  have hInt := integrableOn_besselSubordRad d α hlam hr_pos
  have hpt : ∀ t ∈ Ioi t₀,
      t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
        Real.exp (2 * μ * R / θ) * (t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)))) :=
    fun t (ht : t₀ < t) ↦ by
    have ht_pos : 0 < t := ht₀.trans ht
    have hdiff : (r ^ 2 - r' ^ 2) / (4 * t) ≤ 2 * μ * R / θ := by
      have hnum : r ^ 2 - r' ^ 2 ≤ 2 * r * R := sq_sub_le_two_mul (by linarith) hrr'
      have hden : θ * r / μ ≤ 4 * t := by
        have : 4 * t₀ = θ * r / μ := by dsimp only [t₀]; field_simp
        linarith
      calc (r ^ 2 - r' ^ 2) / (4 * t)
          ≤ (2 * r * R) / (4 * t) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * r * R) / (θ * r / μ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 2 * μ * R / θ := by field_simp
    have hexp : Real.exp (-r' ^ 2 / (4 * t)) ≤
        Real.exp (2 * μ * R / θ) * Real.exp (-r ^ 2 / (4 * t)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : -r' ^ 2 / (4 * t) - -r ^ 2 / (4 * t) = (r ^ 2 - r' ^ 2) / (4 * t) := by ring
      linarith
    calc t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))
        ≤ t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * (Real.exp (2 * μ * R / θ) *
            Real.exp (-r ^ 2 / (4 * t)))) := by gcongr
      _ = Real.exp (2 * μ * R / θ) * (t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)))) := by ring
  calc ∫ t in Ioi t₀, t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))
      ≤ ∫ t in Ioi t₀, Real.exp (2 * μ * R / θ) * (t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)))) :=
        setIntegral_mono_on (hInt'.mono_set (Ioi_subset_Ioi ht₀.le))
          ((hInt.mono_set (Ioi_subset_Ioi ht₀.le)).const_mul _) measurableSet_Ioi hpt
    _ = Real.exp (2 * μ * R / θ) * ∫ t in Ioi t₀, t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t))) :=
        integral_const_mul _ _
    _ ≤ Real.exp (2 * μ * R / θ) * besselSubordRad d lam α r := by
        gcongr
        exact setIntegral_mono_set hInt
          ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)
          (Ioi_subset_Ioi ht₀.le).eventuallySubset

private lemma besselSubordRad_Ioc_raw_le (d : ℕ) (α : ℝ) {lam R r₀ B₁ r r' : ℝ}
    (hlam : 0 < lam) (hR : 0 ≤ R) (hr₀ : R < r₀) (hr : r₀ ≤ r) (hrr' : r - R ≤ r')
    (hB₁_bd : ∀ t ∈ Ioc (0 : ℝ) 1,
      t ^ (α - (d : ℝ) / 2) * Real.exp (-((r₀ - R) ^ 2 / 40 / t)) ≤ B₁) :
    ∫ t in Ioc 0 ((r₀ - R) / r₀ * r / (4 * Real.sqrt lam)),
        t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
      ((4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * Real.sqrt lam * R / ((r₀ - R) / r₀)) *
        Real.exp (-(23 / 20 * Real.sqrt lam * r))) *
        (B₁ + (max 1 ((r₀ - R) / r₀ * r / (4 * Real.sqrt lam))) ^
          (1 + max 0 (α - (d : ℝ) / 2))) := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.2 hlam
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam.le
  set γ : ℝ := α - (d : ℝ) / 2
  set γPos : ℝ := max 0 γ
  have hγPos_nn : 0 ≤ γPos := le_max_left 0 γ
  have hγ_le : γ ≤ γPos := le_max_right 0 γ
  obtain ⟨hρ, hr₀_pos, hθ⟩ := shiftMargin_pos hR hr₀
  set ρ : ℝ := r₀ - R
  set θ : ℝ := ρ / r₀
  have hθ_le : θ ≤ 1 := shiftRatio_le_one hR hr₀
  have hr_pos : 0 < r := hr₀_pos.trans_le hr
  have hr'_pos : 0 < r' := by linarith
  have hρ_le : ρ ≤ r' := by linarith
  have hθr_le : θ * r ≤ r' := shiftRatio_mul_le hR hr₀ hr hrr'
  set t₀ : ℝ := θ * r / (4 * μ)
  have ht₀ : 0 < t₀ := by positivity
  have hInt' := integrableOn_besselSubordRad d α hlam hr'_pos
  have hexp_pt : ∀ t ∈ Ioc (0 : ℝ) t₀,
      t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
        ((4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
          Real.exp (-(23 / 20 * μ * r))) *
          (t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t))) := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ t₀ := ht.2
    have halg : lam * t₀ + 9 * r' ^ 2 / (40 * t₀) ≤ lam * t + 9 * r' ^ 2 / (40 * t) := by
      have hdiff : lam * t + 9 * r' ^ 2 / (40 * t) - (lam * t₀ + 9 * r' ^ 2 / (40 * t₀)) =
          (t₀ - t) * (9 * r' ^ 2 / (40 * t * t₀) - lam) := by field_simp; ring
      have hfac : lam ≤ 9 * r' ^ 2 / (40 * t * t₀) := by
        have h1 : 40 * t * t₀ ≤ 40 * t₀ ^ 2 := by nlinarith
        have h2 : (θ * r) ^ 2 ≤ r' ^ 2 := by
          have hθr_nn : 0 ≤ θ * r := by positivity
          nlinarith
        have h3 : 40 * t₀ ^ 2 * lam = 5 / 2 * (θ * r) ^ 2 := by
          dsimp only [t₀]; rw [div_pow, ← hμ_sq]; field_simp; ring
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hat_t₀ :
        23 / 20 * μ * r - 9 / 5 * μ * R / θ ≤ lam * t₀ + 9 * r' ^ 2 / (40 * t₀) := by
      have hr'sq : r ^ 2 - 2 * r * R ≤ r' ^ 2 := by
        linarith [sq_sub_le_two_mul (by linarith : 0 ≤ r - R) hrr']
      have h1 : lam * t₀ = θ / 4 * μ * r := by dsimp only [t₀]; rw [← hμ_sq]; field_simp
      have h2 : 9 * r' ^ 2 / (40 * t₀) = 9 * μ * r' ^ 2 / (10 * θ * r) := by
        dsimp only [t₀]; field_simp; ring
      have h3 : 9 * μ * (r ^ 2 - 2 * r * R) / (10 * θ * r) ≤ 9 * μ * r' ^ 2 / (10 * θ * r) := by
        gcongr
      have h4 : 9 * μ * (r ^ 2 - 2 * r * R) / (10 * θ * r) =
          9 / (10 * θ) * μ * r - 9 / 5 * μ * R / θ := by field_simp; ring
      have hθ_ineq : 23 / 20 ≤ θ / 4 + 9 / (10 * θ) := by
        have hident : (θ / 4 + 9 / (10 * θ)) - 23 / 20 =
            (5 * θ - 18) * (θ - 1) / (20 * θ) := by field_simp; ring
        have hnonneg : 0 ≤ (5 * θ - 18) * (θ - 1) / (20 * θ) :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by positivity)
        linarith
      have hmul : 23 / 20 * (μ * r) ≤ (θ / 4 + 9 / (10 * θ)) * (μ * r) :=
        mul_le_mul_of_nonneg_right hθ_ineq (by positivity)
      linarith
    have hrem : ρ ^ 2 / 40 / t ≤ r' ^ 2 / (40 * t) := by
      have hsq : ρ ^ 2 ≤ r' ^ 2 := by nlinarith
      rw [div_div]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hsum_exp : 23 / 20 * μ * r - 9 / 5 * μ * R / θ + ρ ^ 2 / 40 / t ≤
        lam * t + r' ^ 2 / (4 * t) := by
      have : r' ^ 2 / (4 * t) = 9 * r' ^ 2 / (40 * t) + r' ^ 2 / (40 * t) := by ring
      linarith
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht_pos.le]
    have hpow : t ^ α * t ^ (-(d : ℝ) / 2) = t ^ γ := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hexp : Real.exp (-(lam * t)) * Real.exp (-r' ^ 2 / (4 * t)) ≤
        Real.exp (9 / 5 * μ * R / θ) * Real.exp (-(23 / 20 * μ * r)) *
          Real.exp (-(ρ ^ 2 / 40 / t)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : -(lam * t) + -r' ^ 2 / (4 * t) = -(lam * t + r' ^ 2 / (4 * t)) := by ring
      linarith
    calc t ^ α * Real.exp (-(lam * t)) *
          ((4 * π) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))
        = (4 * π) ^ (-(d : ℝ) / 2) * t ^ γ *
          (Real.exp (-(lam * t)) * Real.exp (-r' ^ 2 / (4 * t))) := by rw [← hpow]; ring
      _ ≤ (4 * π) ^ (-(d : ℝ) / 2) * t ^ γ *
          (Real.exp (9 / 5 * μ * R / θ) * Real.exp (-(23 / 20 * μ * r)) *
            Real.exp (-(ρ ^ 2 / 40 / t))) := by gcongr
      _ = ((4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
          Real.exp (-(23 / 20 * μ * r))) *
          (t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t))) := by ring
  set A : ℝ := max 1 t₀
  have hA_ge1 : 1 ≤ A := le_max_left 1 t₀
  have hA_get₀ : t₀ ≤ A := le_max_right 1 t₀
  have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)))
      (Ioc 0 A) volume := by
    have hfull := integrableOn_Ioi_rpow_mul_exp_neg_sub γ (lam := 1) (c := ρ ^ 2 / 40)
      zero_lt_one (by positivity)
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ γ * Real.exp (-(1 * t)) *
        Real.exp (-(ρ ^ 2 / 40 / t))) (Ioc 0 A) volume := hfull.mono_set Ioc_subset_Ioi_self
    refine (h1.const_mul (Real.exp A)).mono'
      (((measurable_id.pow_const γ).mul (Real.continuous_exp.measurable.comp
        (measurable_const.div measurable_id).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t))
        = Real.exp t * (t ^ γ * Real.exp (-(1 * t)) * Real.exp (-(ρ ^ 2 / 40 / t))) := by
          rw [one_mul, ← mul_assoc, mul_left_comm (Real.exp t), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ ≤ Real.exp A * (t ^ γ * Real.exp (-(1 * t)) * Real.exp (-(ρ ^ 2 / 40 / t))) := by
          gcongr; exact ht.2
  have hIoc_bd : ∫ t in Ioc 0 t₀, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)) ≤
      B₁ + A ^ (1 + γPos) := by
    have hstep1 : ∫ t in Ioc 0 t₀, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)) ≤
        ∫ t in Ioc 0 A, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)) :=
      setIntegral_mono_set hdom_int
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by have := ht.1; positivity)
        (Ioc_subset_Ioc_right hA_get₀).eventuallySubset
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioc 1 A = Ioc 0 A :=
      Set.Ioc_union_Ioc_eq_Ioc zero_le_one hA_ge1
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 A) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (hdom_int.mono_set (Ioc_subset_Ioc_right hA_ge1))
      (hdom_int.mono_set (Ioc_subset_Ioc_left zero_le_one))] at hstep1
    have h1 : ∫ t in Ioc (0 : ℝ) 1, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)) ≤ B₁ := by
      have hle := setIntegral_mono_on (hdom_int.mono_set (Ioc_subset_Ioc_right hA_ge1))
        (integrableOn_const (C := B₁) measure_Ioc_lt_top.ne) measurableSet_Ioc hB₁_bd
      simpa [Measure.real] using hle
    have h2 : ∫ t in Ioc (1 : ℝ) A, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)) ≤
        A ^ (1 + γPos) := by
      have hle := setIntegral_mono_on (hdom_int.mono_set (Ioc_subset_Ioc_left zero_le_one))
        (integrableOn_const (C := A ^ γPos) measure_Ioc_lt_top.ne) measurableSet_Ioc
        fun t ht ↦ by
          have ht1 : 1 ≤ t := ht.1.le
          have ht0 : 0 < t := zero_lt_one.trans ht.1
          calc t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t))
              ≤ t ^ γ * 1 := by
                gcongr
                exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
            _ = t ^ γ := mul_one _
            _ ≤ t ^ γPos := Real.rpow_le_rpow_of_exponent_le ht1 hγ_le
            _ ≤ A ^ γPos := Real.rpow_le_rpow ht0.le ht.2 hγPos_nn
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 hA_ge1)] at hle
      have hA0 : 0 < A := zero_lt_one.trans_le hA_ge1
      calc ∫ t in Ioc (1 : ℝ) A, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t))
          ≤ (A - 1) * A ^ γPos := hle
        _ ≤ A * A ^ γPos := by gcongr; linarith
        _ = A ^ (1 + γPos) := by rw [Real.rpow_add hA0, Real.rpow_one]
    linarith
  calc ∫ t in Ioc 0 t₀, t ^ α * Real.exp (-(lam * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))
      ≤ ∫ t in Ioc 0 t₀, ((4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
          Real.exp (-(23 / 20 * μ * r))) *
          (t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t))) :=
        setIntegral_mono_on (hInt'.mono_set Ioc_subset_Ioi_self)
          ((hdom_int.mono_set (Ioc_subset_Ioc_right hA_get₀)).const_mul _)
          measurableSet_Ioc hexp_pt
    _ = ((4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
          Real.exp (-(23 / 20 * μ * r))) *
          ∫ t in Ioc 0 t₀, t ^ γ * Real.exp (-(ρ ^ 2 / 40 / t)) :=
        integral_const_mul _ _
    _ ≤ _ := by gcongr

private lemma exists_besselSubordRad_shift_le (d : ℕ) (α : ℝ) {lam R r₀ : ℝ}
    (hlam : 0 < lam) (hR : 0 ≤ R) (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ r r' : ℝ, r₀ ≤ r → r - R ≤ r' → r' ≤ r →
      besselSubordRad d lam α r' ≤ C * besselSubordRad d lam α r := by
  set μ : ℝ := Real.sqrt lam
  have hμ : 0 < μ := Real.sqrt_pos.2 hlam
  set γ : ℝ := α - (d : ℝ) / 2
  set γPos : ℝ := max 0 γ
  have hγPos_nn : 0 ≤ γPos := le_max_left 0 γ
  obtain ⟨hρ, hr₀_pos, hθ⟩ := shiftMargin_pos hR hr₀
  set ρ : ℝ := r₀ - R
  set θ : ℝ := ρ / r₀
  obtain ⟨cLo, hcLo, hLo⟩ := besselSubordRad_lower_bound d α hlam
    (by norm_num : (0 : ℝ) < 1 / 9) hr₀_pos
  obtain ⟨B₁, hB₁, hB₁_bd⟩ := exists_rpow_mul_exp_neg_div_le_on_Ioc γ
    (c := ρ ^ 2 / 40) (M := 1) (by positivity) zero_lt_one
  set M_gap : ℝ := 17 / 180 * μ
  have hM_gap : 0 < M_gap := by positivity
  obtain ⟨B_exp1, hB_exp1, hExp1⟩ := exists_rpow_mul_exp_neg_le_on_Ici (-(γ + 1)) hM_gap hr₀_pos
  obtain ⟨B_exp2, hB_exp2, hExp2⟩ := exists_rpow_mul_exp_neg_le_on_Ici (γPos - γ) hM_gap hr₀_pos
  set M_A : ℝ := max (1 / r₀) (θ / (4 * μ))
  have hM_A : 0 < M_A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_tail : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
    (B₁ * B_exp1 + M_A ^ (1 + γPos) * B_exp2) / cLo
  have hC_tail : 0 < C_tail := by positivity
  set C : ℝ := Real.exp (2 * μ * R / θ) + C_tail
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun r r' hr hrr' _ ↦ ?_⟩
  have hr_pos : 0 < r := hr₀_pos.trans_le hr
  have hr'_pos : 0 < r' := by linarith
  set t₀ : ℝ := θ * r / (4 * μ)
  have ht₀ : 0 < t₀ := by positivity
  have hInt' := integrableOn_besselSubordRad d α hlam hr'_pos
  have hsplit : besselSubordRad d lam α r' =
      (∫ t in Ioc 0 t₀, t ^ α * Real.exp (-(lam * t)) *
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))) +
      (∫ t in Ioi t₀, t ^ α * Real.exp (-(lam * t)) *
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))) := by
    rw [besselSubordRad, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hInt'.mono_set Ioc_subset_Ioi_self) (hInt'.mono_set (Ioi_subset_Ioi ht₀.le)),
      Set.Ioc_union_Ioi_eq_Ioi ht₀.le]
  have hPart2 : ∫ t in Ioi t₀, t ^ α * Real.exp (-(lam * t)) *
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
      Real.exp (2 * μ * R / θ) * besselSubordRad d lam α r :=
    besselSubordRad_Ioi_shift_le d α hlam hR hr₀ hr hrr'
  set A : ℝ := max 1 t₀
  have hPart1_raw : ∫ t in Ioc 0 t₀, t ^ α * Real.exp (-(lam * t)) *
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
      ((4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
        Real.exp (-(23 / 20 * μ * r))) * (B₁ + A ^ (1 + γPos)) :=
    besselSubordRad_Ioc_raw_le d α hlam hR hr₀ hr hrr' hB₁_bd
  have hA_le : A ≤ M_A * r := by
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 / r₀ * r₀ := by field_simp
        _ ≤ 1 / r₀ * r := by gcongr
        _ ≤ M_A * r := by gcongr; exact le_max_left _ _
    · calc t₀ = (θ / (4 * μ)) * r := by dsimp only [t₀]; ring
        _ ≤ M_A * r := by gcongr; exact le_max_right _ _
  have hA_pow : A ^ (1 + γPos) ≤ M_A ^ (1 + γPos) * r ^ (1 + γPos) := by
    calc A ^ (1 + γPos)
        ≤ (M_A * r) ^ (1 + γPos) :=
          Real.rpow_le_rpow (by positivity) hA_le (by positivity)
      _ = _ := Real.mul_rpow hM_A.le hr_pos.le
  have hLo_r := hLo r hr
  have hexp_split : Real.exp (-(23 / 20 * μ * r)) =
      Real.exp (-(M_gap * r)) * Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r)) := by
    rw [← Real.exp_add]
    congr 1; dsimp only [M_gap]; ring
  have hterm1 : Real.exp (-(M_gap * r)) * B₁ ≤ (B₁ * B_exp1) * r ^ (γ + 1) := by
    have h1 := hExp1 r hr
    have hrp : r ^ (-(γ + 1)) * r ^ (γ + 1) = 1 := by
      rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
    calc Real.exp (-(M_gap * r)) * B₁
        = B₁ * ((r ^ (-(γ + 1)) * Real.exp (-(M_gap * r))) * r ^ (γ + 1)) := by
          rw [mul_right_comm (r ^ (-(γ + 1))), hrp, one_mul, mul_comm]
      _ ≤ B₁ * (B_exp1 * r ^ (γ + 1)) := by gcongr
      _ = (B₁ * B_exp1) * r ^ (γ + 1) := by ring
  have hterm2 : Real.exp (-(M_gap * r)) * r ^ (1 + γPos) ≤ B_exp2 * r ^ (γ + 1) := by
    have h2 := hExp2 r hr
    have hrp : r ^ (1 + γPos) = r ^ (γPos - γ) * r ^ (γ + 1) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [hrp]
    calc Real.exp (-(M_gap * r)) * (r ^ (γPos - γ) * r ^ (γ + 1))
        = (r ^ (γPos - γ) * Real.exp (-(M_gap * r))) * r ^ (γ + 1) := by ring
      _ ≤ B_exp2 * r ^ (γ + 1) := by gcongr
  have hcomb : Real.exp (-(23 / 20 * μ * r)) * (B₁ + A ^ (1 + γPos)) ≤
      (B₁ * B_exp1 + M_A ^ (1 + γPos) * B_exp2) *
        (r ^ (γ + 1) * Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r))) := by
    rw [hexp_split]
    calc Real.exp (-(M_gap * r)) * Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r)) *
          (B₁ + A ^ (1 + γPos))
        ≤ Real.exp (-(M_gap * r)) * Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r)) *
          (B₁ + M_A ^ (1 + γPos) * r ^ (1 + γPos)) := by gcongr
      _ = (Real.exp (-(M_gap * r)) * B₁ +
            M_A ^ (1 + γPos) * (Real.exp (-(M_gap * r)) * r ^ (1 + γPos))) *
            Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r)) := by ring
      _ ≤ ((B₁ * B_exp1) * r ^ (γ + 1) +
            M_A ^ (1 + γPos) * (B_exp2 * r ^ (γ + 1))) *
            Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r)) := by gcongr
      _ = _ := by ring
  have hPart1 : ∫ t in Ioc 0 t₀, t ^ α * Real.exp (-(lam * t)) *
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
      C_tail * besselSubordRad d lam α r := by
    calc ∫ t in Ioc 0 t₀, t ^ α * Real.exp (-(lam * t)) *
            ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))
        ≤ (4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
            (Real.exp (-(23 / 20 * μ * r)) * (B₁ + A ^ (1 + γPos))) :=
          hPart1_raw.trans_eq (by ring)
      _ ≤ (4 * π) ^ (-(d : ℝ) / 2) * Real.exp (9 / 5 * μ * R / θ) *
            ((B₁ * B_exp1 + M_A ^ (1 + γPos) * B_exp2) *
              (r ^ (γ + 1) * Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r)))) := by gcongr
      _ = C_tail * (cLo * r ^ (γ + 1) * Real.exp (-((1 + (1 / 9 : ℝ) / 2) * μ * r))) := by
          dsimp only [C_tail]; field_simp
      _ ≤ C_tail * besselSubordRad d lam α r := by gcongr
  dsimp only [C]
  rw [hsplit, add_mul]
  linarith

private lemma exists_rpow_mul_besselSubordRad_shift_le_of_lt (d : ℕ) (α₁ α₂ β : ℝ)
    {lam₁ lam₂ R r₀ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (hR : 0 ≤ R) (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ r r' : ℝ, r₀ ≤ r → r - R ≤ r' → r' ≤ r →
      r' ^ β * besselSubordRad d lam₂ α₂ r' ≤ C * besselSubordRad d lam₁ α₁ r := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
  set μ₁ : ℝ := Real.sqrt lam₁
  set μ₂ : ℝ := Real.sqrt lam₂
  have hμ₁ : 0 < μ₁ := Real.sqrt_pos.2 hlam₁
  have hμ₂ : 0 < μ₂ := Real.sqrt_pos.2 hlam₂
  have hμ_lt : μ₁ < μ₂ := Real.sqrt_lt_sqrt hlam₁.le hlt
  obtain ⟨hρ, hr₀_pos, hθ⟩ := shiftMargin_pos hR hr₀
  set ρ : ℝ := r₀ - R
  set θ : ℝ := ρ / r₀
  set q : ℝ := (μ₁ + μ₂) / (2 * μ₂)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    linarith
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  set δ : ℝ := (μ₂ - μ₁) / (2 * μ₁)
  have hδ : 0 < δ := by positivity
  obtain ⟨cLo, hcLo, hLo⟩ := besselSubordRad_lower_bound d α₁ hlam₁ hδ hr₀_pos
  set I₀ : ℝ := (4 * π) ^ (-(d : ℝ) / 2) *
    ∫ t in Ioi (0 : ℝ), t ^ (α₂ - (d : ℝ) / 2) *
      Real.exp (-((1 - q) * lam₂ * t)) * Real.exp (-((1 - q) * (ρ ^ 2 / 4) / t))
  have hI₀_int : IntegrableOn (fun t : ℝ ↦ t ^ (α₂ - (d : ℝ) / 2) *
      Real.exp (-((1 - q) * lam₂ * t)) * Real.exp (-((1 - q) * (ρ ^ 2 / 4) / t)))
      (Ioi 0) volume :=
    integrableOn_Ioi_rpow_mul_exp_neg_sub (α₂ - (d : ℝ) / 2) (by positivity) (by positivity)
  have hI₀_nn : 0 ≤ I₀ := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
  set gap : ℝ := (μ₂ - μ₁) / 4
  have hgap : 0 < gap := by positivity
  set γ₁ : ℝ := α₁ - (d : ℝ) / 2
  set cβ : ℝ := max (θ ^ β) 1
  have hcβ : 0 < cβ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨B_exp, hB_exp, hExp⟩ := exists_rpow_mul_exp_neg_le_on_Ici (β - (γ₁ + 1)) hgap hr₀_pos
  set C : ℝ := max 1 (cβ * (I₀ + 1) * Real.exp (q * μ₂ * R) * B_exp / cLo)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun r r' hr hrr' hr'r ↦ ?_⟩
  have hr_pos : 0 < r := hr₀_pos.trans_le hr
  have hr'_pos : 0 < r' := by linarith
  have hρ_le : ρ ≤ r' := by linarith
  have hθr_le : θ * r ≤ r' := shiftRatio_mul_le hR hr₀ hr hrr'
  have hr'β : r' ^ β ≤ cβ * r ^ β := by
    rcases le_or_gt 0 β with hβ | hβ
    · have hle := mul_le_mul_of_nonneg_right (le_max_right (θ ^ β) 1)
        (Real.rpow_nonneg hr_pos.le β)
      rw [one_mul] at hle
      exact (Real.rpow_le_rpow hr'_pos.le hr'r hβ).trans hle
    · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < θ * r) hθr_le hβ.le
      rw [Real.mul_rpow hθ.le hr_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (by positivity))
  have hInt' := integrableOn_besselSubordRad d α₂ hlam₂ hr'_pos
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      t ^ α₂ * Real.exp (-(lam₂ * t)) *
          ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t))) ≤
        (Real.exp (q * μ₂ * R) * Real.exp (-(q * μ₂ * r)) * (4 * π) ^ (-(d : ℝ) / 2)) *
          (t ^ (α₂ - (d : ℝ) / 2) * Real.exp (-((1 - q) * lam₂ * t)) *
            Real.exp (-((1 - q) * (ρ ^ 2 / 4) / t))) := fun t (ht : 0 < t) ↦ by
    have hamgm : μ₂ * r' ≤ lam₂ * t + r' ^ 2 / (4 * t) := by
      have hsq : 0 ≤ (μ₂ * Real.sqrt t - r' / (2 * Real.sqrt t)) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      have hexp : (μ₂ * Real.sqrt t - r' / (2 * Real.sqrt t)) ^ 2 =
          lam₂ * t + r' ^ 2 / (4 * t) - μ₂ * r' := by
        rw [sub_sq, mul_pow, Real.sq_sqrt hlam₂.le, Real.sq_sqrt ht.le, div_pow, mul_pow,
          Real.sq_sqrt ht.le]
        field_simp
        ring
      linarith
    have hrem : ρ ^ 2 / 4 / t ≤ r' ^ 2 / (4 * t) := by
      have hsq : ρ ^ 2 ≤ r' ^ 2 := by nlinarith
      rw [div_div]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have htot : q * μ₂ * r - q * μ₂ * R + (1 - q) * lam₂ * t +
        (1 - q) * (ρ ^ 2 / 4) / t ≤ lam₂ * t + r' ^ 2 / (4 * t) := by
      have h1 : q * μ₂ * (r - R) ≤ q * (lam₂ * t + r' ^ 2 / (4 * t)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hrr' hμ₂.le).trans hamgm) hq0.le
      have h2 : (1 - q) * (ρ ^ 2 / 4) / t ≤ (1 - q) * (r' ^ 2 / (4 * t)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hrem h1q.le
      linarith
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le]
    have hpow : t ^ α₂ * t ^ (-(d : ℝ) / 2) = t ^ (α₂ - (d : ℝ) / 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hexp : Real.exp (-(lam₂ * t)) * Real.exp (-r' ^ 2 / (4 * t)) ≤
        Real.exp (q * μ₂ * R) * Real.exp (-(q * μ₂ * r)) *
          (Real.exp (-((1 - q) * lam₂ * t)) * Real.exp (-((1 - q) * (ρ ^ 2 / 4) / t))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : -(lam₂ * t) + -r' ^ 2 / (4 * t) = -(lam₂ * t + r' ^ 2 / (4 * t)) := by ring
      linarith
    calc t ^ α₂ * Real.exp (-(lam₂ * t)) *
          ((4 * π) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-r' ^ 2 / (4 * t)))
        = (4 * π) ^ (-(d : ℝ) / 2) * t ^ (α₂ - (d : ℝ) / 2) *
          (Real.exp (-(lam₂ * t)) * Real.exp (-r' ^ 2 / (4 * t))) := by rw [← hpow]; ring
      _ ≤ (4 * π) ^ (-(d : ℝ) / 2) * t ^ (α₂ - (d : ℝ) / 2) *
          (Real.exp (q * μ₂ * R) * Real.exp (-(q * μ₂ * r)) *
            (Real.exp (-((1 - q) * lam₂ * t)) *
              Real.exp (-((1 - q) * (ρ ^ 2 / 4) / t)))) := by gcongr
      _ = _ := by ring
  have hJ_le : besselSubordRad d lam₂ α₂ r' ≤
      I₀ * Real.exp (q * μ₂ * R) * Real.exp (-(q * μ₂ * r)) := by
    have hle := setIntegral_mono_on hInt' (hI₀_int.const_mul _) measurableSet_Ioi hpt
    rw [integral_const_mul] at hle
    exact hle.trans_eq (by dsimp only [I₀]; ring)
  have hexp_split : Real.exp (-(q * μ₂ * r)) =
      Real.exp (-(gap * r)) * Real.exp (-((1 + δ / 2) * μ₁ * r)) := by
    rw [← Real.exp_add]
    congr 1
    have hqμ : q * μ₂ = (μ₁ + μ₂) / 2 := by dsimp only [q]; field_simp
    have hδμ : (1 + δ / 2) * μ₁ = (3 * μ₁ + μ₂) / 4 := by
      dsimp only [δ]; field_simp; ring
    dsimp only [gap]
    rw [hqμ, hδμ]
    ring
  have hpow_exp : r ^ β * Real.exp (-(gap * r)) ≤ B_exp * r ^ (γ₁ + 1) := by
    have h1 := hExp r hr
    have hrp : r ^ β = r ^ (β - (γ₁ + 1)) * r ^ (γ₁ + 1) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [hrp]
    calc r ^ (β - (γ₁ + 1)) * r ^ (γ₁ + 1) * Real.exp (-(gap * r))
        = (r ^ (β - (γ₁ + 1)) * Real.exp (-(gap * r))) * r ^ (γ₁ + 1) := by ring
      _ ≤ B_exp * r ^ (γ₁ + 1) := by gcongr
  have hLo_r := hLo r hr
  calc r' ^ β * besselSubordRad d lam₂ α₂ r'
      ≤ (cβ * r ^ β) * (I₀ * Real.exp (q * μ₂ * R) * Real.exp (-(q * μ₂ * r))) := by
        refine mul_le_mul hr'β hJ_le (besselSubordRad_nonneg _ _ _ _) (by positivity)
    _ ≤ (cβ * r ^ β) *
          ((I₀ + 1) * Real.exp (q * μ₂ * R) * Real.exp (-(q * μ₂ * r))) := by
        gcongr; linarith
    _ = cβ * (I₀ + 1) * Real.exp (q * μ₂ * R) *
          ((r ^ β * Real.exp (-(gap * r))) * Real.exp (-((1 + δ / 2) * μ₁ * r))) := by
        rw [hexp_split]; ring
    _ ≤ cβ * (I₀ + 1) * Real.exp (q * μ₂ * R) *
          ((B_exp * r ^ (γ₁ + 1)) * Real.exp (-((1 + δ / 2) * μ₁ * r))) := by gcongr
    _ = (cβ * (I₀ + 1) * Real.exp (q * μ₂ * R) * B_exp / cLo) *
          (cLo * r ^ (γ₁ + 1) * Real.exp (-((1 + δ / 2) * μ₁ * r))) := by field_simp
    _ ≤ C * (cLo * r ^ (γ₁ + 1) * Real.exp (-((1 + δ / 2) * μ₁ * r))) := by
        gcongr; exact le_max_right _ _
    _ ≤ C * besselSubordRad d lam₁ α₁ r := by gcongr

end HarnackShifts

section HarnackShiftCorollaries

private lemma exists_subord_shift_le_of_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → ℝ} {c lam α R r₀ : ℝ}
    (hc : 0 ≤ c) (hlam : 0 < lam) (hR : 0 ≤ R) (hr₀ : R < r₀)
    (hF : ∀ x : E, F x = c * besselSubordRad (Module.finrank ℝ E) lam α ‖x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ → F (z - h) ≤ C * F z := by
  obtain ⟨C₀, _, hshift⟩ := exists_besselSubordRad_shift_le (Module.finrank ℝ E) α hlam hR hr₀
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z h hh hz ↦ ?_⟩
  have hr₀_pos : 0 < r₀ := hR.trans_lt hr₀
  have hz_pos : 0 < ‖z‖ := hr₀_pos.trans_le hz
  have hnn : 0 ≤ besselSubordRad (Module.finrank ℝ E) lam α ‖z‖ :=
    besselSubordRad_nonneg _ _ _ _
  rw [hF (z - h), hF z]
  rcases le_or_gt ‖z‖ ‖z - h‖ with hge | hlt
  · have hmono := besselSubordRad_le_of_le (Module.finrank ℝ E) α hlam hz_pos hge
    calc c * besselSubordRad (Module.finrank ℝ E) lam α ‖z - h‖
        ≤ c * besselSubordRad (Module.finrank ℝ E) lam α ‖z‖ := mul_le_mul_of_nonneg_left hmono hc
      _ = 1 * (c * besselSubordRad (Module.finrank ℝ E) lam α ‖z‖) := (one_mul _).symm
      _ ≤ max 1 C₀ * (c * besselSubordRad (Module.finrank ℝ E) lam α ‖z‖) := by
          gcongr; exact le_max_left _ _
  · have hlo : ‖z‖ - R ≤ ‖z - h‖ := by linarith [norm_sub_norm_le z h]
    have h1 := hshift ‖z‖ ‖z - h‖ hz hlo hlt.le
    calc c * besselSubordRad (Module.finrank ℝ E) lam α ‖z - h‖
        ≤ c * (C₀ * besselSubordRad (Module.finrank ℝ E) lam α ‖z‖) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = C₀ * (c * besselSubordRad (Module.finrank ℝ E) lam α ‖z‖) := by ring
      _ ≤ max 1 C₀ * (c * besselSubordRad (Module.finrank ℝ E) lam α ‖z‖) := by
          gcongr; exact le_max_right _ _

private lemma exists_rpow_mul_subord_shift_le_of_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F₁ F₂ : E → ℝ} {c₁ c₂ lam₁ lam₂ α₁ α₂ R r₀ : ℝ}
    (β : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (hR : 0 ≤ R) (hr₀ : R < r₀)
    (hF₁ : ∀ x : E, F₁ x = c₁ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖x‖)
    (hF₂ : ∀ x : E, F₂ x = c₂ * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      ‖z - h‖ ^ β * F₂ (z - h) ≤ C * F₁ z := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
  have hr₀_pos : 0 < r₀ := hR.trans_lt hr₀
  obtain ⟨C₀, hC₀, hshift⟩ := exists_rpow_mul_besselSubordRad_shift_le_of_lt
    (Module.finrank ℝ E) α₁ α₂ β hlam₁ hlt hR hr₀
  set K : ℝ := max ((1 + R / r₀) ^ β) 1
  have hK : 1 ≤ K := le_max_right _ _
  set C : ℝ := c₂ * K * C₀ / c₁
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun z h hh hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := hr₀_pos.trans_le hz
  have hnn₁ : 0 ≤ besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖ :=
    besselSubordRad_nonneg _ _ _ _
  have hnn₂ : 0 ≤ besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z - h‖ :=
    besselSubordRad_nonneg _ _ _ _
  rw [hF₂ (z - h), hF₁ z]
  rcases le_or_gt ‖z‖ ‖z - h‖ with hge | hlt'
  · have hzh_le : ‖z - h‖ ≤ (1 + R / r₀) * ‖z‖ := by
      have htri : ‖z - h‖ ≤ ‖z‖ + ‖h‖ := norm_sub_le z h
      have hR_le : R ≤ R / r₀ * ‖z‖ := by
        calc R = R / r₀ * r₀ := by field_simp
          _ ≤ R / r₀ * ‖z‖ := by gcongr
      linarith
    have hpow : ‖z - h‖ ^ β ≤ K * ‖z‖ ^ β := by
      rcases le_or_gt 0 β with hβ | hβ
      · calc ‖z - h‖ ^ β ≤ ((1 + R / r₀) * ‖z‖) ^ β :=
            Real.rpow_le_rpow (norm_nonneg _) hzh_le hβ
          _ = (1 + R / r₀) ^ β * ‖z‖ ^ β := Real.mul_rpow (by positivity) hz_pos.le
          _ ≤ K * ‖z‖ ^ β := by gcongr; exact le_max_left _ _
      · calc ‖z - h‖ ^ β ≤ ‖z‖ ^ β := Real.rpow_le_rpow_of_nonpos hz_pos hge hβ.le
          _ = 1 * ‖z‖ ^ β := (one_mul _).symm
          _ ≤ K * ‖z‖ ^ β := by gcongr
    have hmono := besselSubordRad_le_of_le (Module.finrank ℝ E) α₂ hlam₂ hz_pos hge
    have h0 := hshift ‖z‖ ‖z‖ hz (by linarith) le_rfl
    calc ‖z - h‖ ^ β * (c₂ * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z - h‖)
        = c₂ * (‖z - h‖ ^ β * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z - h‖) := by ring
      _ ≤ c₂ * ((K * ‖z‖ ^ β) * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z‖) := by gcongr
      _ = c₂ * K * (‖z‖ ^ β * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z‖) := by ring
      _ ≤ c₂ * K * (C₀ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖) := by gcongr
      _ = C * (c₁ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖) := by
          dsimp only [C]; field_simp
  · have hlo : ‖z‖ - R ≤ ‖z - h‖ := by linarith [norm_sub_norm_le z h]
    have h0 := hshift ‖z‖ ‖z - h‖ hz hlo hlt'.le
    calc ‖z - h‖ ^ β * (c₂ * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z - h‖)
        = c₂ * (‖z - h‖ ^ β * besselSubordRad (Module.finrank ℝ E) lam₂ α₂ ‖z - h‖) := by ring
      _ ≤ c₂ * (C₀ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖) := by gcongr
      _ = c₂ * 1 * (C₀ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖) := by ring
      _ ≤ c₂ * K * (C₀ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖) := by gcongr
      _ = C * (c₁ * besselSubordRad (Module.finrank ℝ E) lam₁ α₁ ‖z‖) := by
          dsimp only [C]; field_simp

/-- **Harnack shift inequality for `shiftedBesselKernel`**: for `lam > 0`, `s > 0`, `R ≥ 0`,
and `r₀ > R`, there exists `C > 0` such that `G_s^{(λ)}(z - h) ≤ C * G_s^{(λ)}(z)` whenever
`‖h‖ ≤ R` and `r₀ ≤ ‖z‖`. -/
theorem exists_shiftedBesselKernel_shift_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam s R r₀ : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hR : 0 ≤ R)
    (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      shiftedBesselKernel lam s (z - h) ≤ C * shiftedBesselKernel lam s z :=
  exists_subord_shift_le_of_eq E (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le)
    hlam hR hr₀ (shiftedBesselKernel_eq_besselSubordRad lam s)

/-- **Harnack shift inequality for `besselKernel`**: for `s > 0`, `R ≥ 0`, and `r₀ > R`,
there exists `C > 0` such that `G_s(z - h) ≤ C * G_s(z)` whenever `‖h‖ ≤ R` and
`r₀ ≤ ‖z‖`. -/
theorem exists_besselKernel_shift_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s R r₀ : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      besselKernel s (z - h) ≤ C * besselKernel s z := by
  simpa only [← shiftedBesselKernel_one] using
    exists_shiftedBesselKernel_shift_le E zero_lt_one hs hR hr₀

/-- **Harnack shift inequality for `besselRadGrad`**: for `lam > 0`, `s > 0`, `R ≥ 0`, and
`r₀ > R`, there exists `C > 0` such that `H_s^{(λ)}(z - h) ≤ C * H_s^{(λ)}(z)` whenever
`‖h‖ ≤ R` and `r₀ ≤ ‖z‖`. -/
theorem exists_besselRadGrad_shift_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam s R r₀ : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hR : 0 ≤ R) (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      besselRadGrad lam s (z - h) ≤ C * besselRadGrad lam s z :=
  exists_subord_shift_le_of_eq E
    (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le) (by positivity))
    hlam hR hr₀ (besselRadGrad_eq_besselSubordRad lam s)

/-- **Strict-decay shift inequality for `shiftedBesselKernel` against `shiftedBesselKernel`**:
for `0 < lam₁ < lam₂`, `s₁, s₂ > 0`, `β : ℝ`, `R ≥ 0`, and `r₀ > R`, there exists `C > 0` such
that `‖z - h‖ ^ β * G_{s₂}^{(λ₂)}(z - h) ≤ C * G_{s₁}^{(λ₁)}(z)` whenever `‖h‖ ≤ R` and
`r₀ ≤ ‖z‖`. -/
theorem exists_rpow_mul_shiftedBesselKernel_shift_le_of_lt (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam₁ lam₂ s₁ s₂ R r₀ : ℝ} (β : ℝ) (hlam₁ : 0 < lam₁)
    (hlt : lam₁ < lam₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hR : 0 ≤ R) (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      ‖z - h‖ ^ β * shiftedBesselKernel lam₂ s₂ (z - h) ≤ C * shiftedBesselKernel lam₁ s₁ z :=
  exists_rpow_mul_subord_shift_le_of_eq E β
    (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₁)))
    (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₂)))
    hlam₁ hlt hR hr₀
    (shiftedBesselKernel_eq_besselSubordRad lam₁ s₁)
    (shiftedBesselKernel_eq_besselSubordRad lam₂ s₂)

/-- **Strict-decay shift inequality for `besselRadGrad` against `besselRadGrad`**:
for `0 < lam₁ < lam₂`, `s₁, s₂ > 0`, `β : ℝ`, `R ≥ 0`, and `r₀ > R`, there exists `C > 0` such
that `‖z - h‖ ^ β * H_{s₂}^{(λ₂)}(z - h) ≤ C * H_{s₁}^{(λ₁)}(z)` whenever `‖h‖ ≤ R` and
`r₀ ≤ ‖z‖`. -/
theorem exists_rpow_mul_besselRadGrad_shift_le_of_lt (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam₁ lam₂ s₁ s₂ R r₀ : ℝ} (β : ℝ) (hlam₁ : 0 < lam₁)
    (hlt : lam₁ < lam₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hR : 0 ≤ R) (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      ‖z - h‖ ^ β * besselRadGrad lam₂ s₂ (z - h) ≤ C * besselRadGrad lam₁ s₁ z :=
  exists_rpow_mul_subord_shift_le_of_eq E β
    (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₁))) (by norm_num))
    (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₂))) (by norm_num))
    hlam₁ hlt hR hr₀
    (besselRadGrad_eq_besselSubordRad lam₁ s₁)
    (besselRadGrad_eq_besselSubordRad lam₂ s₂)

/-- **Strict-decay shift inequality for `besselRadGrad` against `shiftedBesselKernel`**:
for `0 < lam₁ < lam₂`, `s₁, s₂ > 0`, `β : ℝ`, `R ≥ 0`, and `r₀ > R`, there exists `C > 0` such
that `‖z - h‖ ^ β * H_{s₂}^{(λ₂)}(z - h) ≤ C * G_{s₁}^{(λ₁)}(z)` whenever `‖h‖ ≤ R` and
`r₀ ≤ ‖z‖`. -/
theorem exists_rpow_mul_besselRadGrad_shift_le_shiftedBesselKernel_of_lt (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam₁ lam₂ s₁ s₂ R r₀ : ℝ} (β : ℝ)
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hR : 0 ≤ R)
    (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      ‖z - h‖ ^ β * besselRadGrad lam₂ s₂ (z - h) ≤ C * shiftedBesselKernel lam₁ s₁ z :=
  exists_rpow_mul_subord_shift_le_of_eq E β
    (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₁)))
    (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₂))) (by norm_num))
    hlam₁ hlt hR hr₀
    (shiftedBesselKernel_eq_besselSubordRad lam₁ s₁)
    (besselRadGrad_eq_besselSubordRad lam₂ s₂)

/-- **Strict-decay shift inequality for `shiftedBesselKernel` against `besselRadGrad`**:
for `0 < lam₁ < lam₂`, `s₁, s₂ > 0`, `β : ℝ`, `R ≥ 0`, and `r₀ > R`, there exists `C > 0` such
that `‖z - h‖ ^ β * G_{s₂}^{(λ₂)}(z - h) ≤ C * H_{s₁}^{(λ₁)}(z)` whenever `‖h‖ ≤ R` and
`r₀ ≤ ‖z‖`. -/
theorem exists_rpow_mul_shiftedBesselKernel_shift_le_besselRadGrad_of_lt (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam₁ lam₂ s₁ s₂ R r₀ : ℝ} (β : ℝ)
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hR : 0 ≤ R)
    (hr₀ : R < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, ‖h‖ ≤ R → r₀ ≤ ‖z‖ →
      ‖z - h‖ ^ β * shiftedBesselKernel lam₂ s₂ (z - h) ≤ C * besselRadGrad lam₁ s₁ z :=
  exists_rpow_mul_subord_shift_le_of_eq E β
    (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₁))) (by norm_num))
    (inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs₂)))
    hlam₁ hlt hR hr₀
    (besselRadGrad_eq_besselSubordRad lam₁ s₁)
    (shiftedBesselKernel_eq_besselSubordRad lam₂ s₂)

example :
    (∃ z h : ℝ, ‖h‖ ≤ 1 ∧ (2 : ℝ) ≤ ‖z‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ z h : ℝ, ‖h‖ ≤ 1 → (2 : ℝ) ≤ ‖z‖ →
      besselKernel 2 (z - h) ≤ C * besselKernel 2 z) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ z h : ℝ, ‖h‖ ≤ 1 → (2 : ℝ) ≤ ‖z‖ →
      ‖z - h‖ ^ (1 : ℝ) * besselRadGrad 2 2 (z - h) ≤ C * shiftedBesselKernel 1 2 z) := by
  refine ⟨⟨2, 1, by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact exists_besselKernel_shift_le ℝ (by norm_num) zero_le_one (by norm_num)
  · exact exists_rpow_mul_besselRadGrad_shift_le_shiftedBesselKernel_of_lt ℝ 1
      zero_lt_one one_lt_two (by norm_num) (by norm_num) zero_le_one (by norm_num)

end HarnackShiftCorollaries

end PaperLib.ProbabilityTheory
