/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.OneDimSlab

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Space Radiative Transport and Infinite-Thickness Slab Limit

Stationary one-dimensional radiative transport on the half-space $[0, \infty) \times [-1, 1]$ with
prescribed incoming data at $x = 0$ ($\mu > 0$) and boundedness at $x \to \infty$ ($\mu < 0$),
together with the infinite-thickness $B \to \infty$ limit of finite specular slabs (`slabMildSol`
from `PaperLib.Analysis.KineticTransport.OneDimSlab`).

## Main declarations

* Half-space mild solution: `halfLineMildSol`, `halfLineMildSol_of_pos`, `halfLineMildSol_of_neg`,
  `halfLineMildSol_zero`, `slabMildSol_eq_halfLineMildSol_of_nonneg`, `halfLineMildSol_zero_left`,
  `halfLineMildSol_const`, `halfLineMildSol_const_mul`, `halfLineMildSol_nonneg`,
  `halfLineMildSol_mono`, `halfLineMildSol_mem_Icc`.
* Regularity & ODE uniqueness: `hasDerivWithinAt_halfLineMildSol`, `hasDerivAt_halfLineMildSol`,
  `halfLineMildSol_char_ode`, `contDiffOn_halfLineMildSol`, `halfLineMildSol_unique`.
* Infinite-thickness $B \to \infty$ convergence & witness: `tendsto_slabMildSol_halfLineMildSol`,
  `tendsto_slabAngleAvg_slabMildSol`, `tendsto_slabFlux_slabMildSol`,
  `halfLineMildSol_sourceFree_witness`.
-/

public section
noncomputable section

namespace KineticTransport

open Filter MeasureTheory Set Topology

/-! ### 1. Half-space mild solution, comparison, regularity, and uniqueness -/

section HalfLineMildSol

/-- Half-space mild solution $\Psi_\infty[\psi_b, h]$ on $[0, \infty) \times [-1, 1]$ with incoming
left-boundary data $\psi_b(\mu)$ for $\mu > 0$, absorbing condition at $\infty$ for $\mu < 0$, and
grazing value $h(x, 0)$ at $\mu = 0$. -/
def halfLineMildSol (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  if 0 < μ then
    ψ_b μ * Real.exp (-x / μ) +
      ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (-(x - s) / μ)
  else if μ < 0 then
    ∫ s in Ioi x, (-1 / μ) * h s μ * Real.exp ((s - x) / μ)
  else
    h x 0

theorem halfLineMildSol_def (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    halfLineMildSol ψ_b h x μ =
      if 0 < μ then
        ψ_b μ * Real.exp (-x / μ) +
          ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (-(x - s) / μ)
      else if μ < 0 then
        ∫ s in Ioi x, (-1 / μ) * h s μ * Real.exp ((s - x) / μ)
      else
        h x 0 := by rw [halfLineMildSol]

/-- Positive-velocity branch ($\mu > 0$) of `halfLineMildSol`. -/
theorem halfLineMildSol_of_pos {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ} (hμ : 0 < μ) :
    halfLineMildSol ψ_b h x μ =
      ψ_b μ * Real.exp (-x / μ) +
        ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (-(x - s) / μ) := by
  rw [halfLineMildSol_def]; simp only [hμ, ↓reduceIte]

/-- Negative-velocity branch ($\mu < 0$) of `halfLineMildSol`. -/
theorem halfLineMildSol_of_neg {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ} (hμ : μ < 0) :
    halfLineMildSol ψ_b h x μ =
      ∫ s in Ioi x, (-1 / μ) * h s μ * Real.exp ((s - x) / μ) := by
  rw [halfLineMildSol_def]; simp only [not_lt.mpr hμ.le, hμ, ↓reduceIte]

/-- Grazing-angle branch ($\mu = 0$) of `halfLineMildSol`. -/
@[simp, grind =]
theorem halfLineMildSol_zero (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x : ℝ) :
    halfLineMildSol ψ_b h x 0 = h x 0 := by rw [halfLineMildSol_def]; simp

/-- For $\mu \ge 0$, `slabMildSol B` coincides identically with `halfLineMildSol` for every `B`. -/
theorem slabMildSol_eq_halfLineMildSol_of_nonneg {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {x μ : ℝ} (hμ : 0 ≤ μ) :
    slabMildSol B ψ_b h x μ = halfLineMildSol ψ_b h x μ := by
  rcases hμ.eq_or_lt with rfl | hpos
  · simp
  · rw [slabMildSol_of_pos hpos, halfLineMildSol_of_pos hpos]

/-- Incoming left-boundary trace of `halfLineMildSol`: for $\mu > 0$,
`halfLineMildSol ψ_b h 0 μ = ψ_b μ`. -/
@[simp]
theorem halfLineMildSol_zero_left {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) :
    halfLineMildSol ψ_b h 0 μ = ψ_b μ := by
  rw [← slabMildSol_eq_halfLineMildSol_of_nonneg hμ.le (B := 1), slabMildSol_zero_left hμ]

/-- Scalar homogeneity of `halfLineMildSol`. -/
@[simp]
theorem halfLineMildSol_const_mul (c : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    halfLineMildSol (fun ν ↦ c * ψ_b ν) (fun s ν ↦ c * h s ν) x μ =
      c * halfLineMildSol ψ_b h x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [← slabMildSol_eq_halfLineMildSol_of_nonneg hμ.le (B := 1),
      ← slabMildSol_eq_halfLineMildSol_of_nonneg hμ.le (B := 1), slabMildSol_const_mul]
  · simp
  · rw [halfLineMildSol_of_neg hμ, halfLineMildSol_of_neg hμ, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

@[simp]
theorem halfLineMildSol_neg (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    halfLineMildSol (fun ν ↦ -ψ_b ν) (fun s ν ↦ -h s ν) x μ = -halfLineMildSol ψ_b h x μ := by
  simpa using halfLineMildSol_const_mul (-1) ψ_b h x μ

private theorem tendsto_exp_affine_atTop_of_neg {a c μ : ℝ} (ha : 0 < a) (hμ : μ < 0) :
    Tendsto (fun t ↦ Real.exp ((a * t + c) / μ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t ↦ (a * t + c) * μ⁻¹) atTop atBot :=
    ((tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds).atTop_mul_const_of_neg
      (inv_lt_zero.mpr hμ)
  exact (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ by dsimp; rw [div_eq_mul_inv]

private theorem hasDerivAt_neg_exp_Ioi (x μ s : ℝ) :
    HasDerivAt (fun t ↦ -Real.exp ((t - x) / μ)) ((-1 / μ) * Real.exp ((s - x) / μ)) s := by
  have hd : HasDerivAt (fun t ↦ (t - x) / μ) (1 / μ) s := by
    simpa [one_div] using ((hasDerivAt_id s).sub_const x).div_const μ
  exact hd.exp.neg.congr_deriv (by ring)

private theorem integrableOn_exp_Ioi_of_neg {x μ : ℝ} (hμ : μ < 0) :
    IntegrableOn (fun s ↦ (-1 / μ) * Real.exp ((s - x) / μ)) (Ioi x) volume := by
  have htend : Tendsto (fun t ↦ -Real.exp ((t - x) / μ)) atTop (𝓝 0) := by
    simpa [one_mul, sub_eq_add_neg] using
      (tendsto_exp_affine_atTop_of_neg (a := 1) (c := -x) one_pos hμ).neg
  exact integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hasDerivAt_neg_exp_Ioi x μ s)
    (fun s _ ↦ mul_nonneg (div_nonneg_of_nonpos (by norm_num) hμ.le) (Real.exp_pos _).le) htend

private theorem integral_exp_Ioi_of_neg {x μ : ℝ} (hμ : μ < 0) :
    ∫ s in Ioi x, (-1 / μ) * Real.exp ((s - x) / μ) = 1 := by
  have htend : Tendsto (fun t ↦ -Real.exp ((t - x) / μ)) atTop (𝓝 0) := by
    simpa [one_mul, sub_eq_add_neg] using
      (tendsto_exp_affine_atTop_of_neg (a := 1) (c := -x) one_pos hμ).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hasDerivAt_neg_exp_Ioi x μ s)
    (integrableOn_exp_Ioi_of_neg hμ) htend, sub_self, zero_div, Real.exp_zero]; ring

/-- Equilibrium conservation for `halfLineMildSol`: constant boundary data $c$ and constant source
$c$ produce the constant solution $c$. -/
@[simp]
theorem halfLineMildSol_const (c x μ : ℝ) :
    halfLineMildSol (fun _ ↦ c) (fun _ _ ↦ c) x μ = c := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [← slabMildSol_eq_halfLineMildSol_of_nonneg hμ.le (B := 1), slabMildSol_const]
  · simp
  · rw [halfLineMildSol_of_neg hμ,
      show (fun s ↦ (-1 / μ) * c * Real.exp ((s - x) / μ)) =
        fun s ↦ c * ((-1 / μ) * Real.exp ((s - x) / μ)) by ext; ring,
      integral_const_mul, integral_exp_Ioi_of_neg hμ, mul_one]

@[simp, grind =]
theorem halfLineMildSol_zero_data (x μ : ℝ) :
    halfLineMildSol 0 (fun _ _ ↦ 0) x μ = 0 :=
  halfLineMildSol_const 0 x μ

private theorem integrableOn_halfLine_kernel {x μ : ℝ} {g : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : μ < 0) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici 0)))
    (hg_bdd : ∃ M, ∀ s ≥ 0, |g s| ≤ M) :
    IntegrableOn (fun s ↦ (-1 / μ) * g s * Real.exp ((s - x) / μ)) (Ioi x) volume := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hexp := integrableOn_exp_Ioi_of_neg (x := x) hμ
  refine Integrable.mono' (hexp.const_mul (|M|)) ?_ ?_
  · have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun s hs ↦ hx.trans hs.le
    rw [show (fun s ↦ (-1 / μ) * g s * Real.exp ((s - x) / μ)) =
      fun s ↦ g s * ((-1 / μ) * Real.exp ((s - x) / μ)) by ext; ring]
    exact (hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).mul hexp.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hgb : |g s| ≤ |M| := (hM s (hx.trans hs.le)).trans (le_abs_self M)
    have h1 : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hμ.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (Real.exp_pos _),
      mul_left_comm (|M|), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgb h1) (Real.exp_pos _).le

/-- Nonnegativity of `halfLineMildSol` on `Ici 0` for nonnegative boundary data and source. -/
theorem halfLineMildSol_nonneg {x μ : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : 0 ≤ x) (hψ : ∀ ν > 0, 0 ≤ ψ_b ν) (hh : ∀ s ≥ 0, 0 ≤ h s μ) :
    0 ≤ halfLineMildSol ψ_b h x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [halfLineMildSol_of_pos hμ]
    exact add_nonneg (mul_nonneg (hψ μ hμ) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg hx fun s hs ↦
        mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμ.le) (hh s hs.1)) (Real.exp_pos _).le)
  · simpa using hh x hx
  · rw [halfLineMildSol_of_neg hμ]
    exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (mul_nonneg (div_nonneg_of_nonpos (by norm_num) hμ.le)
        (hh s (hx.trans hs.le))) (Real.exp_pos _).le

/-- Monotonicity (comparison principle) for `halfLineMildSol` on `Ici 0`. -/
theorem halfLineMildSol_mono {x μ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hx : 0 ≤ x) (hψ : ∀ ν > 0, ψ₁ ν ≤ ψ₂ ν)
    (hh₁_meas : AEStronglyMeasurable (fun s ↦ h₁ s μ) (volume.restrict (Ici 0)))
    (hh₂_meas : AEStronglyMeasurable (fun s ↦ h₂ s μ) (volume.restrict (Ici 0)))
    (hh₁_bdd : ∃ M, ∀ s ≥ 0, |h₁ s μ| ≤ M)
    (hh₂_bdd : ∃ M, ∀ s ≥ 0, |h₂ s μ| ≤ M)
    (hh : ∀ s ≥ 0, h₁ s μ ≤ h₂ s μ) :
    halfLineMildSol ψ₁ h₁ x μ ≤ halfLineMildSol ψ₂ h₂ x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [halfLineMildSol_of_pos hμ, halfLineMildSol_of_pos hμ]
    refine add_le_add (mul_le_mul_of_nonneg_right (hψ μ hμ) (Real.exp_pos _).le) ?_
    have hsub : Ioc 0 x ⊆ Ici (0 : ℝ) := fun s hs ↦ hs.1.le
    have hint : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g (volume.restrict (Ici 0)) →
        (∃ M, ∀ s ≥ 0, |g s| ≤ M) →
        IntervalIntegrable (fun s ↦ (1 / μ) * g s * Real.exp (-(x - s) / μ)) volume 0 x := by
      intro g hgm ⟨M, hMb⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := (1 / μ) * |M| * Real.exp (x / μ))) ?_ ?_
      · exact ((continuousOn_const.aestronglyMeasurable measurableSet_Ioc).mul
          (hgm.mono_measure (Measure.restrict_mono hsub le_rfl))).mul
          ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const
            μ)).continuousOn.aestronglyMeasurable measurableSet_Ioc)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hμ),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
            ((hMb s hs.1.le).trans (le_abs_self M)) (one_div_nonneg.mpr hμ.le))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hs.1, hs.2]) hμ.le))
          (Real.exp_pos _).le (mul_nonneg (one_div_nonneg.mpr hμ.le) (abs_nonneg M))
    exact intervalIntegral.integral_mono_on hx (hint hh₁_meas hh₁_bdd) (hint hh₂_meas hh₂_bdd)
      fun s hs ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh s hs.1) (one_div_nonneg.mpr hμ.le)) (Real.exp_pos _).le
  · simpa using hh x hx
  · rw [halfLineMildSol_of_neg hμ, halfLineMildSol_of_neg hμ]
    exact setIntegral_mono_on (integrableOn_halfLine_kernel hx hμ hh₁_meas hh₁_bdd)
      (integrableOn_halfLine_kernel hx hμ hh₂_meas hh₂_bdd) measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh s (hx.trans hs.le))
        (div_nonneg_of_nonpos (by norm_num) hμ.le)) (Real.exp_pos _).le

/-- Two-sided `[a, γ]` box invariance of `halfLineMildSol` on `Ici 0`. -/
theorem halfLineMildSol_mem_Icc {x μ a γ : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : 0 ≤ x) (hψ : ∀ ν > 0, ψ_b ν ∈ Icc a γ)
    (hh_meas : AEStronglyMeasurable (fun s ↦ h s μ) (volume.restrict (Ici 0)))
    (hh : ∀ s ≥ 0, h s μ ∈ Icc a γ) :
    halfLineMildSol ψ_b h x μ ∈ Icc a γ := by
  have hbdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M :=
    ⟨max (|a|) (|γ|), fun s hs ↦ abs_le.mpr
      ⟨by linarith [(hh s hs).1, neg_abs_le a, le_max_left (|a|) (|γ|)],
       (hh s hs).2.trans ((le_abs_self γ).trans (le_max_right _ _))⟩⟩
  exact ⟨by simpa [halfLineMildSol_const] using halfLineMildSol_mono hx (fun ν hν ↦ (hψ ν hν).1)
              aestronglyMeasurable_const hh_meas ⟨|a|, fun _ _ ↦ le_rfl⟩ hbdd
              fun s hs ↦ (hh s hs).1,
         by simpa [halfLineMildSol_const] using halfLineMildSol_mono hx (fun ν hν ↦ (hψ ν hν).2)
              hh_meas aestronglyMeasurable_const hbdd ⟨|γ|, fun _ _ ↦ le_rfl⟩
              fun s hs ↦ (hh s hs).2⟩

private theorem halfLineMildSol_eq_exp_mul_primitive {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hx : 0 ≤ x) (hμ : μ ≠ 0)
    (hh_meas : AEStronglyMeasurable (fun s ↦ h s μ) (volume.restrict (Ici 0)))
    (hh_bdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M) :
    halfLineMildSol ψ_b h x μ =
      Real.exp (-x / μ) *
        ((if 0 < μ then ψ_b μ else ∫ s in Ioi (0 : ℝ), (-1 / μ) * h s μ * Real.exp (s / μ)) +
          ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (s / μ)) := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, halfLineMildSol_of_neg hneg]
    have hint0 : IntegrableOn (fun s ↦ (-1 / μ) * h s μ * Real.exp (s / μ)) (Ioi 0) volume := by
      simpa [sub_zero] using integrableOn_halfLine_kernel le_rfl hneg hh_meas hh_bdd
    have hsplit : (∫ s in Ioi (0 : ℝ), (-1 / μ) * h s μ * Real.exp (s / μ)) =
        (∫ s in (0 : ℝ)..x, (-1 / μ) * h s μ * Real.exp (s / μ)) +
          ∫ s in Ioi x, (-1 / μ) * h s μ * Real.exp (s / μ) :=
      (intervalIntegral.integral_interval_add_Ioi hint0
        (hint0.mono_set (Ioi_subset_Ioi hx))).symm
    have hrew : (∫ s in Ioi x, (-1 / μ) * h s μ * Real.exp ((s - x) / μ)) =
        Real.exp (-x / μ) * ∫ s in Ioi x, (-1 / μ) * h s μ * Real.exp (s / μ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [show (s - x) / μ = -x / μ + s / μ by ring, Real.exp_add]; ring
    have hneg_int : (∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (s / μ)) =
        -∫ s in (0 : ℝ)..x, (-1 / μ) * h s μ * Real.exp (s / μ) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hrew, hneg_int]
    linarith [congrArg (Real.exp (-x / μ) * ·) hsplit]
  · rw [← slabMildSol_eq_halfLineMildSol_of_nonneg hpos.le (B := x + 1),
      slabMildSol_eq_exp_mul_primitive]
    simp only [hpos, ↓reduceIte]

private theorem hasDerivWithinAt_exp_primitive_halfLine {B C μ : ℝ} {g : ℝ → ℝ}
    (hB : 0 ≤ B) (hg : ContinuousOn g (Icc 0 B)) {x : ℝ} (hx : x ∈ Icc 0 B) :
    HasDerivWithinAt
      (fun y ↦ Real.exp (-y / μ) * (C + ∫ s in (0 : ℝ)..y, (1 / μ) * g s * Real.exp (s / μ)))
      ((-1 / μ) * (Real.exp (-x / μ) *
          (C + ∫ s in (0 : ℝ)..x, (1 / μ) * g s * Real.exp (s / μ))) +
        (1 / μ) * g x)
      (Icc 0 B) x := by
  let f : ℝ → ℝ := fun s ↦ (1 / μ) * g s * Real.exp (s / μ)
  have hf_cont : ContinuousOn f (Icc 0 B) :=
    (continuousOn_const.mul hg).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_id.div_const μ))
  have hf_int : IntervalIntegrable f volume 0 x :=
    (hf_cont.mono (uIcc_subset_Icc ⟨le_rfl, hB⟩ hx)).intervalIntegrable
  have : Fact (x ∈ Icc 0 B) := ⟨hx⟩
  have hd_int : HasDerivWithinAt (fun y ↦ C + ∫ s in (0 : ℝ)..y, f s) (f x) (Icc 0 B) x := by
    simpa using (intervalIntegral.integral_hasDerivWithinAt_right hf_int
      (hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hf_cont x hx)).const_add C
  have hd_exp : HasDerivWithinAt (fun y ↦ Real.exp (-y / μ))
      ((-1 / μ) * Real.exp (-x / μ)) (Icc 0 B) x := by
    simpa [neg_div, mul_comm] using (((hasDerivAt_id x).neg.div_const μ).exp).hasDerivWithinAt
  refine (hd_exp.mul hd_int).congr_deriv ?_
  dsimp [f]
  have hexp : Real.exp (-x / μ) * Real.exp (x / μ) = 1 := by
    rw [← Real.exp_add, show -x / μ + x / μ = 0 by ring, Real.exp_zero]
  linear_combination (1 / μ) * g x * hexp

/-- Within-half-line derivative of `x ↦ halfLineMildSol ψ_b h x μ` on `Ici 0` (`μ ≠ 0`). -/
theorem hasDerivWithinAt_halfLineMildSol {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hμ : μ ≠ 0) (hh_cont : ContinuousOn (fun s ↦ h s μ) (Ici 0))
    (hh_bdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M) (hx : x ∈ Ici 0) :
    HasDerivWithinAt (fun y ↦ halfLineMildSol ψ_b h y μ)
      ((-1 / μ) * halfLineMildSol ψ_b h x μ + (1 / μ) * h x μ) (Ici 0) x := by
  let C : ℝ := if 0 < μ then ψ_b μ else ∫ s in Ioi (0 : ℝ), (-1 / μ) * h s μ * Real.exp (s / μ)
  let φ : ℝ → ℝ := fun y ↦ Real.exp (-y / μ) *
    (C + ∫ s in (0 : ℝ)..y, (1 / μ) * h s μ * Real.exp (s / μ))
  have hh_meas : AEStronglyMeasurable (fun s ↦ h s μ) (volume.restrict (Ici 0)) :=
    hh_cont.aestronglyMeasurable measurableSet_Ici
  have hB : 0 ≤ x + 1 := by linarith [hx.out]
  have hd_Icc := hasDerivWithinAt_exp_primitive_halfLine (B := x + 1) (μ := μ) (C := C)
    hB (hh_cont.mono Icc_subset_Ici_self) ⟨hx, by linarith⟩
  have hnhds : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x :=
    mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hd_φ : HasDerivWithinAt φ ((-1 / μ) * φ x + (1 / μ) * h x μ) (Ici 0) x :=
    hd_Icc.mono_of_mem_nhdsWithin hnhds
  have heq : ∀ y ∈ Ici 0, halfLineMildSol ψ_b h y μ = φ y :=
    fun y hy ↦ halfLineMildSol_eq_exp_mul_primitive hy hμ hh_meas hh_bdd
  simpa [← heq x hx] using hd_φ.congr heq (heq x hx)

/-- Two-sided derivative of `x ↦ halfLineMildSol ψ_b h x μ` on `Ioi 0` (`μ ≠ 0`). -/
theorem hasDerivAt_halfLineMildSol {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hμ : μ ≠ 0) (hh_cont : ContinuousOn (fun s ↦ h s μ) (Ici 0))
    (hh_bdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M) (hx : 0 < x) :
    HasDerivAt (fun y ↦ halfLineMildSol ψ_b h y μ)
      ((-1 / μ) * halfLineMildSol ψ_b h x μ + (1 / μ) * h x μ) x :=
  (hasDerivWithinAt_halfLineMildSol hμ hh_cont hh_bdd hx.le).hasDerivAt (Ici_mem_nhds hx)

/-- Characteristic ODE for `halfLineMildSol` on `Ici 0` (`μ ≠ 0`). -/
theorem halfLineMildSol_char_ode {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hμ : μ ≠ 0) (hh_cont : ContinuousOn (fun s ↦ h s μ) (Ici 0))
    (hh_bdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M) (hx : x ∈ Ici 0) :
    μ * derivWithin (fun y ↦ halfLineMildSol ψ_b h y μ) (Ici 0) x +
      halfLineMildSol ψ_b h x μ = h x μ := by
  rw [(hasDerivWithinAt_halfLineMildSol hμ hh_cont hh_bdd hx).derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) x hx)]; field_simp [hμ]; ring

/-- Fiberwise $C^1([0, \infty))$ regularity of `halfLineMildSol` for `μ ≠ 0`. -/
theorem contDiffOn_halfLineMildSol {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {μ : ℝ}
    (hμ : μ ≠ 0) (hh_cont : ContinuousOn (fun s ↦ h s μ) (Ici 0))
    (hh_bdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M) :
    ContDiffOn ℝ 1 (fun x ↦ halfLineMildSol ψ_b h x μ) (Ici 0) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  rw [contDiffOn_one_iff_derivWithin hs]
  have hdiff : DifferentiableOn ℝ (fun x ↦ halfLineMildSol ψ_b h x μ) (Ici 0) :=
    fun x hx ↦ (hasDerivWithinAt_halfLineMildSol hμ hh_cont hh_bdd hx).differentiableWithinAt
  exact ⟨hdiff, ((continuousOn_const.mul hdiff.continuousOn).add
    (continuousOn_const.mul hh_cont)).congr fun x hx ↦
    (hasDerivWithinAt_halfLineMildSol hμ hh_cont hh_bdd hx).derivWithin (hs x hx)⟩

private theorem exp_mul_const_of_homog_ode_halfLine {a b μ : ℝ} {δ : ℝ → ℝ}
    (hab : a ≤ b) (hμ : μ ≠ 0) (hδ : ContDiffOn ℝ 1 δ (Icc a b))
    (hode : ∀ x ∈ Ioo a b, μ * derivWithin δ (Icc a b) x + δ x = 0) :
    Real.exp (b / μ) * δ b = Real.exp (a / μ) * δ a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
    have hw_cont : ContinuousOn (fun x ↦ Real.exp (x / μ) * δ x) (Icc a b) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_id.div_const μ)).mul hδ.continuousOn
    have hw_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ Real.exp (y / μ) * δ y) 0 x := by
      intro x hx
      have hδx : HasDerivAt δ (derivWithin δ (Icc a b) x) x :=
        ((((contDiffOn_one_iff_derivWithin hs).mp hδ).1 x
          (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hexp : HasDerivAt (fun y ↦ Real.exp (y / μ)) ((1 / μ) * Real.exp (x / μ)) x := by
        simpa [one_div, mul_comm] using ((hasDerivAt_id x).div_const μ).exp
      refine (hexp.mul hδx).congr_deriv ?_
      have h0 := hode x hx
      have hlin : derivWithin δ (Icc a b) x = -(δ x / μ) := by
        field_simp [hμ]; linarith
      rw [hlin]; field_simp [hμ]; ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw_cont hw_deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hsub
    linarith

/-- Uniqueness of bounded fiberwise $C^1([0, \infty))$ solutions to the half-space transport
boundary-value problem. -/
theorem halfLineMildSol_unique {ψ_b : ℝ → ℝ} {h ψ : ℝ → ℝ → ℝ}
    (hreg : ∀ μ ≠ 0, ContDiffOn ℝ 1 (fun x ↦ ψ x μ) (Ici 0))
    (hode : ∀ μ ≠ 0, ∀ x ∈ Ici 0,
      μ * derivWithin (fun y ↦ ψ y μ) (Ici 0) x + ψ x μ = h x μ)
    (hzero : ∀ x ≥ 0, ψ x 0 = h x 0) (hleft : ∀ μ > 0, ψ 0 μ = ψ_b μ)
    (hbdd_ψ : ∀ μ < 0, ∃ M, ∀ x ≥ 0, |ψ x μ| ≤ M)
    (hbdd_h : ∀ μ < 0, ∃ M, ∀ x ≥ 0, |h x μ| ≤ M) :
    ∀ x ≥ 0, ∀ μ, ψ x μ = halfLineMildSol ψ_b h x μ := by
  have hs0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hh_cont : ∀ μ ≠ 0, ContinuousOn (fun s ↦ h s μ) (Ici 0) := fun μ hμ ↦
    ((continuousOn_const.mul ((contDiffOn_one_iff_derivWithin hs0).mp (hreg μ hμ)).2).add
      (hreg μ hμ).continuousOn).congr fun y hy ↦ (hode μ hμ y hy).symm
  intro x hx μ
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · let B : ℝ := x + 1
    have hB : 0 < B := by linarith
    have hsub : Icc 0 B ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
    let δ : ℝ → ℝ := fun y ↦ ψ y μ - slabMildSol B ψ_b h y μ
    have hδ_reg : ContDiffOn ℝ 1 δ (Icc 0 B) :=
      ((hreg μ hμ.ne').mono hsub).sub
        (contDiffOn_slabMildSol hB hμ.ne' ((hh_cont μ hμ.ne').mono hsub))
    have h0 : Real.exp (x / μ) * δ x = Real.exp (0 / μ) * δ 0 := by
      refine exp_mul_const_of_homog_ode_halfLine hx hμ.ne'
        (hδ_reg.mono (Icc_subset_Icc_right (by linarith))) fun y hy ↦ ?_
      have hyB : y ∈ Ioo 0 B := ⟨hy.1, hy.2.trans (lt_add_one x)⟩
      have hd1 := (((contDiffOn_one_iff_derivWithin hs0).mp (hreg μ hμ.ne')).1 y
        hy.1.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hy.1)
      have hd2 := hasDerivAt_slabMildSol (ψ_b := ψ_b) hB hμ.ne'
        ((hh_cont μ hμ.ne').mono hsub) hyB
      have hd_sub : derivWithin δ (Icc 0 x) y =
          derivWithin (fun z ↦ ψ z μ) (Ici 0) y -
            derivWithin (fun z ↦ slabMildSol B ψ_b h z μ) (Icc 0 B) y := by
        rw [hd1.hasDerivWithinAt.derivWithin (hs0 y hy.1.le),
          hd2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hB y (Ioo_subset_Icc_self hyB))]
        exact ((hd1.sub hd2).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc (hy.1.trans hy.2) y (Ioo_subset_Icc_self hy))
      rw [hd_sub]; linarith [hode μ hμ.ne' y hy.1.le,
        slabMildSol_char_ode (ψ_b := ψ_b) hB hμ.ne' ((hh_cont μ hμ.ne').mono hsub)
          (Ioo_subset_Icc_self hyB)]
    simp only [δ, hleft μ hμ, slabMildSol_zero_left hμ, sub_self, mul_zero] at h0
    rw [← slabMildSol_eq_halfLineMildSol_of_nonneg hμ.le (B := B)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne')
  · rw [hzero x hx, halfLineMildSol_zero]
  · let δ : ℝ → ℝ := fun y ↦ ψ y μ - halfLineMildSol ψ_b h y μ
    have hδ_reg : ContDiffOn ℝ 1 δ (Ici 0) :=
      (hreg μ hμ.ne).sub (contDiffOn_halfLineMildSol hμ.ne (hh_cont μ hμ.ne) (hbdd_h μ hμ))
    have hδ_const : ∀ R ≥ 0, Real.exp (R / μ) * δ R = δ 0 := fun R hR ↦ by
      have hc := exp_mul_const_of_homog_ode_halfLine hR hμ.ne (hδ_reg.mono Icc_subset_Ici_self)
        fun y hy ↦ ?_
      · simpa using hc
      · have hd1 := (((contDiffOn_one_iff_derivWithin hs0).mp (hreg μ hμ.ne)).1 y
          hy.1.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hy.1)
        have hd2 := hasDerivAt_halfLineMildSol (ψ_b := ψ_b) hμ.ne (hh_cont μ hμ.ne)
          (hbdd_h μ hμ) hy.1
        have hd_sub : derivWithin δ (Icc 0 R) y =
            derivWithin (fun z ↦ ψ z μ) (Ici 0) y -
              derivWithin (fun z ↦ halfLineMildSol ψ_b h z μ) (Ici 0) y := by
          rw [hd1.hasDerivWithinAt.derivWithin (hs0 y hy.1.le),
            hd2.hasDerivWithinAt.derivWithin (hs0 y hy.1.le)]
          exact ((hd1.sub hd2).hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Icc (hy.1.trans hy.2) y (Ioo_subset_Icc_self hy))
        rw [hd_sub]; linarith [hode μ hμ.ne y hy.1.le,
          halfLineMildSol_char_ode (ψ_b := ψ_b) hμ.ne (hh_cont μ hμ.ne) (hbdd_h μ hμ) hy.1.le]
    obtain ⟨M₁, hM₁⟩ := hbdd_ψ μ hμ; obtain ⟨M₂, hM₂⟩ := hbdd_h μ hμ
    have hδ_bdd : ∀ R ≥ 0, |δ R| ≤ |M₁| + |M₂| := fun R hR ↦ by
      have hsol : |halfLineMildSol ψ_b h R μ| ≤ |M₂| := by
        rw [show halfLineMildSol ψ_b h R μ = halfLineMildSol 0 h R μ by
          rw [halfLineMildSol_of_neg hμ, halfLineMildSol_of_neg hμ]]
        exact abs_le.mpr (halfLineMildSol_mem_Icc hR
          (fun _ _ ↦ ⟨neg_nonpos.mpr (abs_nonneg M₂), abs_nonneg M₂⟩)
          ((hh_cont μ hμ.ne).aestronglyMeasurable measurableSet_Ici)
          fun s hs ↦ abs_le.mp ((hM₂ s hs).trans (le_abs_self M₂)))
      exact (abs_sub _ _).trans (add_le_add ((hM₁ R hR).trans (le_abs_self M₁)) hsol)
    have htend0 : Tendsto (fun R ↦ Real.exp (R / μ) * δ R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [one_mul, add_zero] using
        (tendsto_exp_affine_atTop_of_neg (a := 1) (c := 0) one_pos hμ).mul_const (|M₁| + |M₂|))
      filter_upwards [Ici_mem_atTop 0] with R hR
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hδ_bdd R hR) (Real.exp_pos _).le
    have hδ0 : δ 0 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' (by filter_upwards [Ici_mem_atTop 0] with R hR using
        (hδ_const R hR).symm)) htend0
    have hx0 : Real.exp (x / μ) * δ x = 0 := by rw [hδ_const x hx, hδ0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (Real.exp_pos _).ne')

end HalfLineMildSol

/-! ### 2. Infinite-thickness limit `B → ∞` and source-free witness -/

section InfiniteThicknessLimit

private theorem integral_exp_sub_div_halfLine (a b c z μ : ℝ) :
    ∫ s in a..b, c * ((-1 / μ) * Real.exp ((z - s) / μ)) =
      c * (Real.exp ((z - b) / μ) - Real.exp ((z - a) / μ)) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ c * Real.exp ((z - t) / μ))
        (c * ((-1 / μ) * Real.exp ((z - s) / μ))) s := by
    intro s _
    exact ((((hasDerivAt_const s z).sub (hasDerivAt_id s)).div_const μ).exp.const_mul c).congr_deriv
      (by dsimp; ring)
  have hint : IntervalIntegrable (fun s ↦ c * ((-1 / μ) * Real.exp ((z - s) / μ))) volume a b :=
    (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).div_const μ)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Pointwise convergence of `slabMildSol B ψ_b h x μ` to `halfLineMildSol ψ_b h x μ` as
`B → ∞`. -/
theorem tendsto_slabMildSol_halfLineMildSol {x μ : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hx : 0 ≤ x)
    (hh_meas : AEStronglyMeasurable (fun s ↦ h s μ) (volume.restrict (Ici 0)))
    (hh_bdd : ∃ M, ∀ s ≥ 0, |h s μ| ≤ M) (hh_neg_bdd : ∃ M, ∀ s ≥ 0, |h s (-μ)| ≤ M) :
    Tendsto (fun B ↦ slabMildSol B ψ_b h x μ) atTop (𝓝 (halfLineMildSol ψ_b h x μ)) := by
  by_cases hμ0 : 0 ≤ μ
  · simp_rw [slabMildSol_eq_halfLineMildSol_of_nonneg hμ0]; exact tendsto_const_nhds
  · push Not at hμ0; obtain ⟨M₂, hM₂⟩ := hh_neg_bdd
    have ht1 : Tendsto (fun B ↦ ψ_b (-μ) * Real.exp ((2 * B - x) / μ)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using
        (tendsto_exp_affine_atTop_of_neg (a := 2) (c := -x) two_pos hμ0).const_mul (ψ_b (-μ))
    have ht2 : Tendsto
        (fun B ↦ ∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [one_mul, sub_eq_add_neg] using
        (tendsto_exp_affine_atTop_of_neg (a := 1) (c := -x) one_pos hμ0).const_mul (|M₂|))
      filter_upwards [Ici_mem_atTop 0] with B hB
      have h1 : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hμ0.le
      calc
        ‖∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ)‖
          ≤ ∫ s in (0 : ℝ)..B, ‖(-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hB
        _ ≤ ∫ s in (0 : ℝ)..B, |M₂| * ((-1 / μ) * Real.exp ((2 * B - x - s) / μ)) := by
            by_cases hint : IntervalIntegrable
                (fun s ↦ ‖(-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ)‖) volume 0 B
            · refine intervalIntegral.integral_mono_on hB hint
                ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
                  ((continuous_const.sub continuous_id).div_const μ)))).intervalIntegrable 0 B)
                fun s hs ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (Real.exp_pos _),
                mul_left_comm (|M₂|), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((hM₂ s hs.1).trans (le_abs_self M₂)) h1)
                (Real.exp_pos _).le
            · rw [intervalIntegral.integral_undef hint]
              exact intervalIntegral.integral_nonneg hB fun s _ ↦
                mul_nonneg (abs_nonneg M₂) (mul_nonneg h1 (Real.exp_pos _).le)
        _ = |M₂| * (Real.exp ((B - x) / μ) - Real.exp ((2 * B - x) / μ)) := by
            rw [integral_exp_sub_div_halfLine, show (2 * B - x - B) / μ = (B - x) / μ by ring,
              show (2 * B - x - 0) / μ = (2 * B - x) / μ by ring]
        _ ≤ |M₂| * Real.exp ((B - x) / μ) := by
            nlinarith [abs_nonneg M₂, Real.exp_pos ((2 * B - x) / μ)]
    have ht3 : Tendsto (fun B ↦ ∫ s in x..B, (-1 / μ) * h s μ * Real.exp ((s - x) / μ))
        atTop (𝓝 (halfLineMildSol ψ_b h x μ)) := by
      rw [halfLineMildSol_of_neg hμ0]
      exact intervalIntegral_tendsto_integral_Ioi x
        (integrableOn_halfLine_kernel hx hμ0 hh_meas hh_bdd) tendsto_id
    simpa [slabMildSol_of_neg hμ0] using (ht1.add ht2).add ht3

private theorem tendsto_weighted_slabMildSol {x : ℝ} {ψ_b w : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : 0 ≤ x) (hw : ContinuousOn w (Icc (-1) 1))
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_bdd : ∃ M, ∀ μ ∈ Ioc (0 : ℝ) 1, |ψ_b μ| ≤ M)
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Icc (-1) 1))
    (hh_bdd : ∃ M, ∀ s ≥ 0, ∀ μ ∈ Icc (-1 : ℝ) 1, |h s μ| ≤ M) :
    Tendsto (fun B ↦ slabAngleAvg (fun μ ↦ w μ * slabMildSol B ψ_b h x μ))
      atTop (𝓝 (slabAngleAvg (fun μ ↦ w μ * halfLineMildSol ψ_b h x μ))) := by
  obtain ⟨M₁, hM₁⟩ := hψ_bdd; obtain ⟨M₂, hM₂⟩ := hh_bdd
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  set M : ℝ := max (|M₁|) (|M₂|); simp_rw [slabAngleAvg_eq_setIntegral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |Mw| * M) ?_ ?_
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
  · filter_upwards [Ici_mem_atTop x] with B hBx
    have hhB : AEStronglyMeasurable (Function.uncurry h)
        ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1))) := by
      rw [Measure.prod_restrict]
      exact (hh_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_Icc)
    exact ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (aestronglyMeasurable_slabMildSol ⟨hx, hBx⟩ hψ_meas hhB)
  · filter_upwards [Ici_mem_atTop x] with B hBx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMw μ ⟨hμ.1.le, hμ.2.le⟩).trans (le_abs_self Mw))
      (abs_slabMildSol_le ⟨hx, hBx⟩ hμ (le_max_of_le_left (abs_nonneg M₁))
        (fun ν hν ↦ (hM₁ ν hν).trans ((le_abs_self M₁).trans (le_max_left _ _)))
        ((hh_cont.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
          fun s (hs : s ∈ Icc 0 B) ↦ ⟨hs.1, ⟨hμ.1.le, hμ.2.le⟩⟩).intervalIntegrable_of_Icc
          (hx.trans hBx))
        ((hh_cont.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
          fun s (hs : s ∈ Icc 0 B) ↦
            ⟨hs.1, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩).intervalIntegrable_of_Icc
          (hx.trans hBx))
        fun s hs ↦ ⟨(hM₂ s hs.1 μ ⟨hμ.1.le, hμ.2.le⟩).trans
            ((le_abs_self M₂).trans (le_max_right _ _)),
          (hM₂ s hs.1 (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩).trans
            ((le_abs_self M₂).trans (le_max_right _ _))⟩)
      (abs_nonneg _) (abs_nonneg Mw)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
    exact (tendsto_slabMildSol_halfLineMildSol hx
      ((hh_cont.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun s hs ↦ ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩).aestronglyMeasurable measurableSet_Ici)
      ⟨M₂, fun s hs ↦ hM₂ s hs μ ⟨hμ.1.le, hμ.2.le⟩⟩
      ⟨M₂, fun s hs ↦ hM₂ s hs (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩).const_mul (w μ)

/-- Dominated-convergence limit of `slabAngleAvg (slabMildSol B ψ_b h x)` to
`slabAngleAvg (halfLineMildSol ψ_b h x)` as `B → ∞`. -/
theorem tendsto_slabAngleAvg_slabMildSol {x : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hx : 0 ≤ x)
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_bdd : ∃ M, ∀ μ ∈ Ioc (0 : ℝ) 1, |ψ_b μ| ≤ M)
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Icc (-1) 1))
    (hh_bdd : ∃ M, ∀ s ≥ 0, ∀ μ ∈ Icc (-1 : ℝ) 1, |h s μ| ≤ M) :
    Tendsto (fun B ↦ slabAngleAvg (slabMildSol B ψ_b h x))
      atTop (𝓝 (slabAngleAvg (halfLineMildSol ψ_b h x))) := by
  simpa using tendsto_weighted_slabMildSol hx continuousOn_const hψ_meas hψ_bdd hh_cont hh_bdd
    (w := fun _ ↦ 1)

/-- Dominated-convergence limit of `slabFlux (slabMildSol B ψ_b h x)` to
`slabFlux (halfLineMildSol ψ_b h x)` as `B → ∞`. -/
theorem tendsto_slabFlux_slabMildSol {x : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hx : 0 ≤ x)
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_bdd : ∃ M, ∀ μ ∈ Ioc (0 : ℝ) 1, |ψ_b μ| ≤ M)
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Icc (-1) 1))
    (hh_bdd : ∃ M, ∀ s ≥ 0, ∀ μ ∈ Icc (-1 : ℝ) 1, |h s μ| ≤ M) :
    Tendsto (fun B ↦ slabFlux (slabMildSol B ψ_b h x))
      atTop (𝓝 (slabFlux (halfLineMildSol ψ_b h x))) := by
  simpa [slabFlux_def, ← slabAngleAvg_def] using
    tendsto_weighted_slabMildSol hx continuousOn_id hψ_meas hψ_bdd hh_cont hh_bdd

/-- Concrete half-space propagation witness: for incoming data $\psi_b = 1$ and $h = 0$ at any
$x \ge 0$, outgoing rays ($\mu < 0$) vanish identically on the half-line while incoming rays
($\mu > 0$) decay exponentially as $e^{-x/\mu} > 0$. -/
theorem halfLineMildSol_sourceFree_witness {x : ℝ} (hx : 0 ≤ x) :
    0 < halfLineMildSol (fun _ ↦ 1) (fun _ _ ↦ 0) x 1 ∧
      halfLineMildSol (fun _ ↦ 1) (fun _ _ ↦ 0) x (-1) = 0 ∧
      Tendsto (fun B ↦ slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) x (-1)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [halfLineMildSol_of_pos one_pos]; simp [Real.exp_pos]
  · have hneg : (-1 : ℝ) < 0 := by norm_num
    rw [halfLineMildSol_of_neg hneg]; simp
  · have hneg : (-1 : ℝ) < 0 := by norm_num
    have h0 : halfLineMildSol (fun _ ↦ 1) (fun _ _ ↦ 0) x (-1) = 0 := by
      rw [halfLineMildSol_of_neg hneg]; simp
    simpa only [h0] using tendsto_slabMildSol_halfLineMildSol (μ := -1) (ψ_b := fun _ ↦ 1)
      (h := fun _ _ ↦ 0) hx aestronglyMeasurable_zero ⟨0, fun _ _ ↦ by norm_num⟩
      ⟨0, fun _ _ ↦ by norm_num⟩

end InfiniteThicknessLimit

end KineticTransport

end
end
