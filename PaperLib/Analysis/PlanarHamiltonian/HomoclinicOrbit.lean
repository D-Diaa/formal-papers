/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import PaperLib.Analysis.PlanarHamiltonian.Heteroclinic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Homoclinic-Like Zero-Energy Orbits and Planar Heteroclinic Separatrices

Complete separatrix theory for the planar Hamiltonian ODE
$$w''(t) + \mu w(t) = \varepsilon w(t)|w(t)|^{q - 1}, \qquad q > 0,\; q \neq 1,$$
covering both:

1. **Zero-energy homoclinic-like orbits** in the sublinear focusing regime
   (`ε = 1`, `μ > 0`, `0 < q < 1`): explicit global `C²` nonnegative and sign-changing
   profiles `ODE.homoclinicSol` and `ODE.homoclinicAltSol`, exact period and zero-set
   characterization, Euclidean specialization (`μ = 4 / (1 - q) ^ 2`), maximal-lobe and
   `T₀`-periodic shift uniqueness, mode-`k` specialization, and dead-zone nonuniqueness for
   all periods `T > T₀`.
2. **Heteroclinic separatrices** in both saddle regimes (`ε = 1`, `μ > 0`, `1 < q` and
   `ε = -1`, `μ < 0`, `0 < q < 1`): global `C²` solutions `ODE.planarHeteroclinicSol`
   connecting `(-c, 0)` to `(c, 0)`, exact orbit equations at `E = U(c) = γ²`, asymptotic
   limits as `t → ±∞`, and unconditional phase-shift uniqueness.

## Main declarations

- **Homoclinic-like orbits (`ε = 1, μ > 0, 0 < q < 1`)**:
  `ODE.homoclinicAngularFreq`, `ODE.homoclinicPeriod`, `ODE.homoclinicSol`,
  `ODE.homoclinicAltSol`, `ODE.IsHomoclinicOrbitPoint`,
  `ODE.isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero`, `ODE.homoclinicSol_eq_zero_iff`,
  `ODE.homoclinicSol_periodic`, `ODE.homoclinicSol_least_period`, `ODE.hasDerivAt_homoclinicSol`,
  `ODE.hasDerivAt_deriv_homoclinicSol`, `ODE.isAngularODESol_homoclinicSol`,
  `ODE.isHomoclinicOrbitPoint_homoclinicSol`, `ODE.homoclinicSol_euclidean`,
  `ODE.isAngularODESol_homoclinicAltSol`, `ODE.homoclinicAltSol_periodic`,
  `ODE.homoclinicAltSol_least_period`, `ODE.homoclinicAltSol_sign_changing`,
  `ODE.homoclinicSol_unique_on_pos_lobe`, `ODE.homoclinicSol_unique_on_neg_lobe`,
  `ODE.exists_pos_lobe_of_zero_energy_periodic`, `ODE.homoclinicSol_unique_shift_of_periodic`,
  `ODE.homoclinicSol_mode_unique_shift`, `ODE.exists_deadZone_periodic_isAngularODESol`.
- **Heteroclinic separatrices (`ε = 1, μ > 0, 1 < q` and `ε = -1, μ < 0, 0 < q < 1`)**:
  `ODE.planarHeteroclinicSol`, `ODE.isAngularODESol_planarHeteroclinicSol_pos_one`,
  `ODE.planarHeteroclinicSol_mem_Ioo_pos_one`, `ODE.deriv_planarHeteroclinicSol_pos_of_pos_one`,
  `ODE.tendsto_planarHeteroclinicSol_atTop_pos_one`,
  `ODE.tendsto_planarHeteroclinicSol_atBot_pos_one`,
  `ODE.tendsto_deriv_planarHeteroclinicSol_atTop_pos_one`,
  `ODE.tendsto_deriv_planarHeteroclinicSol_atBot_pos_one`,
  `ODE.planarEnergyE_planarHeteroclinicSol_pos_one`, `ODE.sq_deriv_planarHeteroclinicSol_pos_one`,
  `ODE.planarHeteroclinicSol_unique_shift_pos_one`, and the corresponding `_neg_one` suite.
- **Witness**: `ODE.homoclinic_and_heteroclinic_witnesses`.
-/

@[expose] public section

namespace ODE

open Filter Set Topology

/-! ### 1. Zero-Energy Homoclinic-Like Parameters, Curve, and Profiles -/

/-- Angular frequency `ω = (1 - q) * √μ / 2` of the zero-energy homoclinic-like orbit. -/
noncomputable def homoclinicAngularFreq (μ q : ℝ) : ℝ := (1 - q) * Real.sqrt μ / 2
theorem homoclinicAngularFreq_def (μ : ℝ) :
    homoclinicAngularFreq μ = fun q ↦ (1 - q) * Real.sqrt μ / 2 := rfl
@[simp, grind =] theorem homoclinicAngularFreq_apply (μ q : ℝ) :
    homoclinicAngularFreq μ q = (1 - q) * Real.sqrt μ / 2 := rfl

/-- Fundamental period `T₀ = 2 * π / ((1 - q) * √μ)` of the nonnegative zero-energy orbit. -/
noncomputable def homoclinicPeriod (μ q : ℝ) : ℝ := 2 * Real.pi / ((1 - q) * Real.sqrt μ)
theorem homoclinicPeriod_def (μ : ℝ) :
    homoclinicPeriod μ = fun q ↦ 2 * Real.pi / ((1 - q) * Real.sqrt μ) := rfl
@[simp, grind =] theorem homoclinicPeriod_apply (μ q : ℝ) :
    homoclinicPeriod μ q = 2 * Real.pi / ((1 - q) * Real.sqrt μ) := rfl

/-- Explicit nonnegative global `C²` zero-energy solution
`w₀(t) = planarZeroIntercept μ q * |sin (ω t)| ^ (2 / (1 - q))`. -/
noncomputable def homoclinicSol (μ q t : ℝ) : ℝ :=
  planarZeroIntercept μ q * |Real.sin (homoclinicAngularFreq μ q * t)| ^ (2 / (1 - q))
theorem homoclinicSol_def (μ q : ℝ) :
    homoclinicSol μ q = fun t ↦ planarZeroIntercept μ q *
      |Real.sin (homoclinicAngularFreq μ q * t)| ^ (2 / (1 - q)) := rfl
@[simp, grind =] theorem homoclinicSol_apply (μ q t : ℝ) :
    homoclinicSol μ q t = planarZeroIntercept μ q *
      |Real.sin (homoclinicAngularFreq μ q * t)| ^ (2 / (1 - q)) := rfl

/-- Explicit sign-changing global `C²` zero-energy solution
`w_alt(t) = planarZeroIntercept μ q * signedPow (2 / (1 - q)) (sin (ω t))`. -/
noncomputable def homoclinicAltSol (μ q t : ℝ) : ℝ :=
  planarZeroIntercept μ q * signedPow (2 / (1 - q)) (Real.sin (homoclinicAngularFreq μ q * t))
theorem homoclinicAltSol_def (μ q : ℝ) :
    homoclinicAltSol μ q = fun t ↦ planarZeroIntercept μ q *
      signedPow (2 / (1 - q)) (Real.sin (homoclinicAngularFreq μ q * t)) := rfl
@[simp, grind =] theorem homoclinicAltSol_apply (μ q t : ℝ) :
    homoclinicAltSol μ q t = planarZeroIntercept μ q *
      signedPow (2 / (1 - q)) (Real.sin (homoclinicAngularFreq μ q * t)) := rfl

/-- Phase-plane zero-energy homoclinic curve `y ^ 2 + μ * x ^ 2 = 2 / (q + 1) * |x| ^ (q + 1)`. -/
def IsHomoclinicOrbitPoint (μ q x y : ℝ) : Prop :=
  y ^ 2 + μ * x ^ 2 = 2 / (q + 1) * |x| ^ (q + 1)
theorem isHomoclinicOrbitPoint_def (μ q x y : ℝ) :
    IsHomoclinicOrbitPoint μ q x y = (y ^ 2 + μ * x ^ 2 = 2 / (q + 1) * |x| ^ (q + 1)) := rfl
@[simp, grind =] theorem isHomoclinicOrbitPoint_iff (μ q x y : ℝ) :
    IsHomoclinicOrbitPoint μ q x y ↔ y ^ 2 + μ * x ^ 2 = 2 / (q + 1) * |x| ^ (q + 1) := Iff.rfl

theorem homoclinicAngularFreq_pos {μ q : ℝ} (hμ : 0 < μ) (hq : q < 1) :
    0 < homoclinicAngularFreq μ q := by
  rw [homoclinicAngularFreq_apply]
  exact div_pos (mul_pos (sub_pos.mpr hq) (Real.sqrt_pos.mpr hμ)) (by norm_num)
theorem homoclinicPeriod_pos {μ q : ℝ} (hμ : 0 < μ) (hq : q < 1) :
    0 < homoclinicPeriod μ q := by
  rw [homoclinicPeriod_apply]
  exact div_pos (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (sub_pos.mpr hq) (Real.sqrt_pos.mpr hμ))
theorem homoclinicPeriod_eq_pi_div (μ q : ℝ) :
    homoclinicPeriod μ q = Real.pi / homoclinicAngularFreq μ q := by
  rw [homoclinicPeriod_apply, homoclinicAngularFreq_apply, div_div_eq_mul_div, mul_comm Real.pi 2]
theorem homoclinicAngularFreq_mul_period {μ q : ℝ} (hμ : 0 < μ) (hq : q < 1) :
    homoclinicAngularFreq μ q * homoclinicPeriod μ q = Real.pi := by
  rw [homoclinicPeriod_eq_pi_div, mul_div_cancel₀ _ (homoclinicAngularFreq_pos hμ hq).ne']

theorem isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero (μ q x y : ℝ) :
    IsHomoclinicOrbitPoint μ q x y ↔ planarEnergyE μ 1 q x y = 0 := by
  rw [isHomoclinicOrbitPoint_iff, planarEnergyE_apply, planarPotentialU_apply]
  constructor <;> intro h <;> linarith
theorem isHomoclinicOrbitPoint_neg_left (μ q x y : ℝ) :
    IsHomoclinicOrbitPoint μ q (-x) y ↔ IsHomoclinicOrbitPoint μ q x y := by simp [abs_neg]
theorem isHomoclinicOrbitPoint_neg_right (μ q x y : ℝ) :
    IsHomoclinicOrbitPoint μ q x (-y) ↔ IsHomoclinicOrbitPoint μ q x y := by simp
theorem isHomoclinicOrbitPoint_zero {μ q : ℝ} (hq : q ≠ -1) : IsHomoclinicOrbitPoint μ q 0 0 := by
  rw [isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero, planarEnergyE_zero_left hq]; norm_num
theorem isHomoclinicOrbitPoint_planarZeroIntercept {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q ≠ 1) : IsHomoclinicOrbitPoint μ q (planarZeroIntercept μ q) 0 := by
  rw [isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero, planarEnergyE_zero_right,
    planarPotentialU_pos_one_eq_zero_iff_of_mu_pos hμ hq0 hq1]
  exact Or.inr (Or.inl rfl)
theorem IsHomoclinicOrbitPoint.sq_y_eq {μ q x y : ℝ} (h : IsHomoclinicOrbitPoint μ q x y) :
    y ^ 2 = -planarPotentialU μ 1 q x := by
  rw [isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero, planarEnergyE_apply] at h; linarith

/-- Every point on the zero-energy homoclinic curve lies in the strip `|x| ≤ x_*`. -/
theorem IsHomoclinicOrbitPoint.abs_x_le {μ q x y : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    (h : IsHomoclinicOrbitPoint μ q x y) : |x| ≤ planarZeroIntercept μ q := by
  by_contra hgt; push Not at hgt
  have hxstar : 0 < planarZeroIntercept μ q := planarZeroIntercept_pos hμ.ne' hq0
  have hxpos : 0 < |x| := hxstar.trans hgt
  have hpow : |x| ^ (q - 1) < (q + 1) * μ / 2 := by
    have h1 := Real.rpow_lt_rpow_of_neg hxstar hgt (sub_neg.mpr hq1)
    rwa [planarZeroIntercept_rpow_sub_one μ hq0 hq1.ne, abs_of_pos hμ] at h1
  have hdiv : 2 / (q + 1) * |x| ^ (q - 1) < μ := by
    have hmul := (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hpow
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
  have hxpow : |x| ^ (q + 1) = x ^ 2 * |x| ^ (q - 1) := by
    rw [show q + 1 = (2 : ℝ) + (q - 1) by ring, Real.rpow_add hxpos,
      show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]
  have hUpos : 0 < planarPotentialU μ 1 q x := by
    rw [planarPotentialU_apply, hxpow,
      show μ * x ^ 2 - 2 * 1 / (q + 1) * (x ^ 2 * |x| ^ (q - 1)) =
        |x| ^ 2 * (μ - 2 / (q + 1) * |x| ^ (q - 1)) by rw [sq_abs]; ring]
    exact mul_pos (sq_pos_of_pos hxpos) (sub_pos.mpr hdiv)
  nlinarith [h.sq_y_eq, sq_nonneg y]

/-! ### 2. Basic Properties and Periodicity of `homoclinicSol` -/

theorem homoclinicSol_nonneg {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (t : ℝ) :
    0 ≤ homoclinicSol μ q t := by
  rw [homoclinicSol_apply]
  exact mul_nonneg (planarZeroIntercept_pos hμ.ne' hq0).le (Real.rpow_nonneg (abs_nonneg _) _)
theorem homoclinicSol_zero {μ q : ℝ} (hq : q < 1) : homoclinicSol μ q 0 = 0 := by
  rw [homoclinicSol_apply, mul_zero, Real.sin_zero, abs_zero,
    Real.zero_rpow (div_pos (by norm_num) (sub_pos.mpr hq)).ne', mul_zero]
theorem homoclinicSol_even (μ q t : ℝ) : homoclinicSol μ q (-t) = homoclinicSol μ q t := by
  rw [homoclinicSol_apply, homoclinicSol_apply, mul_neg, Real.sin_neg, abs_neg]

private lemma sin_mul_freq_eq_zero_iff {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) (t : ℝ) :
    Real.sin (homoclinicAngularFreq μ q * t) = 0 ↔ ∃ n : ℤ, t = n * homoclinicPeriod μ q := by
  have hω : 0 < homoclinicAngularFreq μ q := homoclinicAngularFreq_pos hμ hq1
  rw [Real.sin_eq_zero_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, mul_left_cancel₀ hω.ne' ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · have hmul : homoclinicAngularFreq μ q * t =
        n * (homoclinicAngularFreq μ q * homoclinicPeriod μ q) := by
      rw [homoclinicAngularFreq_mul_period hμ hq1]; exact hn.symm
    linarith
  · rw [hn, ← homoclinicAngularFreq_mul_period hμ hq1]; ring

theorem homoclinicSol_eq_zero_iff {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1) (t : ℝ) :
    homoclinicSol μ q t = 0 ↔ ∃ n : ℤ, t = n * homoclinicPeriod μ q := by
  rw [homoclinicSol_apply, mul_eq_zero, or_iff_right (planarZeroIntercept_pos hμ.ne' hq0).ne',
    Real.rpow_eq_zero (abs_nonneg _) (div_pos (by norm_num) (sub_pos.mpr hq1)).ne',
    abs_eq_zero, sin_mul_freq_eq_zero_iff hμ hq1]

theorem homoclinicSol_pos_of_mem_Ioo {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    {t : ℝ} (ht : t ∈ Ioo 0 (homoclinicPeriod μ q)) : 0 < homoclinicSol μ q t := by
  have hω : 0 < homoclinicAngularFreq μ q := homoclinicAngularFreq_pos hμ hq1
  have hsin : 0 < Real.sin (homoclinicAngularFreq μ q * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht.1) <| by
      rw [← homoclinicAngularFreq_mul_period hμ hq1]; exact mul_lt_mul_of_pos_left ht.2 hω
  rw [homoclinicSol_apply]
  exact mul_pos (planarZeroIntercept_pos hμ.ne' hq0) (Real.rpow_pos_of_pos (abs_pos.mpr hsin.ne') _)

theorem homoclinicSol_half_period {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) :
    homoclinicSol μ q (homoclinicPeriod μ q / 2) = planarZeroIntercept μ q := by
  rw [homoclinicSol_apply, ← mul_div_assoc, homoclinicAngularFreq_mul_period hμ hq1,
    Real.sin_pi_div_two, abs_one, Real.one_rpow, mul_one]

theorem homoclinicSol_periodic {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) :
    Function.Periodic (homoclinicSol μ q) (homoclinicPeriod μ q) := fun t ↦ by
  rw [homoclinicSol_apply, homoclinicSol_apply, mul_add, homoclinicAngularFreq_mul_period hμ hq1,
    Real.sin_add_pi, abs_neg]

theorem homoclinicSol_least_period {μ q T : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    (hT : 0 < T) (hper : Function.Periodic (homoclinicSol μ q) T) :
    homoclinicPeriod μ q ≤ T := by
  obtain ⟨n, hn⟩ := (homoclinicSol_eq_zero_iff hμ hq0 hq1 T).mp
    (by have := hper 0; rwa [zero_add, homoclinicSol_zero hq1] at this)
  have hT0 : 0 < homoclinicPeriod μ q := homoclinicPeriod_pos hμ hq1
  have hn_pos : (0 : ℤ) < n := by
    by_contra hle; push Not at hle; have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle; nlinarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  rw [hn]; nlinarith

/-! ### 3. Global `C²` Derivatives, ODE Verification, and Euclidean Specialization -/

private lemma planarZeroIntercept_rpow_eq {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q ≠ 1) :
    planarZeroIntercept μ q ^ q = planarZeroIntercept μ q * ((q + 1) * μ / 2) := by
  have hxstar : 0 < planarZeroIntercept μ q := planarZeroIntercept_pos hμ.ne' hq0
  calc planarZeroIntercept μ q ^ q
      = planarZeroIntercept μ q ^ ((1 : ℝ) + (q - 1)) := by ring_nf
    _ = planarZeroIntercept μ q ^ (1 : ℝ) * planarZeroIntercept μ q ^ (q - 1) :=
        Real.rpow_add hxstar 1 (q - 1)
    _ = planarZeroIntercept μ q * ((q + 1) * μ / 2) := by
        rw [Real.rpow_one, planarZeroIntercept_rpow_sub_one μ hq0 hq1, abs_of_pos hμ]

private lemma abs_rpow_mul_sq {p : ℝ} (hp : 0 < p) (u : ℝ) : |u| ^ p * u ^ 2 = |u| ^ (p + 2) := by
  by_cases hu : u = 0
  · subst hu; rw [abs_zero, Real.zero_rpow hp.ne', zero_mul, Real.zero_rpow (by linarith)]
  · calc |u| ^ p * u ^ 2 = |u| ^ p * |u| ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]
      _ = |u| ^ (p + 2) := (Real.rpow_add (abs_pos.mpr hu) p 2).symm

private lemma hasDerivAt_sin_mul_freq (μ q t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (homoclinicAngularFreq μ q * s))
      (Real.cos (homoclinicAngularFreq μ q * t) * homoclinicAngularFreq μ q) t :=
  (Real.hasDerivAt_sin (homoclinicAngularFreq μ q * t)).comp t <| by
    simpa using (hasDerivAt_id t).const_mul (homoclinicAngularFreq μ q)

private lemma hasDerivAt_cos_mul_freq (μ q t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (homoclinicAngularFreq μ q * s))
      (-Real.sin (homoclinicAngularFreq μ q * t) * homoclinicAngularFreq μ q) t :=
  (Real.hasDerivAt_cos (homoclinicAngularFreq μ q * t)).comp t <| by
    simpa using (hasDerivAt_id t).const_mul (homoclinicAngularFreq μ q)

/-- Global derivative formula for `homoclinicSol` everywhere on `ℝ` (including its zeros). -/
theorem hasDerivAt_homoclinicSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    HasDerivAt (homoclinicSol μ q)
      (planarZeroIntercept μ q * Real.sqrt μ *
        signedPow ((1 + q) / (1 - q)) (Real.sin (homoclinicAngularFreq μ q * t)) *
        Real.cos (homoclinicAngularFreq μ q * t)) t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpow := hasDerivAt_abs_rpow_add_one (div_pos (show 0 < 1 + q by linarith) h1q)
    (Real.sin (homoclinicAngularFreq μ q * t))
  rw [show (1 + q) / (1 - q) + 1 = 2 / (1 - q) by field_simp [h1q.ne']; ring] at hpow
  refine ((hpow.comp t (hasDerivAt_sin_mul_freq μ q t)).const_mul
    (planarZeroIntercept μ q)).congr_deriv ?_
  rw [homoclinicAngularFreq_apply]; field_simp [h1q.ne']

theorem deriv_homoclinicSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    deriv (homoclinicSol μ q) t =
      planarZeroIntercept μ q * Real.sqrt μ *
        signedPow ((1 + q) / (1 - q)) (Real.sin (homoclinicAngularFreq μ q * t)) *
        Real.cos (homoclinicAngularFreq μ q * t) :=
  (hasDerivAt_homoclinicSol hμ hq0 hq1 t).deriv

/-- Global second-derivative identity `w₀''(t) = planarForceQ μ 1 q (w₀(t))` everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_homoclinicSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) :
    HasDerivAt (deriv (homoclinicSol μ q)) (planarForceQ μ 1 q (homoclinicSol μ q t)) t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_gt : 1 < (1 + q) / (1 - q) := (one_lt_div h1q).mpr (by linarith)
  have hpm1 : (1 + q) / (1 - q) - 1 = 2 * q / (1 - q) := by field_simp [h1q.ne']; ring
  have hp1 : (1 + q) / (1 - q) + 1 = 2 / (1 - q) := by field_simp [h1q.ne']; ring
  rw [show deriv (homoclinicSol μ q) = fun s ↦ planarZeroIntercept μ q * Real.sqrt μ *
      (signedPow ((1 + q) / (1 - q)) (Real.sin (homoclinicAngularFreq μ q * s)) *
        Real.cos (homoclinicAngularFreq μ q * s)) by
    ext s; rw [deriv_homoclinicSol hμ hq0 hq1 s]; ring]
  have hsp0 := hasDerivAt_signedPow_of_one_lt hp_gt (Real.sin (homoclinicAngularFreq μ q * t))
  rw [hpm1] at hsp0
  refine (((hsp0.comp t (hasDerivAt_sin_mul_freq μ q t)).mul
    (hasDerivAt_cos_mul_freq μ q t)).const_mul (planarZeroIntercept μ q * Real.sqrt μ)).congr_deriv
    ?_
  set u := Real.sin (homoclinicAngularFreq μ q * t)
  set c := Real.cos (homoclinicAngularFreq μ q * t)
  have hcsq : c ^ 2 = 1 - u ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (homoclinicAngularFreq μ q * t)]
  have hmul_sp : u * signedPow ((1 + q) / (1 - q)) u = |u| ^ (2 / (1 - q)) := by
    rw [mul_signedPow_eq_abs_rpow (by linarith : (1 + q) / (1 - q) ≠ -1), hp1]
  have hpow_add : |u| ^ (2 * q / (1 - q)) * u ^ 2 = |u| ^ (2 / (1 - q)) := by
    rw [abs_rpow_mul_sq (div_pos (by linarith) h1q),
      show 2 * q / (1 - q) + 2 = 2 / (1 - q) by field_simp [h1q.ne']; ring]
  have hqpow : signedPow q (homoclinicSol μ q t) =
      planarZeroIntercept μ q * ((q + 1) * μ / 2) * |u| ^ (2 * q / (1 - q)) := by
    rw [signedPow_of_nonneg hq0.ne' (homoclinicSol_nonneg hμ (by linarith) t), homoclinicSol_apply,
      Real.mul_rpow (planarZeroIntercept_pos hμ.ne' (by linarith)).le
        (Real.rpow_nonneg (abs_nonneg u) _),
      planarZeroIntercept_rpow_eq hμ (by linarith) hq1.ne,
      ← Real.rpow_mul (abs_nonneg u), show 2 / (1 - q) * q = 2 * q / (1 - q) by ring]
  rw [planarForceQ_apply, one_mul, hqpow, homoclinicSol_apply]
  have hstep :
      planarZeroIntercept μ q * Real.sqrt μ *
        ((1 + q) / (1 - q) * |u| ^ (2 * q / (1 - q)) * (c * homoclinicAngularFreq μ q) * c +
          signedPow ((1 + q) / (1 - q)) u * (-u * homoclinicAngularFreq μ q)) =
      planarZeroIntercept μ q * (Real.sqrt μ * Real.sqrt μ) *
        ((1 + q) / 2 * (|u| ^ (2 * q / (1 - q)) * c ^ 2) -
          (1 - q) / 2 * (u * signedPow ((1 + q) / (1 - q)) u)) := by
    rw [homoclinicAngularFreq_apply]; field_simp [h1q.ne']; ring
  change planarZeroIntercept μ q * Real.sqrt μ *
      ((1 + q) / (1 - q) * |u| ^ (2 * q / (1 - q)) * (c * homoclinicAngularFreq μ q) * c +
        signedPow ((1 + q) / (1 - q)) u * (-u * homoclinicAngularFreq μ q)) = _
  rw [hstep, Real.mul_self_sqrt hμ.le, hcsq,
    show |u| ^ (2 * q / (1 - q)) * (1 - u ^ 2) =
      |u| ^ (2 * q / (1 - q)) - |u| ^ (2 * q / (1 - q)) * u ^ 2 by ring,
    hpow_add, hmul_sp]; ring

/-- `homoclinicSol μ q` is a global classical `C²` solution of `w'' + μ w = w |w|^{q - 1}`. -/
theorem isAngularODESol_homoclinicSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    IsAngularODESol μ 1 q (homoclinicSol μ q) := fun t ↦
  ⟨(hasDerivAt_homoclinicSol hμ hq0 hq1 t).congr_deriv (deriv_homoclinicSol hμ hq0 hq1 t).symm,
    hasDerivAt_deriv_homoclinicSol hμ hq0 hq1 t⟩

theorem planarEnergyE_homoclinicSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    planarEnergyE μ 1 q (homoclinicSol μ q t) (deriv (homoclinicSol μ q) t) = 0 := by
  rw [planarEnergyE_eq_const_of_isPlanarSystemSol hq0
      (isAngularODESol_homoclinicSol hμ hq0 hq1).isPlanarSystemSol t 0,
    homoclinicSol_zero hq1, deriv_homoclinicSol hμ hq0 hq1 0, mul_zero, Real.sin_zero,
    signedPow_zero, mul_zero, zero_mul, planarEnergyE_zero_left (by linarith)]; norm_num

theorem isHomoclinicOrbitPoint_homoclinicSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) :
    IsHomoclinicOrbitPoint μ q (homoclinicSol μ q t) (deriv (homoclinicSol μ q) t) :=
  (isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero μ q _ _).mpr
    (planarEnergyE_homoclinicSol hμ hq0 hq1 t)

private lemma sqrt_euclidean_eq {μ q : ℝ} (hq1 : q < 1) (hμ : μ = 4 / (1 - q) ^ 2) :
    Real.sqrt μ = 2 / (1 - q) := by
  rw [hμ, show (4 : ℝ) / (1 - q) ^ 2 = (2 / (1 - q)) ^ 2 by rw [div_pow]; norm_num,
    Real.sqrt_sq (div_nonneg (by norm_num) (sub_pos.mpr hq1).le)]

/-- Euclidean specialization (`μ = 4 / (1 - q) ^ 2`): angular frequency equals `1`. -/
theorem homoclinicAngularFreq_euclidean {μ q : ℝ} (hq1 : q < 1) (hμ : μ = 4 / (1 - q) ^ 2) :
    homoclinicAngularFreq μ q = 1 := by
  rw [homoclinicAngularFreq_apply, sqrt_euclidean_eq hq1 hμ]; field_simp [(sub_pos.mpr hq1).ne']
/-- Euclidean specialization (`μ = 4 / (1 - q) ^ 2`): period equals `π`. -/
theorem homoclinicPeriod_euclidean {μ q : ℝ} (hq1 : q < 1) (hμ : μ = 4 / (1 - q) ^ 2) :
    homoclinicPeriod μ q = Real.pi := by
  rw [homoclinicPeriod_eq_pi_div, homoclinicAngularFreq_euclidean hq1 hμ, div_one]
/-- Euclidean specialization (`μ = 4 / (1 - q) ^ 2`):
`homoclinicSol μ q t = planarZeroIntercept μ q * |sin t| ^ √μ`. -/
theorem homoclinicSol_euclidean {μ q : ℝ} (hq1 : q < 1) (hμ : μ = 4 / (1 - q) ^ 2) (t : ℝ) :
    homoclinicSol μ q t = planarZeroIntercept μ q * |Real.sin t| ^ Real.sqrt μ := by
  rw [homoclinicSol_apply, homoclinicAngularFreq_euclidean hq1 hμ, one_mul,
    sqrt_euclidean_eq hq1 hμ]

/-! ### 4. Global `C²` Alternating Zero-Energy Solution `homoclinicAltSol` -/

theorem homoclinicAltSol_zero (μ q : ℝ) : homoclinicAltSol μ q 0 = 0 := by
  rw [homoclinicAltSol_apply, mul_zero, Real.sin_zero, signedPow_zero, mul_zero]
theorem homoclinicAltSol_neg (μ q t : ℝ) :
    homoclinicAltSol μ q (-t) = -homoclinicAltSol μ q t := by
  rw [homoclinicAltSol_apply, homoclinicAltSol_apply, mul_neg, Real.sin_neg, signedPow_neg]; ring
theorem homoclinicAltSol_add_period {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) (t : ℝ) :
    homoclinicAltSol μ q (t + homoclinicPeriod μ q) = -homoclinicAltSol μ q t := by
  rw [homoclinicAltSol_apply, homoclinicAltSol_apply, mul_add,
    homoclinicAngularFreq_mul_period hμ hq1, Real.sin_add_pi, signedPow_neg]; ring
theorem homoclinicAltSol_periodic {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) :
    Function.Periodic (homoclinicAltSol μ q) (2 * homoclinicPeriod μ q) := fun t ↦ by
  calc homoclinicAltSol μ q (t + 2 * homoclinicPeriod μ q)
      = homoclinicAltSol μ q ((t + homoclinicPeriod μ q) + homoclinicPeriod μ q) := by ring_nf
    _ = -homoclinicAltSol μ q (t + homoclinicPeriod μ q) :=
        homoclinicAltSol_add_period hμ hq1 (t + homoclinicPeriod μ q)
    _ = -(-homoclinicAltSol μ q t) := by rw [homoclinicAltSol_add_period hμ hq1 t]
    _ = homoclinicAltSol μ q t := neg_neg _
theorem homoclinicAltSol_eq_zero_iff {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    (t : ℝ) : homoclinicAltSol μ q t = 0 ↔ ∃ n : ℤ, t = n * homoclinicPeriod μ q := by
  rw [homoclinicAltSol_apply, mul_eq_zero, or_iff_right (planarZeroIntercept_pos hμ.ne' hq0).ne',
    signedPow_eq_zero_iff, sin_mul_freq_eq_zero_iff hμ hq1]
theorem homoclinicAltSol_half_period {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) :
    homoclinicAltSol μ q (homoclinicPeriod μ q / 2) = planarZeroIntercept μ q := by
  rw [homoclinicAltSol_apply, ← mul_div_assoc, homoclinicAngularFreq_mul_period hμ hq1,
    Real.sin_pi_div_two, signedPow_one_right, mul_one]

theorem homoclinicAltSol_sign_changing {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1) :
    (∃ t₁, 0 < homoclinicAltSol μ q t₁) ∧ (∃ t₂, homoclinicAltSol μ q t₂ < 0) :=
  ⟨⟨homoclinicPeriod μ q / 2, by
      rw [homoclinicAltSol_half_period hμ hq1]; exact planarZeroIntercept_pos hμ.ne' hq0⟩,
    ⟨-(homoclinicPeriod μ q / 2), by
      rw [homoclinicAltSol_neg, homoclinicAltSol_half_period hμ hq1]
      linarith [planarZeroIntercept_pos hμ.ne' hq0]⟩⟩

theorem homoclinicAltSol_least_period {μ q T : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    (hT : 0 < T) (hper : Function.Periodic (homoclinicAltSol μ q) T) :
    2 * homoclinicPeriod μ q ≤ T := by
  obtain ⟨n, hn⟩ := (homoclinicAltSol_eq_zero_iff hμ hq0 hq1 T).mp
    (by have := hper 0; rwa [zero_add, homoclinicAltSol_zero] at this)
  have hT0 : 0 < homoclinicPeriod μ q := homoclinicPeriod_pos hμ hq1
  have hn_pos : (0 : ℤ) < n := by
    by_contra hle; push Not at hle; have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle; nlinarith
  have hn_ne_one : n ≠ 1 := fun h1 ↦ by
    subst h1; rw [Int.cast_one, one_mul] at hn; subst hn
    have heq := hper (homoclinicPeriod μ q / 2)
    rw [homoclinicAltSol_add_period hμ hq1, homoclinicAltSol_half_period hμ hq1] at heq
    linarith [planarZeroIntercept_pos hμ.ne' hq0]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
  rw [hn]; nlinarith

private lemma signedPow_comp (a b u : ℝ) : signedPow a (signedPow b u) = signedPow (a * b) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [signedPow_of_neg hlt, signedPow_of_neg (neg_lt_zero.mpr (Real.rpow_pos_of_pos
      (neg_pos.mpr hlt) b)), neg_neg, ← Real.rpow_mul (neg_pos.mpr hlt).le, mul_comm b a,
      signedPow_of_neg hlt]
  · simp
  · rw [signedPow_of_pos hgt, signedPow_of_pos (Real.rpow_pos_of_pos hgt b),
      ← Real.rpow_mul hgt.le, mul_comm b a, signedPow_of_pos hgt]

private lemma signedPow_mul_sq (p u : ℝ) : signedPow p u * u ^ 2 = signedPow (p + 2) u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [signedPow_apply, signedPow_apply]
    calc u * |u| ^ (p - 1) * u ^ 2
        = u * (|u| ^ (p - 1) * |u| ^ (2 : ℝ)) := by
            rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]; ring
      _ = u * |u| ^ (p - 1 + 2) := by rw [← Real.rpow_add (abs_pos.mpr hu)]
      _ = u * |u| ^ (p + 2 - 1) := by ring_nf

/-- Global derivative formula for `homoclinicAltSol` everywhere on `ℝ`. -/
theorem hasDerivAt_homoclinicAltSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    HasDerivAt (homoclinicAltSol μ q)
      (planarZeroIntercept μ q * Real.sqrt μ *
        |Real.sin (homoclinicAngularFreq μ q * t)| ^ ((1 + q) / (1 - q)) *
        Real.cos (homoclinicAngularFreq μ q * t)) t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsp := hasDerivAt_signedPow_of_one_lt
    ((one_lt_div h1q).mpr (show 1 - q < 2 by linarith))
    (Real.sin (homoclinicAngularFreq μ q * t))
  rw [show 2 / (1 - q) - 1 = (1 + q) / (1 - q) by field_simp [h1q.ne']; ring] at hsp
  refine ((hsp.comp t (hasDerivAt_sin_mul_freq μ q t)).const_mul
    (planarZeroIntercept μ q)).congr_deriv ?_
  rw [homoclinicAngularFreq_apply]; field_simp [h1q.ne']

theorem deriv_homoclinicAltSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    deriv (homoclinicAltSol μ q) t =
      planarZeroIntercept μ q * Real.sqrt μ *
        |Real.sin (homoclinicAngularFreq μ q * t)| ^ ((1 + q) / (1 - q)) *
        Real.cos (homoclinicAngularFreq μ q * t) :=
  (hasDerivAt_homoclinicAltSol hμ hq0 hq1 t).deriv

/-- Global second-derivative identity for `homoclinicAltSol` everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_homoclinicAltSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) :
    HasDerivAt (deriv (homoclinicAltSol μ q)) (planarForceQ μ 1 q (homoclinicAltSol μ q t)) t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp'1 : 2 * q / (1 - q) + 1 = (1 + q) / (1 - q) := by field_simp [h1q.ne']; ring
  have hp'2 : 2 * q / (1 - q) + 2 = 2 / (1 - q) := by field_simp [h1q.ne']; ring
  rw [show deriv (homoclinicAltSol μ q) = fun s ↦ planarZeroIntercept μ q * Real.sqrt μ *
      (|Real.sin (homoclinicAngularFreq μ q * s)| ^ ((1 + q) / (1 - q)) *
        Real.cos (homoclinicAngularFreq μ q * s)) by
    ext s; rw [deriv_homoclinicAltSol hμ hq0 hq1 s]; ring]
  have habs0 := hasDerivAt_abs_rpow_add_one (div_pos (show 0 < 2 * q by linarith) h1q)
    (Real.sin (homoclinicAngularFreq μ q * t))
  rw [hp'1] at habs0
  refine (((habs0.comp t (hasDerivAt_sin_mul_freq μ q t)).mul
    (hasDerivAt_cos_mul_freq μ q t)).const_mul (planarZeroIntercept μ q * Real.sqrt μ)).congr_deriv
    ?_
  set u := Real.sin (homoclinicAngularFreq μ q * t)
  set c := Real.cos (homoclinicAngularFreq μ q * t)
  have hcsq : c ^ 2 = 1 - u ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (homoclinicAngularFreq μ q * t)]
  have hmul_abs : |u| ^ ((1 + q) / (1 - q)) * u = signedPow (2 / (1 - q)) u := by
    rw [signedPow_apply, show 2 / (1 - q) - 1 = (1 + q) / (1 - q) by field_simp [h1q.ne']; ring]
    ring
  have hsp_sq : signedPow (2 * q / (1 - q)) u * u ^ 2 = signedPow (2 / (1 - q)) u := by
    rw [signedPow_mul_sq, hp'2]
  have hqpow : signedPow q (homoclinicAltSol μ q t) =
      planarZeroIntercept μ q * ((q + 1) * μ / 2) * signedPow (2 * q / (1 - q)) u := by
    rw [homoclinicAltSol_apply, signedPow_mul,
      signedPow_of_pos (planarZeroIntercept_pos hμ.ne' (by linarith)),
      planarZeroIntercept_rpow_eq hμ (by linarith) hq1.ne, signedPow_comp,
      show q * (2 / (1 - q)) = 2 * q / (1 - q) by ring]
  rw [planarForceQ_apply, one_mul, hqpow, homoclinicAltSol_apply]
  have hstep :
      planarZeroIntercept μ q * Real.sqrt μ *
        ((1 + q) / (1 - q) * signedPow (2 * q / (1 - q)) u * (c * homoclinicAngularFreq μ q) * c +
          |u| ^ ((1 + q) / (1 - q)) * (-u * homoclinicAngularFreq μ q)) =
      planarZeroIntercept μ q * (Real.sqrt μ * Real.sqrt μ) *
        ((1 + q) / 2 * (signedPow (2 * q / (1 - q)) u * c ^ 2) -
          (1 - q) / 2 * (|u| ^ ((1 + q) / (1 - q)) * u)) := by
    rw [homoclinicAngularFreq_apply]; field_simp [h1q.ne']; ring
  change planarZeroIntercept μ q * Real.sqrt μ *
      ((1 + q) / (1 - q) * signedPow (2 * q / (1 - q)) u * (c * homoclinicAngularFreq μ q) * c +
        |u| ^ ((1 + q) / (1 - q)) * (-u * homoclinicAngularFreq μ q)) = _
  rw [hstep, Real.mul_self_sqrt hμ.le, hcsq,
    show signedPow (2 * q / (1 - q)) u * (1 - u ^ 2) =
      signedPow (2 * q / (1 - q)) u - signedPow (2 * q / (1 - q)) u * u ^ 2 by ring,
    hsp_sq, hmul_abs]; ring

/-- `homoclinicAltSol μ q` is a global classical `C²` sign-changing solution of the ODE. -/
theorem isAngularODESol_homoclinicAltSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    IsAngularODESol μ 1 q (homoclinicAltSol μ q) := fun t ↦
  ⟨(hasDerivAt_homoclinicAltSol hμ hq0 hq1 t).congr_deriv
      (deriv_homoclinicAltSol hμ hq0 hq1 t).symm,
    hasDerivAt_deriv_homoclinicAltSol hμ hq0 hq1 t⟩

theorem planarEnergyE_homoclinicAltSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) :
    planarEnergyE μ 1 q (homoclinicAltSol μ q t) (deriv (homoclinicAltSol μ q) t) = 0 := by
  rw [planarEnergyE_eq_const_of_isPlanarSystemSol hq0
      (isAngularODESol_homoclinicAltSol hμ hq0 hq1).isPlanarSystemSol t 0,
    homoclinicAltSol_zero, deriv_homoclinicAltSol hμ hq0 hq1 0, mul_zero, Real.sin_zero,
    abs_zero, Real.zero_rpow (div_pos (show 0 < 1 + q by linarith) (sub_pos.mpr hq1)).ne',
    mul_zero, zero_mul, planarEnergyE_zero_left (by linarith)]; norm_num

theorem isHomoclinicOrbitPoint_homoclinicAltSol {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) :
    IsHomoclinicOrbitPoint μ q (homoclinicAltSol μ q t) (deriv (homoclinicAltSol μ q) t) :=
  (isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero μ q _ _).mpr
    (planarEnergyE_homoclinicAltSol hμ hq0 hq1 t)

/-! ### 5. Lobe Uniqueness, Mode-`k` Uniqueness, and Dead-Zone Nonuniqueness -/

private noncomputable def homoclinicPhaseMap (μ q x : ℝ) : ℝ :=
  (homoclinicAngularFreq μ q)⁻¹ * Real.arcsin ((x / planarZeroIntercept μ q) ^ ((1 - q) / 2))

private lemma homoclinicPhaseMap_zero {μ q : ℝ} (hq1 : q < 1) : homoclinicPhaseMap μ q 0 = 0 := by
  rw [homoclinicPhaseMap, zero_div, Real.zero_rpow (by linarith : (1 - q) / 2 ≠ 0),
    Real.arcsin_zero, mul_zero]

private lemma homoclinicPhaseMap_intercept {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) :
    homoclinicPhaseMap μ q (planarZeroIntercept μ q) = homoclinicPeriod μ q / 2 := by
  rw [homoclinicPhaseMap, div_self (planarZeroIntercept_pos hμ.ne' hq0).ne', Real.one_rpow,
    Real.arcsin_one, homoclinicPeriod_eq_pi_div]; ring

private lemma continuousOn_homoclinicPhaseMap {μ q : ℝ} (hq1 : q < 1) :
    ContinuousOn (homoclinicPhaseMap μ q) (Icc 0 (planarZeroIntercept μ q)) :=
  (continuous_const.mul <| Real.continuous_arcsin.comp <|
    (continuous_id.div_const _).rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn

private lemma hasDerivAt_homoclinicPhaseMap {μ q x : ℝ} (hμ : 0 < μ) (hq0 : -1 < q) (hq1 : q < 1)
    (hx : x ∈ Ioo 0 (planarZeroIntercept μ q)) :
    HasDerivAt (homoclinicPhaseMap μ q) (Real.sqrt (-planarPotentialU μ 1 q x))⁻¹ x := by
  set xstar := planarZeroIntercept μ q
  have hxstar : 0 < xstar := planarZeroIntercept_pos hμ.ne' hq0
  have h1q : 0 < 1 - q := sub_pos.mpr hq1; have hqpos : 0 < q + 1 := by linarith
  have hdiv_pos : 0 < x / xstar := div_pos hx.1 hxstar
  set u := (x / xstar) ^ ((1 - q) / 2)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hdiv_pos _
  have hu_lt : u < 1 := Real.rpow_lt_one hdiv_pos.le ((div_lt_one hxstar).mpr hx.2) (by linarith)
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / xstar) (1 / xstar) x := by
    simpa using (hasDerivAt_id x).div_const xstar
  have hd_u := (Real.hasDerivAt_rpow_const (p := (1 - q) / 2) (Or.inl hdiv_pos.ne')).comp x hd_div
  refine (((Real.hasDerivAt_arcsin (by linarith : u ≠ -1) hu_lt.ne).comp x hd_u).const_mul
    (homoclinicAngularFreq μ q)⁻¹).congr_deriv ?_
  have husq : u ^ 2 = x ^ (1 - q) / xstar ^ (1 - q) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_pos.le,
      show (1 - q) / 2 * ((2 : ℕ) : ℝ) = 1 - q by push_cast; ring, Real.div_rpow hx.1.le hxstar.le]
  have hxstar_1q : xstar ^ (1 - q) = 2 / ((q + 1) * μ) := by
    rw [show 1 - q = -(q - 1) by ring, Real.rpow_neg hxstar.le,
      planarZeroIntercept_rpow_sub_one μ hq0 hq1.ne, abs_of_pos hμ, inv_div]
  have hnegU : -planarPotentialU μ 1 q x = (2 / (q + 1) * x ^ (q + 1)) * (1 - u ^ 2) := by
    have h1musq : 1 - u ^ 2 = 1 - (q + 1) * μ / 2 * x ^ (1 - q) := by
      rw [husq, hxstar_1q]; field_simp [hqpos.ne', hμ.ne']
    have hx_add : x ^ (q + 1) * x ^ (1 - q) = x ^ 2 := by
      rw [← Real.rpow_add hx.1, show q + 1 + (1 - q) = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [h1musq, planarPotentialU_apply, abs_of_pos hx.1,
      show 2 / (q + 1) * x ^ (q + 1) * (1 - (q + 1) * μ / 2 * x ^ (1 - q)) =
        2 / (q + 1) * x ^ (q + 1) - μ * (x ^ (q + 1) * x ^ (1 - q)) by
        field_simp [hqpos.ne'], hx_add]
    ring
  have hsqrt_negU : Real.sqrt (-planarPotentialU μ 1 q x) =
      Real.sqrt (2 / (q + 1)) * x ^ ((q + 1) / 2) * Real.sqrt (1 - u ^ 2) := by
    rw [hnegU, Real.sqrt_mul (mul_nonneg (div_nonneg (by norm_num) hqpos.le)
        (Real.rpow_nonneg hx.1.le _)),
      Real.sqrt_mul (div_nonneg (by norm_num) hqpos.le),
      Real.sqrt_eq_rpow (x ^ (q + 1)), ← Real.rpow_mul hx.1.le,
      show (q + 1) * (1 / 2 : ℝ) = (q + 1) / 2 by ring]
  have hsqrt_xstar : Real.sqrt μ * xstar ^ ((1 - q) / 2) = Real.sqrt (2 / (q + 1)) := by
    have hsq : (Real.sqrt μ * xstar ^ ((1 - q) / 2)) ^ 2 = 2 / (q + 1) := by
      rw [mul_pow, Real.sq_sqrt hμ.le, ← Real.rpow_natCast, ← Real.rpow_mul hxstar.le,
        show (1 - q) / 2 * ((2 : ℕ) : ℝ) = 1 - q by push_cast; ring, hxstar_1q]
      field_simp [hqpos.ne', hμ.ne']
    rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg μ) (Real.rpow_nonneg hxstar.le _))]
  have hpow_rewrite : (x / xstar) ^ ((1 - q) / 2 - 1) * (1 / xstar) =
      (x ^ ((q + 1) / 2))⁻¹ * (xstar ^ ((1 - q) / 2))⁻¹ := by
    rw [Real.div_rpow hx.1.le hxstar.le, show (1 - q) / 2 - 1 = -((q + 1) / 2) by ring,
      Real.rpow_neg hx.1.le, Real.rpow_neg hxstar.le, div_eq_mul_inv, mul_assoc, inv_inv, one_div,
      ← Real.rpow_neg hxstar.le, ← Real.rpow_neg_one xstar, ← Real.rpow_add hxstar]
    congr 2; ring
  rw [hsqrt_negU, mul_assoc ((1 - q) / 2), hpow_rewrite, homoclinicAngularFreq_apply, ← hsqrt_xstar]
  have hμs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hxsp : xstar ^ ((1 - q) / 2) ≠ 0 := (Real.rpow_pos_of_pos hxstar _).ne'
  have hxp : x ^ ((q + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx.1 _).ne'
  have hus : Real.sqrt (1 - u ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [hu_pos, hu_lt])).ne'
  field_simp [h1q.ne', hμs, hxsp, hxp, hus]

private lemma deriv_neg_right_of_hasDerivAt_neg {f : ℝ → ℝ} {c d : ℝ} (hfc : f c = 0)
    (hd : HasDerivAt f d c) (hdneg : d < 0) : ∃ δ > 0, ∀ t ∈ Ioc c (c + δ), f t < 0 := by
  have hev := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hd)).2 (d / 2) (by linarith)
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, h⟩
  refine ⟨δ / 2, by linarith, fun t ht ↦ ?_⟩
  have hsl : (f t - f c) / (t - c) < d / 2 := by
    simpa [slope_def_field] using h (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]) (ne_of_gt ht.1)
  have hneg : (f t - f c) / (t - c) < 0 := lt_trans hsl (by linarith)
  rwa [hfc, sub_zero, div_neg_iff, or_iff_right (not_and.mpr fun _ h' ↦ by linarith [ht.1]),
    and_iff_left (sub_pos.mpr ht.1)] at hneg

private lemma pos_of_continuous_ne_zero_of_exists_pos {f : ℝ → ℝ} {a b ξ : ℝ}
    (hf : Continuous f) (hξ : ξ ∈ Ioo a b) (hξpos : 0 < f ξ)
    (hne : ∀ s ∈ Ioo a b, f s ≠ 0) : ∀ s ∈ Ioo a b, 0 < f s := fun s hs ↦ by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hneg
  · exact hne s hs h0
  · rcases le_total s ξ with hsξ | hξs
    · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hsξ hf.continuousOn ⟨hneg.le, hξpos.le⟩
      exact hne r ⟨lt_of_lt_of_le hs.1 hr.1, lt_of_le_of_lt hr.2 hξ.2⟩ hfr
    · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hξs hf.continuousOn ⟨hneg.le, hξpos.le⟩
      exact hne r ⟨lt_of_lt_of_le hξ.1 hr.1, lt_of_le_of_lt hr.2 hs.2⟩ hfr

private lemma const_on_Icc_of_deriv_zero {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Icc a b)) (hderiv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, g x = g y := by
  have hle : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → g u = g v := fun u v hu hv huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
        (hcont.mono (Icc_subset_Icc hu.1 hv.2))
        (fun r hr ↦ hderiv r ⟨lt_of_le_of_lt hu.1 hr.1, lt_of_lt_of_le hr.2 hv.2⟩)
      have := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ.symm; linarith
  intro x hx y hy; rcases le_total x y with h | h
  · exact hle x y hx hy h
  · exact (hle y x hy hx h).symm

private lemma homoclinic_pos_lobe_unique_crit {μ q t₁ t₂ tm : ℝ} {v : ℝ → ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAngularODESol μ 1 q v)
    (hval_zero_d : ∀ s ∈ Ioo t₁ t₂, deriv v s = 0 → v s = planarZeroIntercept μ q)
    (htm_Ioo : tm ∈ Ioo t₁ t₂) (hdtm : deriv v tm = 0) :
    ∀ s ∈ Ioo t₁ t₂, deriv v s = 0 → s = tm := by
  set xstar := planarZeroIntercept μ q
  have hxstar : 0 < xstar := planarZeroIntercept_pos hμ.ne' (by linarith)
  have hQneg : planarForceQ μ 1 q xstar < 0 := by
    rw [planarForceQ_of_pos hxstar, one_mul, planarZeroIntercept_rpow_eq hμ (by linarith) hq1.ne]
    linarith [mul_pos (mul_pos (sub_pos.mpr hq1) hμ) hxstar]
  have hpair : ∀ a b : ℝ, a ∈ Ioo t₁ t₂ → b ∈ Ioo t₁ t₂ → a < b →
      deriv v a = 0 → deriv v b = 0 → False := fun a b ha hb hab hda hdb ↦ by
    have hva := hval_zero_d a ha hda; have hvb := hval_zero_d b hb hdb
    obtain ⟨δ, hδ, hneg_r⟩ := deriv_neg_right_of_hasDerivAt_neg hda
      (hva ▸ hv.hasDerivAt_deriv a) hQneg
    let u₀ := min ((a + b) / 2) (a + δ / 2)
    have hau₀ : a < u₀ := lt_min (by linarith) (by linarith)
    have hu₀b : u₀ < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope v (deriv v) hau₀
      hv.continuous.continuousOn fun r _ ↦ hv.hasDerivAt r
    have hvu₀_lt : v u₀ < xstar := by
      have hslope : (v u₀ - v a) / (u₀ - a) < 0 :=
        hξeq ▸ hneg_r ξ ⟨hξ.1, by linarith [hξ.2, min_le_right ((a + b) / 2) (a + δ / 2)]⟩
      linarith [(div_neg_iff.mp hslope).elim (fun h ↦ by linarith [hau₀, h.2]) (fun h ↦ h.1)]
    obtain ⟨smin, hsmin_mem, hsmin_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hv.continuous.continuousOn
    have hvsmin_lt : v smin < xstar := lt_of_le_of_lt (hsmin_min ⟨hau₀.le, hu₀b.le⟩) hvu₀_lt
    have hsmin_Ioo : smin ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hsmin_mem.1 fun h ↦ by linarith [h ▸ hva],
        lt_of_le_of_ne hsmin_mem.2 fun h ↦ by linarith [h ▸ hvb]⟩
    linarith [hval_zero_d smin ⟨ha.1.trans hsmin_Ioo.1, hsmin_Ioo.2.trans hb.2⟩
      (hsmin_min.isLocalMin (Icc_mem_nhds hsmin_Ioo.1 hsmin_Ioo.2)).deriv_eq_zero]
  intro s hs hds; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair s tm hs htm_Ioo hlt hds hdtm
  · exact hpair tm s htm_Ioo hs hgt hdtm hds

private lemma homoclinicPhaseMap_invert {μ q x a : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hxle : x ≤ planarZeroIntercept μ q) (hsin_nn : 0 ≤ Real.sin a)
    (hphi : homoclinicPhaseMap μ q x = a / homoclinicAngularFreq μ q) :
    x = planarZeroIntercept μ q * |Real.sin a| ^ (2 / (1 - q)) := by
  set xstar := planarZeroIntercept μ q; set ω := homoclinicAngularFreq μ q
  have hxstar : 0 < xstar := planarZeroIntercept_pos hμ.ne' (by linarith)
  have hω : 0 < ω := homoclinicAngularFreq_pos hμ hq1
  have harc : Real.arcsin ((x / xstar) ^ ((1 - q) / 2)) = a := by
    dsimp only [homoclinicPhaseMap] at hphi
    have := congrArg (ω * ·) hphi
    rwa [← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul, mul_div_cancel₀ _ hω.ne'] at this
  have hu_nn : 0 ≤ (x / xstar) ^ ((1 - q) / 2) := Real.rpow_nonneg (div_nonneg hx0 hxstar.le) _
  have hu_le : (x / xstar) ^ ((1 - q) / 2) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hx0 hxstar.le) ((div_le_one hxstar).mpr hxle) (by linarith)
  have hpow := congrArg (· ^ (2 / (1 - q)))
    (show (x / xstar) ^ ((1 - q) / 2) = |Real.sin a| by
      rw [abs_of_nonneg hsin_nn, ← harc, Real.sin_arcsin (by linarith) hu_le])
  rw [← Real.rpow_mul (div_nonneg hx0 hxstar.le),
    show (1 - q) / 2 * (2 / (1 - q)) = 1 by field_simp [(sub_pos.mpr hq1).ne'],
    Real.rpow_one] at hpow
  exact ((div_eq_iff hxstar.ne').mp hpow).trans (mul_comm _ _)

/-- Uniqueness on a single positive excursion lobe: any classical zero-energy solution positive on
`(t₁, t₂)` and vanishing at `t₁, t₂` has exact lobe length `homoclinicPeriod μ q` and coincides on
`[t₁, t₂]` with `homoclinicSol μ q (t - t₁)`. -/
theorem homoclinicSol_unique_on_pos_lobe {μ q t₁ t₂ : ℝ} {v : ℝ → ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAngularODESol μ 1 q v)
    (hE : ∀ t, planarEnergyE μ 1 q (v t) (deriv v t) = 0)
    (hv1 : v t₁ = 0) (hv2 : v t₂ = 0) (ht : t₁ < t₂) (hpos : ∀ t ∈ Ioo t₁ t₂, 0 < v t) :
    t₂ = t₁ + homoclinicPeriod μ q ∧ ∀ t ∈ Icc t₁ t₂, v t = homoclinicSol μ q (t - t₁) := by
  set xstar := planarZeroIntercept μ q; set T0 := homoclinicPeriod μ q
  set ω := homoclinicAngularFreq μ q
  have hxstar : 0 < xstar := planarZeroIntercept_pos hμ.ne' (by linarith)
  have hω : 0 < ω := homoclinicAngularFreq_pos hμ hq1
  have hle_xstar : ∀ t ∈ Icc t₁ t₂, v t ≤ xstar := fun t _ ↦
    (le_abs_self _).trans (((isHomoclinicOrbitPoint_iff_planarEnergyE_eq_zero μ q _ _).mpr
      (hE t)).abs_x_le hμ (by linarith) hq1)
  have hnonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ v t := fun t ht' ↦ by
    rcases eq_or_lt_of_le ht'.1 with rfl | h1
    · rw [hv1]
    · rcases eq_or_lt_of_le ht'.2 with rfl | h2
      · rw [hv2]
      · exact (hpos t ⟨h1, h2⟩).le
  have hval_zero_d : ∀ s ∈ Ioo t₁ t₂, deriv v s = 0 → v s = xstar := fun s hs hds ↦ by
    have hU0 : planarPotentialU μ 1 q (v s) = 0 := by
      have := hE s; rw [planarEnergyE_apply, hds] at this; linarith
    rcases (planarPotentialU_pos_one_eq_zero_iff_of_mu_pos hμ (by linarith) hq1.ne (v s)).mp hU0
      with h0 | hpos' | hneg'
    · linarith [hpos s hs]
    · exact hpos'
    · linarith [hpos s hs]
  obtain ⟨tm, htm_mem, htm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hv.continuous.continuousOn
  have hvtm_pos : 0 < v tm := lt_of_lt_of_le (hpos ((t₁ + t₂) / 2) ⟨by linarith, by linarith⟩)
    (htm_max ⟨by linarith, by linarith⟩)
  have htm_Ioo : tm ∈ Ioo t₁ t₂ :=
    ⟨lt_of_le_of_ne htm_mem.1 fun h ↦ by rw [← h, hv1] at hvtm_pos; exact lt_irrefl 0 hvtm_pos,
      lt_of_le_of_ne htm_mem.2 fun h ↦ by rw [h, hv2] at hvtm_pos; exact lt_irrefl 0 hvtm_pos⟩
  have hdtm : deriv v tm = 0 :=
    (htm_max.isLocalMax (Icc_mem_nhds htm_Ioo.1 htm_Ioo.2)).deriv_eq_zero
  have hvtm : v tm = xstar := hval_zero_d tm htm_Ioo hdtm
  have huniq_zero := homoclinic_pos_lobe_unique_crit hμ hq0 hq1 hv hval_zero_d htm_Ioo hdtm
  have hdv_pos : ∀ s ∈ Ioo t₁ tm, 0 < deriv v s := by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope v (deriv v) htm_Ioo.1
      hv.continuous.continuousOn fun r _ ↦ hv.hasDerivAt r
    refine pos_of_continuous_ne_zero_of_exists_pos hv.continuous_deriv hξ ?_
      fun r hr h0 ↦ by linarith [hr.2, huniq_zero r ⟨hr.1, hr.2.trans htm_Ioo.2⟩ h0]
    rw [hξeq, hvtm, hv1, sub_zero]; exact div_pos hxstar (sub_pos.mpr htm_Ioo.1)
  have hdv_neg : ∀ s ∈ Ioo tm t₂, deriv v s < 0 := by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope v (deriv v) htm_Ioo.2
      hv.continuous.continuousOn fun r _ ↦ hv.hasDerivAt r
    have hneg_pos := pos_of_continuous_ne_zero_of_exists_pos hv.continuous_deriv.neg hξ
      (by change 0 < -deriv v ξ; rw [hξeq, hvtm, hv2, zero_sub, neg_div, neg_neg]
          exact div_pos hxstar (sub_pos.mpr htm_Ioo.2))
      fun r hr h0 ↦ by
        have hd0 : deriv v r = 0 := by simpa using h0
        linarith [hr.1, huniq_zero r ⟨htm_Ioo.1.trans hr.1, hr.2⟩ hd0]
    exact fun s hs ↦ neg_pos.mp (hneg_pos s hs)
  have hv_lt_left : ∀ s ∈ Ioo t₁ tm, v s ∈ Ioo 0 xstar := fun s hs ↦
    ⟨hpos s ⟨hs.1, hs.2.trans htm_Ioo.2⟩, hvtm ▸ (strictMonoOn_of_deriv_pos (convex_Icc t₁ tm)
      hv.continuous.continuousOn fun r hr ↦ by rw [interior_Icc] at hr; exact hdv_pos r hr)
      (Ioo_subset_Icc_self hs) ⟨htm_Ioo.1.le, le_rfl⟩ hs.2⟩
  have hv_lt_right : ∀ s ∈ Ioo tm t₂, v s ∈ Ioo 0 xstar := fun s hs ↦
    ⟨hpos s ⟨htm_Ioo.1.trans hs.1, hs.2⟩, hvtm ▸ (strictAntiOn_of_deriv_neg (convex_Icc tm t₂)
      hv.continuous.continuousOn fun r hr ↦ by rw [interior_Icc] at hr; exact hdv_neg r hr)
      ⟨le_rfl, htm_Ioo.2.le⟩ (Ioo_subset_Icc_self hs) hs.1⟩
  have hphase_left : ∀ s ∈ Icc t₁ tm, homoclinicPhaseMap μ q (v s) = s - t₁ := by
    have hconst := const_on_Icc_of_deriv_zero (a := t₁) (b := tm)
      (g := fun s ↦ homoclinicPhaseMap μ q (v s) - (s - t₁))
      (((continuousOn_homoclinicPhaseMap hq1).comp hv.continuous.continuousOn
        fun s (hs : s ∈ Icc t₁ tm) ↦
          ⟨hnonneg s ⟨hs.1, hs.2.trans htm_Ioo.2.le⟩,
            hle_xstar s ⟨hs.1, hs.2.trans htm_Ioo.2.le⟩⟩).sub
        (continuousOn_id.sub continuousOn_const)) fun s hs ↦ by
        have hsq : deriv v s = Real.sqrt (-planarPotentialU μ 1 q (v s)) := by
          have hE' := hE s; rw [planarEnergyE_apply] at hE'
          rw [show -planarPotentialU μ 1 q (v s) = deriv v s ^ 2 by linarith,
            Real.sqrt_sq (hdv_pos s hs).le]
        refine (((hasDerivAt_homoclinicPhaseMap hμ (by linarith) hq1 (hv_lt_left s hs)).comp s
          (hv.hasDerivAt s)).sub ((hasDerivAt_id s).sub_const t₁)).congr_deriv ?_
        rw [hsq, inv_mul_cancel₀ (by rw [← hsq]; exact (hdv_pos s hs).ne'), sub_self]
    intro s hs; have h := hconst s hs t₁ ⟨le_rfl, htm_Ioo.1.le⟩
    rw [hv1, homoclinicPhaseMap_zero hq1, sub_self, sub_zero] at h; linarith
  have hphase_right : ∀ s ∈ Icc tm t₂, homoclinicPhaseMap μ q (v s) = t₂ - s := by
    have hconst := const_on_Icc_of_deriv_zero (a := tm) (b := t₂)
      (g := fun s ↦ homoclinicPhaseMap μ q (v s) + (s - t₂))
      (((continuousOn_homoclinicPhaseMap hq1).comp hv.continuous.continuousOn
        fun s (hs : s ∈ Icc tm t₂) ↦
          ⟨hnonneg s ⟨htm_Ioo.1.le.trans hs.1, hs.2⟩,
            hle_xstar s ⟨htm_Ioo.1.le.trans hs.1, hs.2⟩⟩).add
        (continuousOn_id.sub continuousOn_const)) fun s hs ↦ by
        have hsq : deriv v s = -Real.sqrt (-planarPotentialU μ 1 q (v s)) := by
          have hE' := hE s; rw [planarEnergyE_apply] at hE'
          have : Real.sqrt (-planarPotentialU μ 1 q (v s)) = -deriv v s := by
            rw [show -planarPotentialU μ 1 q (v s) = (-deriv v s) ^ 2 by linarith,
              Real.sqrt_sq (neg_pos.mpr (hdv_neg s hs)).le]
          linarith
        refine (((hasDerivAt_homoclinicPhaseMap hμ (by linarith) hq1 (hv_lt_right s hs)).comp s
          (hv.hasDerivAt s)).add ((hasDerivAt_id s).sub_const t₂)).congr_deriv ?_
        rw [hsq, mul_neg, inv_mul_cancel₀ (by linarith [hdv_neg s hs]), neg_add_cancel]
    intro s hs; have h := hconst s hs t₂ ⟨htm_Ioo.2.le, le_rfl⟩
    rw [hv2, homoclinicPhaseMap_zero hq1, sub_self, add_zero] at h; linarith
  have ht₂_eq : t₂ = t₁ + T0 := by
    have hL := hphase_left tm ⟨htm_Ioo.1.le, le_rfl⟩
    have hR := hphase_right tm ⟨le_rfl, htm_Ioo.2.le⟩
    rw [hvtm, homoclinicPhaseMap_intercept hμ (by linarith)] at hL hR; linarith
  refine ⟨ht₂_eq, fun s hs ↦ ?_⟩
  rcases le_or_gt s tm with hsl | hsr
  · rw [homoclinicSol_apply]
    exact homoclinicPhaseMap_invert hμ hq0 hq1 (hnonneg s hs) (hle_xstar s hs)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le (by linarith [hs.1])) <| by
        rw [← homoclinicAngularFreq_mul_period hμ hq1]
        exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hω.le)
      (by rw [hphase_left s ⟨hs.1, hsl⟩, mul_div_cancel_left₀ _ hω.ne'])
  · have hsin_eq : Real.sin (ω * (t₂ - s)) = Real.sin (ω * (s - t₁)) := by
      rw [show ω * (t₂ - s) = Real.pi - ω * (s - t₁) by
        rw [ht₂_eq, ← homoclinicAngularFreq_mul_period hμ hq1]; ring, Real.sin_pi_sub]
    rw [homoclinicSol_apply, ← hsin_eq]
    exact homoclinicPhaseMap_invert hμ hq0 hq1 (hnonneg s hs) (hle_xstar s hs)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le (by linarith [hs.2])) <| by
        rw [← homoclinicAngularFreq_mul_period hμ hq1]
        exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hω.le)
      (by rw [hphase_right s ⟨hsr.le, hs.2⟩, mul_div_cancel_left₀ _ hω.ne'])

/-- Uniqueness on a single negative excursion lobe: symmetric counterpart of
`homoclinicSol_unique_on_pos_lobe`. -/
theorem homoclinicSol_unique_on_neg_lobe {μ q t₁ t₂ : ℝ} {v : ℝ → ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAngularODESol μ 1 q v)
    (hE : ∀ t, planarEnergyE μ 1 q (v t) (deriv v t) = 0)
    (hv1 : v t₁ = 0) (hv2 : v t₂ = 0) (ht : t₁ < t₂) (hneg : ∀ t ∈ Ioo t₁ t₂, v t < 0) :
    t₂ = t₁ + homoclinicPeriod μ q ∧ ∀ t ∈ Icc t₁ t₂, v t = -homoclinicSol μ q (t - t₁) := by
  have hneg_d : ∀ t, deriv (fun s ↦ -v s) t = -deriv v t := fun t ↦ (hv.hasDerivAt t).neg.deriv
  obtain ⟨hlen, heq⟩ := homoclinicSol_unique_on_pos_lobe hμ hq0 hq1 hv.neg
    (fun t ↦ by rw [hneg_d t, planarEnergyE_neg_left, planarEnergyE_neg_right]; exact hE t)
    (by simp [hv1]) (by simp [hv2]) ht (fun t ht' ↦ neg_pos.mpr (hneg t ht'))
  exact ⟨hlen, fun t ht' ↦ by linarith [heq t ht']⟩

/-- Any zero-energy `T`-periodic classical solution of `w'' + μ w = w |w|^{q - 1}`
(`μ > 0, 0 < q < 1`) that vanishes at `z` and is strictly positive at `s` admits a maximal
positive excursion lobe `(a, b)` containing `s` of exact length `b = a + homoclinicPeriod μ q`
with `b ≤ a + T` and `w = homoclinicSol μ q (· - a)` on `[a, b]`. -/
theorem exists_pos_lobe_of_zero_energy_periodic {μ q T : ℝ} {w : ℝ → ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hw : IsAngularODESol μ 1 q w)
    (hE : ∀ t, planarEnergyE μ 1 q (w t) (deriv w t) = 0)
    (hT : 0 < T) (hper : Function.Periodic w T) {z s : ℝ} (hz : w z = 0) (hs : 0 < w s) :
    ∃ a b : ℝ, a < s ∧ s < b ∧ b = a + homoclinicPeriod μ q ∧
      w a = 0 ∧ w b = 0 ∧ (∀ t ∈ Ioo a b, 0 < w t) ∧ b ≤ a + T ∧
      ∀ t ∈ Icc a b, w t = homoclinicSol μ q (t - a) := by
  let SL : Set ℝ := {u : ℝ | u < s ∧ w u = 0}; let SR : Set ℝ := {u : ℝ | s < u ∧ w u = 0}
  have hSL_ne : SL.Nonempty := ⟨z + ((⌊(s - z) / T⌋ - 1 : ℤ) : ℝ) * T,
    by linarith [(lt_div_iff₀ hT).mp (show ((⌊(s - z) / T⌋ - 1 : ℤ) : ℝ) < (s - z) / T by
      push_cast; linarith [Int.floor_le ((s - z) / T)])],
    by simpa [hz] using hper.int_mul (⌊(s - z) / T⌋ - 1) z⟩
  have hSR_ne : SR.Nonempty := ⟨z + ((⌊(s - z) / T⌋ + 1 : ℤ) : ℝ) * T,
    by linarith [(div_lt_iff₀ hT).mp (show (s - z) / T < ((⌊(s - z) / T⌋ + 1 : ℤ) : ℝ) by
      push_cast; exact Int.lt_floor_add_one _)],
    by simpa [hz] using hper.int_mul (⌊(s - z) / T⌋ + 1) z⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hw.continuous) s hs
  have hSL_bd : BddAbove SL := ⟨s, fun _ hu ↦ hu.1.le⟩
  have hSR_bd : BddBelow SR := ⟨s, fun _ hu ↦ hu.1.le⟩
  set a := sSup SL; set b := sInf SR
  have hmem0 : ∀ u, |u - s| < δ → w u ≠ 0 := fun u hu h0 ↦
    (show 0 < w u from hball (by rwa [Metric.mem_ball, Real.dist_eq])).ne' h0
  have ha_le : a ≤ s - δ := csSup_le hSL_ne fun u hu ↦ by_contra fun h ↦
    hmem0 u (abs_lt.mpr ⟨by linarith [not_le.mp h], by linarith [hu.1]⟩) hu.2
  have hb_ge : s + δ ≤ b := le_csInf hSR_ne fun u hu ↦ by_contra fun h ↦
    hmem0 u (abs_lt.mpr ⟨by linarith [hu.1], by linarith [not_le.mp h]⟩) hu.2
  have hcl : ∀ {S : Set ℝ} {x : ℝ}, (∀ u ∈ S, w u = 0) → x ∈ closure S → w x = 0 := fun hS hx ↦
    (isClosed_eq hw.continuous continuous_const).closure_subset
      (closure_mono (t := {u : ℝ | w u = 0}) hS hx)
  have hwa : w a = 0 := hcl (S := SL) (fun _ hu ↦ hu.2) (csSup_mem_closure hSL_ne hSL_bd)
  have hwb : w b = 0 := hcl (S := SR) (fun _ hu ↦ hu.2) (csInf_mem_closure hSR_ne hSR_bd)
  have hne_ab : ∀ u ∈ Ioo a b, w u ≠ 0 := fun u hu h0 ↦ by
    rcases lt_trichotomy u s with hlt | rfl | hgt
    · exact not_le_of_gt hu.1 (le_csSup hSL_bd ⟨hlt, h0⟩)
    · linarith
    · exact not_le_of_gt hu.2 (csInf_le hSR_bd ⟨hgt, h0⟩)
  have hpos_ab : ∀ u ∈ Ioo a b, 0 < w u := fun u hu ↦ by_contra fun hle ↦ by
    rcases eq_or_lt_of_le (not_lt.mp hle) with h0 | hneg
    · exact hne_ab u hu h0
    · rcases le_total u s with hus | hsu
      · obtain ⟨r, hr, hwr⟩ :=
          intermediate_value_Icc hus hw.continuous.continuousOn ⟨hneg.le, hs.le⟩
        exact hne_ab r ⟨hu.1.trans_le hr.1, hr.2.trans_lt (by linarith)⟩ hwr
      · obtain ⟨r, hr, hwr⟩ :=
          intermediate_value_Icc' hsu hw.continuous.continuousOn ⟨hneg.le, hs.le⟩
        exact hne_ab r ⟨(by linarith : a < s).trans_le hr.1, hr.2.trans_lt hu.2⟩ hwr
  obtain ⟨hb_eq, heq_Icc⟩ := homoclinicSol_unique_on_pos_lobe hμ hq0 hq1 hw hE hwa hwb
    (by linarith) hpos_ab
  have hb_le : b ≤ a + T := by_contra fun hgt ↦
    hne_ab (a + T) ⟨by linarith, not_le.mp hgt⟩ (by rw [hper a, hwa])
  exact ⟨a, b, by linarith, by linarith, hb_eq, hwa, hwb, hpos_ab, hb_le, heq_Icc⟩

/-- Shift uniqueness among nonnegative `T₀`-periodic classical solutions of
`w'' + μ w = w |w|^{q - 1}` (`μ > 0`, `0 < q < 1`) that vanish somewhere and are not identically
zero. -/
theorem homoclinicSol_unique_shift_of_periodic {μ q : ℝ} {v : ℝ → ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hv : IsAngularODESol μ 1 q v)
    (hnn : ∀ t, 0 ≤ v t) (hzero : ∃ t₀, v t₀ = 0) (hpos : ∃ t₁, 0 < v t₁)
    (hper : Function.Periodic v (homoclinicPeriod μ q)) :
    ∃ t₀ : ℝ, ∀ t, v t = homoclinicSol μ q (t - t₀) := by
  set T0 := homoclinicPeriod μ q; have hT0 : 0 < T0 := homoclinicPeriod_pos hμ hq1
  obtain ⟨z, hz⟩ := hzero; obtain ⟨s, hs⟩ := hpos
  have hdz : deriv v z = 0 :=
    (show IsLocalMin v z from Filter.Eventually.of_forall fun t ↦ hz ▸ hnn t).deriv_eq_zero
  have hE : ∀ t, planarEnergyE μ 1 q (v t) (deriv v t) = 0 := fun t ↦ by
    rw [planarEnergyE_eq_const_of_isPlanarSystemSol hq0 hv.isPlanarSystemSol t z,
      hz, hdz, planarEnergyE_zero_left (by linarith)]; norm_num
  obtain ⟨a, b, _, _, hb_eq, _, _, _, _, heq_Icc⟩ :=
    exists_pos_lobe_of_zero_energy_periodic hμ hq0 hq1 hv hE hT0 hper hz hs
  change b = a + T0 at hb_eq
  refine ⟨a, fun t ↦ ?_⟩
  let k : ℤ := ⌊(t - a) / T0⌋; let t' : ℝ := t - (k : ℝ) * T0
  have ht'_mem : t' ∈ Icc a b := ⟨by
    linarith [(le_div_iff₀ hT0).mp (Int.floor_le ((t - a) / T0))], by
    linarith [(div_lt_iff₀ hT0).mp (Int.lt_floor_add_one ((t - a) / T0))]⟩
  rw [show t = t' + k * T0 by dsimp [t']; ring, show t' + k * T0 - a = t' - a + k * T0 by ring,
    hper.int_mul k t', (homoclinicSol_periodic hμ hq1).int_mul k (t' - a), heq_Icc t' ht'_mem]

/-- Mode-`k` period formula: when `k = (1 - q) * √μ`, `homoclinicPeriod μ q = 2 * π / k`. -/
theorem homoclinicPeriod_eq_two_pi_div_of_mode {μ q : ℝ} {k : ℕ}
    (hk : (k : ℝ) = (1 - q) * Real.sqrt μ) :
    homoclinicPeriod μ q = 2 * Real.pi / k := by rw [homoclinicPeriod_apply, hk]

/-- Mode-`k` specialization of `homoclinicSol_unique_shift_of_periodic`: when `k` satisfies
`k = (1 - q) * √μ`, `homoclinicSol μ q` has least positive period `2 * π / k` and is unique up to
time shift among nonconstant nonnegative vanishing `(2 * π / k)`-periodic `C²` solutions. -/
theorem homoclinicSol_mode_unique_shift {μ q : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hk : (k : ℝ) = (1 - q) * Real.sqrt μ) :
    Function.Periodic (homoclinicSol μ q) (2 * Real.pi / k) ∧
      (∀ T, 0 < T → Function.Periodic (homoclinicSol μ q) T → 2 * Real.pi / k ≤ T) ∧
      ∀ v : ℝ → ℝ, IsAngularODESol μ 1 q v → (∀ t, 0 ≤ v t) → (∃ t₀, v t₀ = 0) →
        (∃ t₁, 0 < v t₁) → Function.Periodic v (2 * Real.pi / k) →
        ∃ t₀ : ℝ, ∀ t, v t = homoclinicSol μ q (t - t₀) := by
  rw [← homoclinicPeriod_eq_two_pi_div_of_mode hk]
  exact ⟨homoclinicSol_periodic hμ hq1,
    fun T hTp hper ↦ homoclinicSol_least_period hμ (by linarith) hq1 hTp hper,
    fun v hv hnn hz hp hper ↦ homoclinicSol_unique_shift_of_periodic hμ hq0 hq1 hv hnn hz hp hper⟩

private lemma hasDerivAt_deadZone_glue {f f' : ℝ → ℝ} {T0 T : ℝ} (hT0 : 0 < T0) (hT : T0 < T)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0) (hfT0 : f T0 = 0)
    (hf'0 : f' 0 = 0) (hf'T0 : f' T0 = 0) :
    let r : ℝ → ℝ := fun t ↦ t - T * (⌊t / T⌋ : ℝ)
    let g : ℝ → ℝ := fun t ↦ if r t ≤ T0 then f (r t) else 0
    let g' : ℝ → ℝ := fun t ↦ if r t ≤ T0 then f' (r t) else 0
    ∀ t : ℝ, HasDerivAt g (g' t) t := by
  intro r g g'; have hTpos : 0 < T := hT0.trans hT
  have hr_mem : ∀ t, r t ∈ Ico 0 T := fun t ↦ by
    dsimp [r]
    exact ⟨by linarith [(le_div_iff₀ hTpos).mp (Int.floor_le (t / T))],
      by linarith [(div_lt_iff₀ hTpos).mp (Int.lt_floor_add_one (t / T))]⟩
  have hr_self : ∀ {t}, t ∈ Ico 0 T → r t = t := fun {t} ht ↦ by
    dsimp [r]
    rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hTpos.le, (div_lt_one hTpos).mpr ht.2⟩,
      Int.cast_zero, mul_zero, sub_zero]
  have hr_per : ∀ t, r (t + T) = r t := fun t ↦ by
    dsimp [r]
    rw [show (t + T) / T = t / T + 1 by field_simp [hTpos.ne'], Int.floor_add_one,
      Int.cast_add, Int.cast_one]; ring
  have hg_per : Function.Periodic g T := fun t ↦ by dsimp only [g]; rw [hr_per]
  have hg'_per : Function.Periodic g' T := fun t ↦ by dsimp only [g']; rw [hr_per]
  have hLR : ∀ {c : ℝ}, HasDerivWithinAt g 0 (Iic c) c → HasDerivWithinAt g 0 (Ici c) c →
      HasDerivAt g 0 c := fun hL hR ↦ by
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hL.union hR
  have hIco : ∀ t ∈ Ico 0 T, HasDerivAt g (g' t) t := fun t ht ↦ by
    rcases lt_trichotomy t T0 with hlt | heq | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hg0 : g 0 = 0 := by
          dsimp only [g]; rw [hr_self ⟨le_rfl, hTpos⟩]; split_ifs <;> [exact hf0; linarith]
        have hg'0 : g' 0 = 0 := by
          dsimp only [g']; rw [hr_self ⟨le_rfl, hTpos⟩]; split_ifs <;> [exact hf'0; linarith]
        have hR : g =ᶠ[𝓝[≥] 0] f := by
          filter_upwards [Ico_mem_nhdsGE hT0] with s hs
          dsimp only [g]; rw [hr_self ⟨hs.1, hs.2.trans hT⟩]; split_ifs <;> [rfl; linarith [hs.2]]
        have hL : g =ᶠ[𝓝[≤] 0] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioc_mem_nhdsLE (show T0 - T < 0 by linarith)] with s hs
          rcases eq_or_lt_of_le hs.2 with rfl | hneg
          · exact hg0
          · have hsh : s + T ∈ Ioo T0 T := ⟨by linarith [hs.1], by linarith⟩
            rw [← hg_per s]; dsimp only [g]
            rw [hr_self ⟨hT0.le.trans hsh.1.le, hsh.2⟩]; split_ifs <;> [linarith [hsh.1]; rfl]
        rw [hg'0]
        exact hLR ((hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hL hg0)
          ((hf'0 ▸ hf 0).hasDerivWithinAt.congr_of_eventuallyEq hR (hg0.trans hf0.symm))
      · have hev : g =ᶠ[𝓝 t] f := by
          filter_upwards [Ioo_mem_nhds ht_pos hlt] with s hs
          dsimp only [g]; rw [hr_self ⟨hs.1.le, hs.2.trans hT⟩]
          split_ifs <;> [rfl; linarith [hs.2]]
        have hgt' : g' t = f' t := by
          dsimp only [g']; rw [hr_self ht]; split_ifs <;> [rfl; linarith]
        rw [hgt']; exact (hf t).congr_of_eventuallyEq hev
    · subst t
      have hgT0 : g T0 = 0 := by
        dsimp only [g]; rw [hr_self ⟨hT0.le, hT⟩]; split_ifs <;> [exact hfT0; linarith]
      have hg'T0 : g' T0 = 0 := by
        dsimp only [g']; rw [hr_self ⟨hT0.le, hT⟩]; split_ifs <;> [exact hf'T0; linarith]
      have hL : g =ᶠ[𝓝[≤] T0] f := by
        filter_upwards [Ioc_mem_nhdsLE hT0] with s hs
        dsimp only [g]; rw [hr_self ⟨hs.1.le, hs.2.trans_lt hT⟩]
        split_ifs <;> [rfl; linarith [hs.2]]
      have hR : g =ᶠ[𝓝[≥] T0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ico_mem_nhdsGE hT] with s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hgt'
        · exact hgT0
        · dsimp only [g]; rw [hr_self ⟨hT0.le.trans hs.1, hs.2⟩]; split_ifs <;> [linarith; rfl]
      rw [hg'T0]
      exact hLR ((hf'T0 ▸ hf T0).hasDerivWithinAt.congr_of_eventuallyEq hL (hgT0.trans hfT0.symm))
        ((hasDerivAt_const T0 (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hR hgT0)
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with s hs
        dsimp only [g]; rw [hr_self ⟨hT0.le.trans hs.1.le, hs.2⟩]
        split_ifs <;> [linarith [hs.1]; rfl]
      have hgt' : g' t = 0 := by dsimp only [g']; rw [hr_self ht]; split_ifs <;> [linarith; rfl]
      rw [hgt']; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  intro t; let k : ℤ := ⌊t / T⌋
  have hrk : t - (k : ℝ) * T = r t := by dsimp [r, k]; ring
  have hg_eq : ∀ s, g s = g (s - (k : ℝ) * T) := fun s ↦ by
    have := hg_per.int_mul k (s - (k : ℝ) * T)
    rwa [show s - (k : ℝ) * T + k * T = s by ring] at this
  have hg'_eq : g' t = g' (t - (k : ℝ) * T) := by
    have := hg'_per.int_mul k (t - (k : ℝ) * T)
    rwa [show t - (k : ℝ) * T + k * T = t by ring] at this
  have h1 := (hrk ▸ hIco (r t) (hr_mem t)).comp t ((hasDerivAt_id t).sub_const _)
  rw [mul_one, ← hg'_eq] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall hg_eq)

/-- Dead-zone nonuniqueness: for every `T > homoclinicPeriod μ q`, gluing a flat zero segment of
length `T - T₀` after each arch of `homoclinicSol μ q` yields a genuine global `C²` nonnegative
`T`-periodic solution with least positive period `T` that is not a shift of `homoclinicSol μ q`. -/
theorem exists_deadZone_periodic_isAngularODESol {μ q T : ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) (hT : homoclinicPeriod μ q < T) :
    ∃ v : ℝ → ℝ, IsAngularODESol μ 1 q v ∧ (∀ t, 0 ≤ v t) ∧ Function.Periodic v T ∧
      (∀ t ∈ Ioo (homoclinicPeriod μ q) T, v t = 0) ∧
      v (homoclinicPeriod μ q / 2) = planarZeroIntercept μ q ∧
      (∀ P, 0 < P → Function.Periodic v P → T ≤ P) ∧
      (∀ t₀ : ℝ, ∃ t, v t ≠ homoclinicSol μ q (t - t₀)) := by
  set T0 := homoclinicPeriod μ q; have hT0 : 0 < T0 := homoclinicPeriod_pos hμ hq1
  have hTpos : 0 < T := hT0.trans hT; have hw := isAngularODESol_homoclinicSol hμ hq0 hq1
  let r : ℝ → ℝ := fun t ↦ t - T * (⌊t / T⌋ : ℝ)
  let v : ℝ → ℝ := fun t ↦ if r t ≤ T0 then homoclinicSol μ q (r t) else 0
  let v' : ℝ → ℝ := fun t ↦ if r t ≤ T0 then deriv (homoclinicSol μ q) (r t) else 0
  have hr_self : ∀ {t}, t ∈ Ico 0 T → r t = t := fun {t} ht ↦ by
    dsimp [r]
    rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hTpos.le, (div_lt_one hTpos).mpr ht.2⟩,
      Int.cast_zero, mul_zero, sub_zero]
  have hr_per : ∀ t, r (t + T) = r t := fun t ↦ by
    dsimp [r]
    rw [show (t + T) / T = t / T + 1 by field_simp [hTpos.ne'], Int.floor_add_one,
      Int.cast_add, Int.cast_one]; ring
  have hw0 : homoclinicSol μ q 0 = 0 := homoclinicSol_zero hq1
  have hwT0 : homoclinicSol μ q T0 = 0 := by
    have := homoclinicSol_periodic hμ hq1 0; rwa [zero_add, hw0] at this
  have hdw0 : deriv (homoclinicSol μ q) 0 = 0 := by
    rw [deriv_homoclinicSol hμ hq0 hq1 0, mul_zero, Real.sin_zero, signedPow_zero, mul_zero,
      zero_mul]
  have hdwT0 : deriv (homoclinicSol μ q) T0 = 0 := by
    rw [deriv_homoclinicSol hμ hq0 hq1 T0, homoclinicAngularFreq_mul_period hμ hq1,
      Real.sin_pi, signedPow_zero, mul_zero, zero_mul]
  have hv_sys : IsPlanarSystemSol μ 1 q v v' := fun t ↦ by
    refine ⟨hasDerivAt_deadZone_glue hT0 hT hw.hasDerivAt hw0 hwT0 hdw0 hdwT0 t, ?_⟩
    refine (hasDerivAt_deadZone_glue hT0 hT hw.hasDerivAt_deriv hdw0 hdwT0
      (by rw [hw0, planarForceQ_zero]) (by rw [hwT0, planarForceQ_zero]) t).congr_deriv ?_
    dsimp only [v]; split_ifs <;> [rfl; rw [planarForceQ_zero]]
  have hv_per : Function.Periodic v T := fun t ↦ by dsimp only [v]; rw [hr_per]
  have hv_zero_Ioo : ∀ t ∈ Ioo T0 T, v t = 0 := fun t ht ↦ by
    dsimp only [v]; rw [hr_self ⟨hT0.le.trans ht.1.le, ht.2⟩]; split_ifs <;> [linarith [ht.1]; rfl]
  have hv_half : v (T0 / 2) = planarZeroIntercept μ q := by
    dsimp only [v]; rw [hr_self ⟨by linarith, by linarith⟩]
    split_ifs <;> [exact homoclinicSol_half_period hμ hq1; linarith]
  have hv_pos_Ioo : ∀ t ∈ Ioo 0 T0, 0 < v t := fun t ht ↦ by
    dsimp only [v]; rw [hr_self ⟨ht.1.le, ht.2.trans hT⟩]
    split_ifs <;> [exact homoclinicSol_pos_of_mem_Ioo hμ (by linarith) hq1 ht; linarith [ht.2]]
  have hv0 : v 0 = 0 := by
    dsimp only [v]; rw [hr_self ⟨le_rfl, hTpos⟩]; split_ifs <;> [exact hw0; linarith]
  have hv_least : ∀ P, 0 < P → Function.Periodic v P → T ≤ P := fun P hP hPper ↦ by
    by_contra hlt; push Not at hlt
    have hvP : v P = 0 := by have := hPper 0; rwa [zero_add, hv0] at this
    have hP_ge : T0 ≤ P := by
      by_contra hPlt; push Not at hPlt; linarith [hv_pos_Ioo P ⟨hP, hPlt⟩]
    have hvTP : v (T - P) = 0 := by
      have h1 := hPper (T - P); rw [sub_add_cancel] at h1
      have h2 := hv_per 0; rw [zero_add, hv0] at h2; linarith
    have hTP_ge : T0 ≤ T - P := by
      by_contra hTPlt; push Not at hTPlt; linarith [hv_pos_Ioo (T - P) ⟨by linarith, hTPlt⟩]
    have hzero_mid : v (T0 / 2 + P) = 0 := hv_zero_Ioo (T0 / 2 + P) ⟨by linarith, by linarith⟩
    have hpos_mid : v (T0 / 2 + P) = planarZeroIntercept μ q := by rw [hPper, hv_half]
    have hxstar : 0 < planarZeroIntercept μ q := planarZeroIntercept_pos hμ.ne' (by linarith)
    linarith
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ by
    dsimp only [v]; split_ifs <;> [exact homoclinicSol_nonneg hμ (by linarith) _; exact le_rfl]
  refine ⟨v, hv_sys.isAngularODESol, hv_nn, hv_per, hv_zero_Ioo, hv_half, hv_least, fun t₀ ↦ ?_⟩
  by_contra hall; push Not at hall
  have hperT0 : Function.Periodic v T0 := fun t ↦ by
    rw [hall, hall, show t + T0 - t₀ = (t - t₀) + T0 by ring, homoclinicSol_periodic hμ hq1]
  linarith [hv_least T0 hT0 hperT0]

/-! ### 6. Heteroclinic Separatrices in Both Saddle Regimes -/

/-- Canonical odd-symmetric heteroclinic orbit `w : ℝ → ℝ` connecting `-c` (as `t → -∞`) to `c`
(as `t → +∞`) with `w 0 = 0`, where `c = planarCriticalPoint μ q` and `E = U(c)`. -/
noncomputable def planarHeteroclinicSol (μ ε q t : ℝ) : ℝ :=
  heteroclinicSol (planarPotentialU μ ε q)
    (planarPotentialU μ ε q (planarCriticalPoint μ q)) (planarCriticalPoint μ q) t
theorem planarHeteroclinicSol_def (μ ε q : ℝ) :
    planarHeteroclinicSol μ ε q =
      heteroclinicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q)) (planarCriticalPoint μ q) := rfl
@[simp, grind =] theorem planarHeteroclinicSol_apply (μ ε q t : ℝ) :
    planarHeteroclinicSol μ ε q t =
      heteroclinicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q (planarCriticalPoint μ q)) (planarCriticalPoint μ q) t := rfl

private lemma planarPotentialU_strictMono_of_force_neg {μ ε q : ℝ} (hμ : μ ≠ 0) (hq : 0 < q)
    (hQneg : ∀ x ∈ Ioo 0 (planarCriticalPoint μ q), planarForceQ μ ε q x < 0) :
    ∀ x ∈ Ico 0 (planarCriticalPoint μ q),
      planarPotentialU μ ε q x < planarPotentialU μ ε q (planarCriticalPoint μ q) :=
  fun x hx ↦ (strictMonoOn_of_deriv_pos (convex_Icc 0 _)
    (continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)).continuousOn fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hasDerivAt_planarPotentialU μ ε hq u).deriv]
      linarith [hQneg u hu]) ⟨hx.1, hx.2.le⟩ ⟨(planarCriticalPoint_pos hμ).le, le_rfl⟩ hx.2

section SaddleHelpers
variable {μ ε q : ℝ} (hμ : μ ≠ 0) (hq : 0 < q)
  (hlt : ∀ x ∈ Ico 0 (planarCriticalPoint μ q),
    planarPotentialU μ ε q x < planarPotentialU μ ε q (planarCriticalPoint μ q))
  (hdiv : Tendsto (quadratureTime (planarPotentialU μ ε q)
      (planarPotentialU μ ε q (planarCriticalPoint μ q)) 0)
    (𝓝[<] planarCriticalPoint μ q) atTop)
include hμ hq hlt hdiv

private lemma planarHeteroclinic_isAngularODESol_of_hyp :
    IsAngularODESol μ ε q (planarHeteroclinicSol μ ε q) :=
  (show IsPlanarSystemSol μ ε q (planarHeteroclinicSol μ ε q)
      (fun t ↦ Real.sqrt (planarPotentialU μ ε q (planarCriticalPoint μ q) -
        planarPotentialU μ ε q (planarHeteroclinicSol μ ε q t))) from fun t ↦
    heteroclinicSol_hasDerivAt (planarCriticalPoint_pos hμ) (hasDerivAt_planarPotentialU μ ε hq)
      (planarPotentialU_neg μ ε q) hlt hdiv t).isAngularODESol

private lemma planarHeteroclinic_deriv_eq_sqrt_of_hyp (t : ℝ) :
    deriv (planarHeteroclinicSol μ ε q) t =
      Real.sqrt (planarPotentialU μ ε q (planarCriticalPoint μ q) -
        planarPotentialU μ ε q (planarHeteroclinicSol μ ε q t)) :=
  (heteroclinicSol_hasDerivAt (planarCriticalPoint_pos hμ) (hasDerivAt_planarPotentialU μ ε hq)
    (planarPotentialU_neg μ ε q) hlt hdiv t).1.deriv

private lemma planarHeteroclinic_deriv_pos_of_hyp (t : ℝ) :
    0 < deriv (planarHeteroclinicSol μ ε q) t := by
  rw [planarHeteroclinic_deriv_eq_sqrt_of_hyp hμ hq hlt hdiv t]
  have hmem := heteroclinicSol_mem_Ioo (planarCriticalPoint_pos hμ)
    (continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)) hlt hdiv t
  refine Real.sqrt_pos.mpr (sub_pos.mpr ?_)
  rw [planarHeteroclinicSol_apply]
  rcases le_or_gt 0 (heteroclinicSol (planarPotentialU μ ε q)
      (planarPotentialU μ ε q (planarCriticalPoint μ q)) (planarCriticalPoint μ q) t) with h | h
  · exact hlt _ ⟨h, hmem.2⟩
  · rw [← planarPotentialU_neg]; exact hlt _ ⟨by linarith, by linarith [hmem.1]⟩

private lemma planarHeteroclinic_energy_of_hyp (t : ℝ) :
    planarEnergyE μ ε q (planarHeteroclinicSol μ ε q t)
        (deriv (planarHeteroclinicSol μ ε q) t) =
      planarPotentialU μ ε q (planarCriticalPoint μ q) := by
  have hpos := planarHeteroclinic_deriv_pos_of_hyp hμ hq hlt hdiv t
  rw [planarHeteroclinic_deriv_eq_sqrt_of_hyp hμ hq hlt hdiv t] at hpos ⊢
  have hnn : 0 ≤ planarPotentialU μ ε q (planarCriticalPoint μ q) -
      planarPotentialU μ ε q (planarHeteroclinicSol μ ε q t) := by
    by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hpos; exact lt_irrefl 0 hpos
  rw [planarEnergyE_apply, Real.sq_sqrt hnn]; ring

private lemma planarHeteroclinic_tendsto_deriv_atTop_of_hyp :
    Tendsto (deriv (planarHeteroclinicSol μ ε q)) atTop (𝓝 0) :=
  (tendsto_sqrt_heteroclinicSol_atTop (planarCriticalPoint_pos hμ)
    (continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)) hlt hdiv rfl).congr
    fun t ↦ (planarHeteroclinic_deriv_eq_sqrt_of_hyp hμ hq hlt hdiv t).symm

private lemma planarHeteroclinic_tendsto_deriv_atBot_of_hyp :
    Tendsto (deriv (planarHeteroclinicSol μ ε q)) atBot (𝓝 0) :=
  (tendsto_sqrt_heteroclinicSol_atBot (planarCriticalPoint_pos hμ)
    (continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith))
    (planarPotentialU_neg μ ε q) hlt hdiv rfl).congr
    fun t ↦ (planarHeteroclinic_deriv_eq_sqrt_of_hyp hμ hq hlt hdiv t).symm

end SaddleHelpers

/-! #### Regime A: Superlinear Focusing Saddle (`ε = 1`, `0 < μ`, `1 < q`) -/

section SuperlinearFocusing
variable {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q)
include hμ hq

private lemma planarPotentialU_lt_crit_pos_one :
    ∀ x ∈ Ico 0 (planarCriticalPoint μ q),
      planarPotentialU μ 1 q x < planarPotentialU μ 1 q (planarCriticalPoint μ q) :=
  planarPotentialU_strictMono_of_force_neg hμ.ne' (zero_lt_one.trans hq) fun x hx ↦ by
    have hpow : x ^ (q - 1) < planarCriticalPoint μ q ^ (q - 1) :=
      Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.mpr hq)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_pos hμ] at hpow
    have hxpow : x ^ q = x * x ^ (q - 1) := by
      calc x ^ q = x ^ ((1 : ℝ) + (q - 1)) := by ring_nf
        _ = x ^ (1 : ℝ) * x ^ (q - 1) := Real.rpow_add hx.1 1 (q - 1)
        _ = x * x ^ (q - 1) := by rw [Real.rpow_one]
    rw [planarForceQ_of_pos hx.1, one_mul, hxpow]; nlinarith [hx.1]

private lemma tendsto_quadratureTime_pos_one :
    Tendsto (quadratureTime (planarPotentialU μ 1 q)
        (planarPotentialU μ 1 q (planarCriticalPoint μ q)) 0)
      (𝓝[<] planarCriticalPoint μ q) atTop := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos hμ.ne'
  refine tendsto_quadratureTime_atTop_of_abs_le
    (hasDerivAt_planarPotentialU μ 1 (zero_lt_one.trans hq))
    (planarPotentialU_lt_crit_pos_one hμ hq) rfl
    ⟨|μ| + |(1 : ℝ)| * q * planarCriticalPoint μ q ^ (q - 1), by positivity,
      0, ⟨le_rfl, hc⟩, fun u hu ↦ ?_⟩
  have hlip := abs_planarForceQ_sub_le_of_one_lt μ 1 hq
    (u := u) (v := planarCriticalPoint μ q) (M := planarCriticalPoint μ q)
    (by rw [abs_of_nonneg hu.1]; exact hu.2.le) (by rw [abs_of_pos hc])
  rwa [planarForceQ_pos_one_planarCriticalPoint hμ hq.ne', sub_zero, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hu.2)] at hlip

theorem planarHeteroclinicSol_zero_pos_one : planarHeteroclinicSol μ 1 q 0 = 0 :=
  heteroclinicSol_zero (planarCriticalPoint_pos hμ.ne')
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith))
    (planarPotentialU_lt_crit_pos_one hμ hq)
theorem planarHeteroclinicSol_neg_pos_one (t : ℝ) :
    planarHeteroclinicSol μ 1 q (-t) = -planarHeteroclinicSol μ 1 q t :=
  heteroclinicSol_neg (planarCriticalPoint_pos hμ.ne')
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith))
    (planarPotentialU_lt_crit_pos_one hμ hq) t
theorem planarHeteroclinicSol_mem_Ioo_pos_one (t : ℝ) :
    planarHeteroclinicSol μ 1 q t ∈ Ioo (-planarCriticalPoint μ q) (planarCriticalPoint μ q) :=
  heteroclinicSol_mem_Ioo (planarCriticalPoint_pos hμ.ne')
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith))
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq) t
theorem strictMono_planarHeteroclinicSol_pos_one : StrictMono (planarHeteroclinicSol μ 1 q) :=
  strictMono_heteroclinicSol (planarCriticalPoint_pos hμ.ne')
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith))
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq)
theorem isAngularODESol_planarHeteroclinicSol_pos_one :
    IsAngularODESol μ 1 q (planarHeteroclinicSol μ 1 q) :=
  planarHeteroclinic_isAngularODESol_of_hyp hμ.ne' (zero_lt_one.trans hq)
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq)
theorem deriv_planarHeteroclinicSol_pos_of_pos_one (t : ℝ) :
    0 < deriv (planarHeteroclinicSol μ 1 q) t :=
  planarHeteroclinic_deriv_pos_of_hyp hμ.ne' (zero_lt_one.trans hq)
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq) t
theorem tendsto_planarHeteroclinicSol_atTop_pos_one :
    Tendsto (planarHeteroclinicSol μ 1 q) atTop (𝓝 (planarCriticalPoint μ q)) :=
  tendsto_heteroclinicSol_atTop (planarCriticalPoint_pos hμ.ne')
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith))
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq)
theorem tendsto_planarHeteroclinicSol_atBot_pos_one :
    Tendsto (planarHeteroclinicSol μ 1 q) atBot (𝓝 (-planarCriticalPoint μ q)) :=
  tendsto_heteroclinicSol_atBot (planarCriticalPoint_pos hμ.ne')
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith))
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq)
theorem tendsto_deriv_planarHeteroclinicSol_atTop_pos_one :
    Tendsto (deriv (planarHeteroclinicSol μ 1 q)) atTop (𝓝 0) :=
  planarHeteroclinic_tendsto_deriv_atTop_of_hyp hμ.ne' (zero_lt_one.trans hq)
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq)
theorem tendsto_deriv_planarHeteroclinicSol_atBot_pos_one :
    Tendsto (deriv (planarHeteroclinicSol μ 1 q)) atBot (𝓝 0) :=
  planarHeteroclinic_tendsto_deriv_atBot_of_hyp hμ.ne' (zero_lt_one.trans hq)
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq)

theorem planarEnergyE_planarHeteroclinicSol_pos_one (t : ℝ) :
    planarEnergyE μ 1 q (planarHeteroclinicSol μ 1 q t)
        (deriv (planarHeteroclinicSol μ 1 q) t) =
      planarThresholdGamma μ 1 q ^ 2 := by
  rw [planarHeteroclinic_energy_of_hyp hμ.ne' (zero_lt_one.trans hq)
      (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq) t,
    planarPotentialU_pos_one_planarCriticalPoint hμ hq.ne' (by linarith),
    sq_planarThresholdGamma_pos_one hμ hq]

/-- Explicit heteroclinic orbit equation in the superlinear focusing saddle regime. -/
theorem sq_deriv_planarHeteroclinicSol_pos_one (t : ℝ) :
    deriv (planarHeteroclinicSol μ 1 q) t ^ 2 =
      -μ * (planarHeteroclinicSol μ 1 q t ^ 2 - planarCriticalPoint μ q ^ 2) +
        2 / (q + 1) * (|planarHeteroclinicSol μ 1 q t| ^ (q + 1) -
          planarCriticalPoint μ q ^ (q + 1)) := by
  have hE := planarHeteroclinic_energy_of_hyp hμ.ne' (zero_lt_one.trans hq)
    (planarPotentialU_lt_crit_pos_one hμ hq) (tendsto_quadratureTime_pos_one hμ hq) t
  rw [planarEnergyE_apply, planarPotentialU_apply, planarPotentialU_apply,
    abs_of_pos (planarCriticalPoint_pos hμ.ne')] at hE; linarith

/-- Unconditional shift uniqueness for heteroclinic orbits in the superlinear focusing saddle. -/
theorem planarHeteroclinicSol_unique_shift_pos_one {t₀ : ℝ} {v : ℝ → ℝ}
    (hv : IsAngularODESol μ 1 q v)
    (hE : planarEnergyE μ 1 q (v t₀) (deriv v t₀) =
      planarPotentialU μ 1 q (planarCriticalPoint μ q))
    (ht₀ : v t₀ ∈ Ioo (-planarCriticalPoint μ q) (planarCriticalPoint μ q)) :
    ∃ s : ℝ, (∀ t, v t = planarHeteroclinicSol μ 1 q (t - s)) ∨
      (∀ t, v t = planarHeteroclinicSol μ 1 q (s - t)) :=
  heteroclinicSol_unique_shift (planarCriticalPoint_pos hμ.ne')
    (hasDerivAt_planarPotentialU μ 1 (zero_lt_one.trans hq))
    (planarPotentialU_neg μ 1 q) (planarPotentialU_lt_crit_pos_one hμ hq)
    (tendsto_quadratureTime_pos_one hμ hq) (fun t ↦ (hv t).1) (fun t ↦ (hv t).2)
    (by simpa [planarEnergyE_apply] using hE) ht₀

end SuperlinearFocusing

/-! #### Regime B: Sublinear Defocusing Saddle (`ε = -1`, `μ < 0`, `0 < q < 1`) -/

section SublinearDefocusing
variable {μ q : ℝ} (hμ : μ < 0) (hq0 : 0 < q) (hq1 : q < 1)
include hμ hq0 hq1

private lemma planarPotentialU_lt_crit_neg_one :
    ∀ x ∈ Ico 0 (planarCriticalPoint μ q),
      planarPotentialU μ (-1) q x < planarPotentialU μ (-1) q (planarCriticalPoint μ q) :=
  planarPotentialU_strictMono_of_force_neg hμ.ne hq0 fun x hx ↦ by
    have hpow : planarCriticalPoint μ q ^ (q - 1) < x ^ (q - 1) :=
      Real.rpow_lt_rpow_of_neg hx.1 hx.2 (sub_neg.mpr hq1)
    rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_neg hμ] at hpow
    have hxpow : x ^ q = x * x ^ (q - 1) := by
      calc x ^ q = x ^ ((1 : ℝ) + (q - 1)) := by ring_nf
        _ = x ^ (1 : ℝ) * x ^ (q - 1) := Real.rpow_add hx.1 1 (q - 1)
        _ = x * x ^ (q - 1) := by rw [Real.rpow_one]
    rw [planarForceQ_of_pos hx.1, hxpow]; nlinarith [hx.1]

private lemma tendsto_quadratureTime_neg_one :
    Tendsto (quadratureTime (planarPotentialU μ (-1) q)
        (planarPotentialU μ (-1) q (planarCriticalPoint μ q)) 0)
      (𝓝[<] planarCriticalPoint μ q) atTop := by
  set c := planarCriticalPoint μ q
  have hc : 0 < c := planarCriticalPoint_pos hμ.ne; have hhalf : 0 < c / 2 := half_pos hc
  let M : ℝ := |μ| + q * (c / 2) ^ (q - 1)
  have hM : 0 < M := lt_of_lt_of_le (abs_pos.mpr hμ.ne) <|
    le_add_of_nonneg_right (mul_nonneg hq0.le (Real.rpow_nonneg hhalf.le _))
  refine tendsto_quadratureTime_atTop_of_abs_le (hasDerivAt_planarPotentialU μ (-1) hq0)
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) rfl
    ⟨M, hM, c / 2, ⟨hhalf.le, by linarith⟩, fun u hu ↦ ?_⟩
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (planarForceQ μ (-1) q)
    (fun x ↦ -μ + (-1) * q * |x| ^ (q - 1)) hu.2
    (continuous_planarForceQ_of_pos μ (-1) hq0).continuousOn
    fun x hx ↦ hasDerivAt_planarForceQ_of_ne_zero μ (-1) (by linarith [hu.1, hx.1])
  have hpos : 0 < c - u := sub_pos.mpr hu.2
  have hdiff : -planarForceQ μ (-1) q u = (-μ + (-1) * q * |ξ| ^ (q - 1)) * (c - u) := by
    have := (eq_div_iff hpos.ne').mp hξeq
    rw [planarForceQ_neg_one_planarCriticalPoint hμ hq1.ne, zero_sub] at this; exact this.symm
  have hξpow : |ξ| ^ (q - 1) ≤ (c / 2) ^ (q - 1) := by
    rw [abs_of_pos (lt_of_lt_of_le hhalf (hu.1.trans hξ.1.le))]
    exact Real.rpow_le_rpow_of_nonpos hhalf (hu.1.trans hξ.1.le) (sub_neg.mpr hq1).le
  have hbound : |-μ + (-1) * q * |ξ| ^ (q - 1)| ≤ M := by
    calc |-μ + (-1) * q * |ξ| ^ (q - 1)|
        ≤ |-μ| + |(-1) * q * |ξ| ^ (q - 1)| := abs_add_le _ _
      _ = |μ| + q * |ξ| ^ (q - 1) := by
          rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos hq0,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
      _ ≤ |μ| + q * (c / 2) ^ (q - 1) := by linarith [mul_le_mul_of_nonneg_left hξpow hq0.le]
  calc |planarForceQ μ (-1) q u| = |-planarForceQ μ (-1) q u| := (abs_neg _).symm
    _ = |-μ + (-1) * q * |ξ| ^ (q - 1)| * (c - u) := by rw [hdiff, abs_mul, abs_of_pos hpos]
    _ ≤ M * (c - u) := mul_le_mul_of_nonneg_right hbound hpos.le

theorem planarHeteroclinicSol_zero_neg_one : planarHeteroclinicSol μ (-1) q 0 = 0 :=
  heteroclinicSol_zero (planarCriticalPoint_pos hμ.ne)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith))
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1)
theorem planarHeteroclinicSol_neg_neg_one (t : ℝ) :
    planarHeteroclinicSol μ (-1) q (-t) = -planarHeteroclinicSol μ (-1) q t :=
  heteroclinicSol_neg (planarCriticalPoint_pos hμ.ne)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith))
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) t
theorem planarHeteroclinicSol_mem_Ioo_neg_one (t : ℝ) :
    planarHeteroclinicSol μ (-1) q t ∈ Ioo (-planarCriticalPoint μ q) (planarCriticalPoint μ q) :=
  heteroclinicSol_mem_Ioo (planarCriticalPoint_pos hμ.ne)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith))
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1) t
theorem strictMono_planarHeteroclinicSol_neg_one : StrictMono (planarHeteroclinicSol μ (-1) q) :=
  strictMono_heteroclinicSol (planarCriticalPoint_pos hμ.ne)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith))
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)
theorem isAngularODESol_planarHeteroclinicSol_neg_one :
    IsAngularODESol μ (-1) q (planarHeteroclinicSol μ (-1) q) :=
  planarHeteroclinic_isAngularODESol_of_hyp hμ.ne hq0
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)
theorem deriv_planarHeteroclinicSol_pos_of_neg_one (t : ℝ) :
    0 < deriv (planarHeteroclinicSol μ (-1) q) t :=
  planarHeteroclinic_deriv_pos_of_hyp hμ.ne hq0
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1) t
theorem tendsto_planarHeteroclinicSol_atTop_neg_one :
    Tendsto (planarHeteroclinicSol μ (-1) q) atTop (𝓝 (planarCriticalPoint μ q)) :=
  tendsto_heteroclinicSol_atTop (planarCriticalPoint_pos hμ.ne)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith))
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)
theorem tendsto_planarHeteroclinicSol_atBot_neg_one :
    Tendsto (planarHeteroclinicSol μ (-1) q) atBot (𝓝 (-planarCriticalPoint μ q)) :=
  tendsto_heteroclinicSol_atBot (planarCriticalPoint_pos hμ.ne)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith))
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)
theorem tendsto_deriv_planarHeteroclinicSol_atTop_neg_one :
    Tendsto (deriv (planarHeteroclinicSol μ (-1) q)) atTop (𝓝 0) :=
  planarHeteroclinic_tendsto_deriv_atTop_of_hyp hμ.ne hq0
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)
theorem tendsto_deriv_planarHeteroclinicSol_atBot_neg_one :
    Tendsto (deriv (planarHeteroclinicSol μ (-1) q)) atBot (𝓝 0) :=
  planarHeteroclinic_tendsto_deriv_atBot_of_hyp hμ.ne hq0
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)

theorem planarEnergyE_planarHeteroclinicSol_neg_one (t : ℝ) :
    planarEnergyE μ (-1) q (planarHeteroclinicSol μ (-1) q t)
        (deriv (planarHeteroclinicSol μ (-1) q) t) =
      planarThresholdGamma μ (-1) q ^ 2 := by
  rw [planarHeteroclinic_energy_of_hyp hμ.ne hq0
      (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1) t,
    planarPotentialU_neg_one_planarCriticalPoint hμ hq1.ne (by linarith),
    sq_planarThresholdGamma_neg_one_of_lt_one hμ (by linarith) hq1]; ring

/-- Explicit heteroclinic orbit equation in the sublinear defocusing saddle regime. -/
theorem sq_deriv_planarHeteroclinicSol_neg_one (t : ℝ) :
    deriv (planarHeteroclinicSol μ (-1) q) t ^ 2 =
      -μ * (planarHeteroclinicSol μ (-1) q t ^ 2 - planarCriticalPoint μ q ^ 2) -
        2 / (q + 1) * (|planarHeteroclinicSol μ (-1) q t| ^ (q + 1) -
          planarCriticalPoint μ q ^ (q + 1)) := by
  have hE := planarHeteroclinic_energy_of_hyp hμ.ne hq0
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1) t
  rw [planarEnergyE_apply, planarPotentialU_apply, planarPotentialU_apply,
    abs_of_pos (planarCriticalPoint_pos hμ.ne),
    show 2 * (-1 : ℝ) / (q + 1) = -(2 / (q + 1)) by ring] at hE; linarith

/-- Unconditional shift uniqueness for heteroclinic orbits in the sublinear defocusing saddle. -/
theorem planarHeteroclinicSol_unique_shift_neg_one {t₀ : ℝ} {v : ℝ → ℝ}
    (hv : IsAngularODESol μ (-1) q v)
    (hE : planarEnergyE μ (-1) q (v t₀) (deriv v t₀) =
      planarPotentialU μ (-1) q (planarCriticalPoint μ q))
    (ht₀ : v t₀ ∈ Ioo (-planarCriticalPoint μ q) (planarCriticalPoint μ q)) :
    ∃ s : ℝ, (∀ t, v t = planarHeteroclinicSol μ (-1) q (t - s)) ∨
      (∀ t, v t = planarHeteroclinicSol μ (-1) q (s - t)) :=
  heteroclinicSol_unique_shift (planarCriticalPoint_pos hμ.ne)
    (hasDerivAt_planarPotentialU μ (-1) hq0) (planarPotentialU_neg μ (-1) q)
    (planarPotentialU_lt_crit_neg_one hμ hq0 hq1) (tendsto_quadratureTime_neg_one hμ hq0 hq1)
    (fun t ↦ (hv t).1) (fun t ↦ (hv t).2) (by simpa [planarEnergyE_apply] using hE) ht₀

end SublinearDefocusing

/-! ### 7. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witnesses across all three separatrix families: Euclidean zero-energy
homoclinic-like orbits (`μ = 16, q = 1/2`), superlinear focusing heteroclinic (`μ = 1, q = 3`),
and sublinear defocusing heteroclinic (`μ = -1, q = 1/2`). -/
theorem homoclinic_and_heteroclinic_witnesses :
    (homoclinicPeriod 16 (1 / 2) = Real.pi ∧
      IsAngularODESol 16 1 (1 / 2) (homoclinicSol 16 (1 / 2)) ∧
      0 < homoclinicSol 16 (1 / 2) (Real.pi / 2) ∧
      IsAngularODESol 16 1 (1 / 2) (homoclinicAltSol 16 (1 / 2))) ∧
    (IsAngularODESol 1 1 3 (planarHeteroclinicSol 1 1 3) ∧
      Tendsto (planarHeteroclinicSol 1 1 3) atTop (𝓝 1)) ∧
    (IsAngularODESol (-1) (-1) (1 / 2) (planarHeteroclinicSol (-1) (-1) (1 / 2)) ∧
      Tendsto (planarHeteroclinicSol (-1) (-1) (1 / 2)) atTop (𝓝 1)) := by
  have heuc : (16 : ℝ) = 4 / (1 - (1 / 2 : ℝ)) ^ 2 := by norm_num
  have hper : homoclinicPeriod 16 (1 / 2) = Real.pi :=
    homoclinicPeriod_euclidean (by norm_num) heuc
  have hpos : 0 < homoclinicSol 16 (1 / 2) (Real.pi / 2) := by
    rw [← hper, homoclinicSol_half_period (by norm_num) (by norm_num)]
    exact planarZeroIntercept_pos (by norm_num) (by norm_num)
  have hc1 : planarCriticalPoint 1 3 = 1 := by rw [planarCriticalPoint_apply]; norm_num
  have hc2 : planarCriticalPoint (-1) (1 / 2) = 1 := by rw [planarCriticalPoint_apply]; norm_num
  exact ⟨⟨hper, isAngularODESol_homoclinicSol (by norm_num) (by norm_num) (by norm_num),
      hpos, isAngularODESol_homoclinicAltSol (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨isAngularODESol_planarHeteroclinicSol_pos_one (by norm_num) (by norm_num),
      by simpa [hc1] using
        tendsto_planarHeteroclinicSol_atTop_pos_one (μ := 1) (q := 3) (by norm_num) (by norm_num)⟩,
    ⟨isAngularODESol_planarHeteroclinicSol_neg_one (by norm_num) (by norm_num) (by norm_num),
      by simpa [hc2] using (tendsto_planarHeteroclinicSol_atTop_neg_one (μ := -1) (q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num))⟩⟩

end ODE
