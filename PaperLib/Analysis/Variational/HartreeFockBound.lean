/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.HartreeFockMuller
public import PaperLib.Analysis.LiebThirring.ThomasFermiHydrogen
public import PaperLib.Analysis.PotentialTheory.NewtonShell

import PaperLib.Analysis.Spectral.BerezinLiebTrial
import PaperLib.Analysis.Variational.ThomasFermiScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Berezin–Lieb Semiclassical Upper Bound for the Neutral Hartree–Fock Ground State

This module proves the semiclassical Berezin–Lieb coherent-state upper bound for the neutral
atomic Hartree–Fock ground state energy at arbitrary fixed spin multiplicity $q \ge 1$: for every
$\varepsilon > 0$, eventually as $Z \to \infty$,
$$E_{\mathrm{HF}}(q, Z) \le \Bigl(\frac{q}{2}\Bigr)^{2/3} Z^{7/3}
  \bigl(e_{\mathrm{TF}} + \varepsilon\bigr).$$
It also provides the radial-window convolution Coulomb lower bound used in both the upper and
lower Thomas–Fermi comparisons.

## Main declarations

* `PaperLib.Variational.integral_conv_window_div_norm_ge`:
  lower bound $\int_{\|x\| \ge \ell} \rho(x)/\|x\|\,dx \le \int (g_\ell^2 * \rho)(y)/\|y\|\,dy$
  via Newton's shell identity for the radial coherent-state window $g_\ell$.
* `PaperLib.Variational.hartreeFockGroundStateEnergy_upper_bound`:
  semiclassical Berezin–Lieb upper bound for $E_{\mathrm{HF}}(q, Z)$.

## References

* E. H. Lieb and B. Simon, *The Thomas–Fermi theory of atoms, molecules and solids*,
  Adv. Math. **23** (1977), 22–116.
* E. H. Lieb, *Thomas–Fermi and related theories of atoms and molecules*,
  Rev. Mod. Phys. **53** (1981), 603–641.
* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals für
  schwere Atome*, J. Phys. A **42** (2009), 085201.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace PaperLib.Variational

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Radial-Window Convolution and Coulomb Helpers -/

section Helpers

private lemma volume_ball_R3_real {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure R3).real (ball (0 : R3) R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR 3),
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  ring

private lemma integral_norm_sq_ball_R3 {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in ball (0 : R3) R, ‖p‖ ^ 2 = (4 / 5 : ℝ) * Real.pi * R ^ 5 := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [Metric.ball_zero]
  · let f : ℝ → ℝ := (Iio R).indicator fun r ↦ r ^ 2
    have hind : (∫ p in ball (0 : R3) R, ‖p‖ ^ 2) = ∫ p : R3, f ‖p‖ := by
      rw [← integral_indicator isOpen_ball.measurableSet]
      congr 1; ext p
      simp [f, Metric.mem_ball, dist_zero_right, indicator]
    rw [hind, MeasureTheory.integral_fun_norm_addHaar (volume : Measure R3) f]
    have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hvol : (volume : Measure R3).real (ball (0 : R3) 1) = (4 / 3 : ℝ) * Real.pi := by
      simpa using volume_ball_R3_real zero_le_one
    have hrad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = R ^ 5 / 5 := by
      have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = ∫ r in Ioo (0 : ℝ) R, r ^ 4 := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1; ext r
        by_cases hr0 : 0 < r
        · by_cases hrR : r < R
          · simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, hrR, and_self, indicator_of_mem, f,
              Set.mem_Iio, smul_eq_mul]
            ring
          · simp [f, hr0, hrR]
        · simp [f, hr0]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
        integral_pow]
      norm_num
    rw [hfin, hvol, hrad]
    simp only [smul_eq_mul]
    ring

private lemma directCoulombEnergy_congr_ae {ρ₁ ρ₂ : R3 → ℝ} (h : ρ₁ =ᵐ[volume] ρ₂) :
    LiebThirring.directCoulombEnergy ρ₁ = LiebThirring.directCoulombEnergy ρ₂ := by
  rw [LiebThirring.directCoulombEnergy_def, LiebThirring.directCoulombEnergy_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

private lemma thomasFermiEnergy_congr_ae {Z : ℝ} {ρ₁ ρ₂ : R3 → ℝ} (h : ρ₁ =ᵐ[volume] ρ₂) :
    LiebThirring.thomasFermiEnergy Z ρ₁ = LiebThirring.thomasFermiEnergy Z ρ₂ := by
  rw [LiebThirring.thomasFermiEnergy_def, LiebThirring.thomasFermiEnergy_def]
  have h53 : ∫ x : R3, ρ₁ x ^ (5 / 3 : ℝ) = ∫ x : R3, ρ₂ x ^ (5 / 3 : ℝ) :=
    integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
  have hdiv : ∫ x : R3, ρ₁ x / ‖x‖ = ∫ x : R3, ρ₂ x / ‖x‖ :=
    integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
  have hD : ∫ x : R3, ∫ y : R3, ρ₁ x * ρ₁ y / ‖x - y‖ =
      ∫ x : R3, ∫ y : R3, ρ₂ x * ρ₂ y / ‖x - y‖ := by
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    refine integral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [hx, hy]
  rw [h53, hdiv, hD]

private lemma hasCompactSupport_scaledRadialWindow_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasCompactSupport (fun x : R3 ↦ PotentialTheory.scaledRadialWindow ℓ x ^ 2) :=
  (PotentialTheory.hasCompactSupport_scaledRadialWindow hℓ).comp_left (g := fun t : ℝ ↦ t ^ 2)
    (by norm_num)

private lemma integrable_scaledRadialWindow_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun x : R3 ↦ PotentialTheory.scaledRadialWindow ℓ x ^ 2) volume :=
  ((PotentialTheory.continuous_scaledRadialWindow ℓ).pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_scaledRadialWindow_sq hℓ)

private lemma convolution_window_eq {ℓ : ℝ} (ρ : R3 → ℝ) (y : R3) :
    ∫ u : R3, ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 =
      ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x := by
  have h1 := MeasureTheory.integral_sub_left_eq_self
    (fun u : R3 ↦ ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2) (volume : Measure R3) y
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, mul_comm]

private lemma measurePreserving_shear_sub :
    MeasurePreserving (fun p : R3 × R3 ↦ (p.1 - p.2, p.2))
      ((volume : Measure R3).prod volume) ((volume : Measure R3).prod volume) := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop)),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x : R3 ↦ (x, y)) ⁻¹' ((fun p : R3 × R3 ↦ (p.1 - p.2, p.2)) ⁻¹' s) =
      (fun x : R3 ↦ x - y) ⁻¹' ((fun x : R3 ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure R3) y).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

private lemma convolution_window_integrable_and_integral {ℓ : ℝ} (hℓ : 0 < ℓ) {ρ : R3 → ℝ}
    (hρ_int : Integrable ρ volume) :
    Integrable (fun y : R3 ↦ ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x)
      volume ∧
    (∫ y : R3, ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x) =
      ∫ x : R3, ρ x := by
  have hφ_int := integrable_scaledRadialWindow_sq hℓ
  have hprod : Integrable
      (fun p : R3 × R3 ↦ ρ (p.1 - p.2) * PotentialTheory.scaledRadialWindow ℓ p.2 ^ 2)
      ((volume : Measure R3).prod volume) :=
    measurePreserving_shear_sub.integrable_comp_of_integrable (hρ_int.mul_prod hφ_int)
  have heq : (fun y : R3 ↦ ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x) =
      fun y : R3 ↦ ∫ u : R3, ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 := by
    ext y; exact (convolution_window_eq ρ y).symm
  rw [heq]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [← integral_prod _ hprod, integral_prod_symm _ hprod]
  have hinner (u : R3) :
      ∫ y : R3, ρ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 =
        (∫ y : R3, ρ y) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 := by
    rw [integral_mul_const, integral_sub_right_eq_self]
  simp_rw [hinner, integral_const_mul, PotentialTheory.integral_scaledRadialWindow_sq hℓ, mul_one]

/-- **Newton-shell Coulomb lower bound for radial-window convolutions**: for any $\ell > 0$ and
nonnegative $\rho \in L^1(\mathbb{R}^3)$ with $\rho / \|\cdot\| \in L^1(\mathbb{R}^3)$, the
smeared density $\tilde{\rho}(y) = \int g_\ell(y - x)^2 \rho(x)\,dx$ satisfies
$$\int_{\|x\| \ge \ell} \frac{\rho(x)}{\|x\|}\,dx
  \le \int_{\mathbb{R}^3} \frac{\tilde{\rho}(y)}{\|y\|}\,dy.$$ -/
theorem integral_conv_window_div_norm_ge {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_div : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ x / ‖x‖) volume) :
    let ρtilde : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
      ∫ x : EuclideanSpace ℝ (Fin 3), PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ρtilde y / ‖y‖) volume ∧
    ∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) ℓ)ᶜ, ρ x / ‖x‖ ≤
      ∫ y : EuclideanSpace ℝ (Fin 3), ρtilde y / ‖y‖ := by
  intro ρtilde
  have hρt_nn (y : R3) : 0 ≤ ρtilde y :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hρ_nn x)
  have hφ_int := integrable_scaledRadialWindow_sq hℓ
  have hprod : Integrable
      (fun p : R3 × R3 ↦ PotentialTheory.scaledRadialWindow ℓ (p.1 - p.2) ^ 2 * ρ p.2)
      ((volume : Measure R3).prod volume) := by
    have h1 : Integrable
        (fun p : R3 × R3 ↦ ρ (p.1 - p.2) * PotentialTheory.scaledRadialWindow ℓ p.2 ^ 2)
        ((volume : Measure R3).prod volume) :=
      measurePreserving_shear_sub.integrable_comp_of_integrable (hρ_int.mul_prod hφ_int)
    have hmp : MeasurePreserving (fun p : R3 × R3 ↦ (p.1, p.1 - p.2))
        ((volume : Measure R3).prod volume) ((volume : Measure R3).prod volume) := by
      refine ⟨by fun_prop, ?_⟩
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop)),
        Measure.prod_apply hs]
      refine lintegral_congr fun x ↦ ?_
      have hpre : Prod.mk x ⁻¹' ((fun p : R3 × R3 ↦ (p.1, p.1 - p.2)) ⁻¹' s) =
          (fun y : R3 ↦ x - y) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
      rw [hpre]
      have hsub : MeasurePreserving (fun y : R3 ↦ x - y) volume volume := by
        simpa only [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure R3) x).comp
            (Measure.measurePreserving_neg (volume : Measure R3))
      exact hsub.measure_preimage
        (hs.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
    have h2 := hmp.integrable_comp_of_integrable h1
    refine h2.congr (ae_of_all _ fun p ↦ ?_)
    simp only [Function.comp_apply, sub_sub_cancel, mul_comm]
  have hF_meas : AEMeasurable (fun p : R3 × R3 ↦
      ENNReal.ofReal (PotentialTheory.scaledRadialWindow ℓ (p.1 - p.2) ^ 2 * ρ p.2 / ‖p.1‖))
      ((volume : Measure R3).prod volume) := by
    have hnorm : Measurable (fun p : R3 × R3 ↦ ‖p.1‖) := by fun_prop
    exact (hprod.aemeasurable.div hnorm.aemeasurable).ennreal_ofReal
  have hinner_eq (x : R3) :
      (∫⁻ y : R3, ENNReal.ofReal
          (PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x / ‖y‖)) =
        ENNReal.ofReal (ρ x) *
          ∫⁻ u : R3, ENNReal.ofReal
            (PotentialTheory.scaledRadialWindow ℓ u ^ 2 / ‖u - (-x)‖) := by
    have hshift := lintegral_add_right_eq_self (μ := (volume : Measure R3))
      (fun u : R3 ↦ ENNReal.ofReal
        (PotentialTheory.scaledRadialWindow ℓ (u - x) ^ 2 * ρ x / ‖u‖)) x
    rw [← hshift]
    have hrew (u : R3) :
        ENNReal.ofReal (PotentialTheory.scaledRadialWindow ℓ (u + x - x) ^ 2 * ρ x / ‖u + x‖) =
          ENNReal.ofReal (ρ x) *
            ENNReal.ofReal (PotentialTheory.scaledRadialWindow ℓ u ^ 2 / ‖u - (-x)‖) := by
      rw [add_sub_cancel_right, sub_neg_eq_add, ← ENNReal.ofReal_mul (hρ_nn x)]
      congr 1; ring
    simp_rw [hrew]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hslice_int (x : R3) :
      Integrable (fun u : R3 ↦ PotentialTheory.scaledRadialWindow ℓ u ^ 2 / ‖u - (-x)‖) volume := by
    obtain ⟨M, hM⟩ :=
      ((PotentialTheory.continuous_scaledRadialWindow ℓ).pow 2).bounded_above_of_compact_support
        (hasCompactSupport_scaledRadialWindow_sq hℓ)
    have hM' (u : R3) : PotentialTheory.scaledRadialWindow ℓ u ^ 2 ≤ M := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hM u
    have hsupp : ∀ u, ‖u‖ ≥ ℓ →
        PotentialTheory.scaledRadialWindow ℓ u ^ 2 / ‖u - (-x)‖ = 0 := by
      intro u hu
      rw [PotentialTheory.scaledRadialWindow_eq_zero_of_le hℓ hu, zero_pow (by decide), zero_div]
    have hind : (fun u : R3 ↦ PotentialTheory.scaledRadialWindow ℓ u ^ 2 / ‖u - (-x)‖) =
        (ball (0 : R3) ℓ).indicator
          (fun u ↦ PotentialTheory.scaledRadialWindow ℓ u ^ 2 / ‖u - (-x)‖) := by
      ext u
      by_cases hu : u ∈ ball (0 : R3) ℓ
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu]
        rw [mem_ball, dist_zero_right, not_lt] at hu
        exact hsupp u hu
    rw [hind, integrable_indicator_iff isOpen_ball.measurableSet]
    have hdom : IntegrableOn (fun u : R3 ↦ M * ‖u - (-x)‖⁻¹) (ball (0 : R3) ℓ) volume :=
      (PotentialTheory.integrable_inv_norm_sub_ball ℓ (-x)).const_mul M
    refine hdom.mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact (((PotentialTheory.continuous_scaledRadialWindow ℓ).pow 2).measurable.div
        (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable.restrict
    · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _)), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hM' u) (inv_nonneg.mpr (norm_nonneg _))
  have hinner_val_le : ∀ᵐ x : R3,
      (∫⁻ y : R3, ENNReal.ofReal
          (PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x / ‖y‖)) ≤
        ENNReal.ofReal (ρ x / ‖x‖) := by
    have hne0 : ∀ᵐ x : R3, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with x hx
    rw [hinner_eq x,
      ← ofReal_integral_eq_lintegral_ofReal (hslice_int x)
        (ae_of_all _ fun u ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (hρ_nn x), div_eq_mul_inv]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hρ_nn x))
    have hle := PotentialTheory.integral_scaledRadialWindow_sq_div_norm_sub_le hℓ
      (neg_ne_zero.mpr hx)
    simpa [norm_neg] using hle
  have hlint_eq :
      (∫⁻ y : R3, ENNReal.ofReal (ρtilde y / ‖y‖)) =
        ∫⁻ x : R3, ∫⁻ y : R3,
          ENNReal.ofReal (PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x / ‖y‖) := by
    have hrow : ∀ᵐ y : R3,
        ENNReal.ofReal (ρtilde y / ‖y‖) =
          ∫⁻ x : R3,
            ENNReal.ofReal (PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x / ‖y‖) := by
      filter_upwards [hprod.prod_right_ae] with y hy
      dsimp only [ρtilde]
      rw [← integral_div,
        ofReal_integral_eq_lintegral_ofReal (hy.div_const ‖y‖)
          (ae_of_all _ fun x ↦ div_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn x)) (norm_nonneg _))]
    rw [lintegral_congr_ae hrow, lintegral_lintegral_swap hF_meas]
  have hρt_div_int : Integrable (fun y : R3 ↦ ρtilde y / ‖y‖) volume := by
    have hρt_int := (convolution_window_integrable_and_integral hℓ hρ_int).1
    refine ⟨(hρt_int.aemeasurable.div continuous_norm.measurable.aemeasurable).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ div_nonneg (hρt_nn y) (norm_nonneg _)),
      hlint_eq]
    calc (∫⁻ x : R3, ∫⁻ y : R3,
            ENNReal.ofReal (PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρ x / ‖y‖))
        ≤ ∫⁻ x : R3, ENNReal.ofReal (ρ x / ‖x‖) := lintegral_mono_ae hinner_val_le
      _ < ∞ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hρ_div
            (ae_of_all _ fun x ↦ div_nonneg (hρ_nn x) (norm_nonneg _))]
          exact ENNReal.ofReal_lt_top
  refine ⟨hρt_div_int, ?_⟩
  have hge_compl :
      (∫⁻ x in (ball (0 : R3) ℓ)ᶜ, ENNReal.ofReal (ρ x / ‖x‖)) ≤
        ∫⁻ y : R3, ENNReal.ofReal (ρtilde y / ‖y‖) := by
    rw [hlint_eq, ← lintegral_indicator isOpen_ball.measurableSet.compl]
    refine lintegral_mono_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ (ball (0 : R3) ℓ)ᶜ
    · rw [indicator_of_mem hx, hinner_eq x]
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
      rw [← ofReal_integral_eq_lintegral_ofReal (hslice_int x)
          (ae_of_all _ fun u ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)),
        PotentialTheory.integral_scaledRadialWindow_sq_div_norm_sub_eq hℓ
          (by simpa [norm_neg] using hx),
        norm_neg, ← ENNReal.ofReal_mul (hρ_nn x), ← div_eq_mul_inv]
    · rw [indicator_of_notMem hx]
      exact zero_le
  rw [← ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun y ↦ div_nonneg (hρt_nn y) (norm_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hρ_div.integrableOn
      (ae_of_all _ fun x ↦ div_nonneg (hρ_nn x) (norm_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hρt_div_int
      (ae_of_all _ fun y ↦ div_nonneg (hρt_nn y) (norm_nonneg _))]
  exact hge_compl

private lemma integrable_directCoulomb_of_bdd_compactSupport {ρ : R3 → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_le : ∀ x, ρ x ≤ M) (hρ_supp : ∀ x, R ≤ ‖x‖ → ρ x = 0) :
    Integrable (fun p : R3 × R3 ↦ ρ p.1 * ρ p.2 / ‖p.1 - p.2‖)
      ((volume : Measure R3).prod volume) := by
  have hm : Measurable (fun p : R3 × R3 ↦ ρ p.1 * ρ p.2 / ‖p.1 - p.2‖) :=
    ((hρ_meas.comp measurable_fst).mul (hρ_meas.comp measurable_snd)).div
      (continuous_fst.sub continuous_snd).norm.measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun p ↦ div_nonneg (mul_nonneg (hρ_nn _) (hρ_nn _)) (norm_nonneg _)),
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have hinner (x : R3) :
      (∫⁻ y : R3, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖)) ≤
        (ball (0 : R3) R).indicator
          (fun _ ↦ ENNReal.ofReal (M ^ 2 * (2 * Real.pi * R ^ 2))) x := by
    by_cases hx : x ∈ ball (0 : R3) R
    · rw [indicator_of_mem hx]
      have hsub_int : Integrable (fun y : R3 ↦ M ^ 2 * (ball (0 : R3) R).indicator
          (fun z ↦ ‖z - x‖⁻¹) y) volume :=
        ((PotentialTheory.integrable_inv_norm_sub_ball R x).integrable_indicator
          isOpen_ball.measurableSet).const_mul (M ^ 2)
      have hdom (y : R3) : ENNReal.ofReal (ρ x * ρ y / ‖x - y‖) ≤
          ENNReal.ofReal (M ^ 2 * (ball (0 : R3) R).indicator (fun z ↦ ‖z - x‖⁻¹) y) := by
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hy : y ∈ ball (0 : R3) R
        · rw [indicator_of_mem hy, div_eq_mul_inv, norm_sub_rev x y]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [hρ_nn x, hρ_nn y, hρ_le x, hρ_le y]) (inv_nonneg.mpr (norm_nonneg _))
        · rw [indicator_of_notMem hy, mul_zero]
          rw [mem_ball, dist_zero_right, not_lt] at hy
          rw [hρ_supp y hy, mul_zero, zero_div]
      calc (∫⁻ y : R3, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖))
          ≤ ∫⁻ y : R3, ENNReal.ofReal
              (M ^ 2 * (ball (0 : R3) R).indicator (fun z ↦ ‖z - x‖⁻¹) y) := lintegral_mono hdom
        _ = ENNReal.ofReal (∫ y : R3,
              M ^ 2 * (ball (0 : R3) R).indicator (fun z ↦ ‖z - x‖⁻¹) y) :=
            (ofReal_integral_eq_lintegral_ofReal hsub_int
              (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg M)
                (indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) y))).symm
        _ ≤ ENNReal.ofReal (M ^ 2 * (2 * Real.pi * R ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul, integral_indicator isOpen_ball.measurableSet,
              PotentialTheory.integral_inv_norm_sub_ball_eq hR x]
            rw [mem_ball, dist_zero_right] at hx
            simp only [hx.le, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
            have hpi := Real.pi_pos
            nlinarith [sq_nonneg ‖x‖]
    · rw [indicator_of_notMem hx]
      rw [mem_ball, dist_zero_right, not_lt] at hx
      simp [hρ_supp x hx]
  calc (∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖))
      ≤ ∫⁻ x : R3, (ball (0 : R3) R).indicator
          (fun _ ↦ ENNReal.ofReal (M ^ 2 * (2 * Real.pi * R ^ 2))) x := lintegral_mono hinner
    _ = ENNReal.ofReal (M ^ 2 * (2 * Real.pi * R ^ 2)) * volume (ball (0 : R3) R) := by
        rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end Helpers

/-! ### 2. Berezin–Lieb Upper Bound for the Hartree–Fock Ground State Energy -/

section UpperBound

/-- **Semiclassical Berezin–Lieb upper bound for Hartree–Fock**: for every fixed spin multiplicity
$q \ge 1$ and every $\varepsilon > 0$, eventually as $Z \to \infty$,
$$E_{\mathrm{HF}}(q, Z) \le \Bigl(\frac{q}{2}\Bigr)^{2/3} Z^{7/3}
  \bigl(e_{\mathrm{TF}} + \varepsilon\bigr).$$ -/
theorem hartreeFockGroundStateEnergy_upper_bound {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Z : ℕ in Filter.atTop,
      LiebThirring.hartreeFockGroundStateEnergy q Z ≤
        ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) *
          (LiebThirring.thomasFermiHydrogenEnergy + ε) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq2_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  obtain ⟨M, R, ρ₀, hM_pos, hR_pos, hρ₀_tf, hρ₀_le, hρ₀_supp, hρ₀_en⟩ :=
    exists_bounded_compactSupport_thomasFermi_near_minimizer (show 0 < ε / 2 by linarith)
  rcases (LiebThirring.isThomasFermiDensity_iff 1 ρ₀).mp hρ₀_tf with
    ⟨hρ₀_nn, hρ₀_int, hρ₀53_int, hρ₀_mass⟩
  let ρ₁ : R3 → ℝ :=
    (ball (0 : R3) R).indicator (fun x ↦ max 0 (min M (hρ₀_int.aestronglyMeasurable.mk ρ₀ x)))
  have hρ₁_meas : Measurable ρ₁ :=
    (measurable_const.max (measurable_const.min
      hρ₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable)).indicator
      isOpen_ball.measurableSet
  have hρ₁_nn (x : R3) : 0 ≤ ρ₁ x := by
    dsimp only [ρ₁]
    by_cases hx : x ∈ ball (0 : R3) R
    · rw [indicator_of_mem hx]; exact le_max_left _ _
    · rw [indicator_of_notMem hx]
  have hρ₁_le (x : R3) : ρ₁ x ≤ M := by
    dsimp only [ρ₁]
    by_cases hx : x ∈ ball (0 : R3) R
    · rw [indicator_of_mem hx]; exact max_le hM_pos.le (min_le_left _ _)
    · rw [indicator_of_notMem hx]; exact hM_pos.le
  have hρ₁_supp (x : R3) (hx : R ≤ ‖x‖) : ρ₁ x = 0 := by
    dsimp only [ρ₁]
    rw [indicator_of_notMem (by rw [mem_ball, dist_zero_right, not_lt]; exact hx)]
  have hρ₁_ae : ρ₁ =ᵐ[volume] ρ₀ := by
    filter_upwards [hρ₀_int.aestronglyMeasurable.ae_eq_mk] with x hx
    dsimp only [ρ₁]
    by_cases hxb : x ∈ ball (0 : R3) R
    · rw [indicator_of_mem hxb, ← hx, min_eq_right (hρ₀_le x), max_eq_right (hρ₀_nn x)]
    · rw [indicator_of_notMem hxb]
      rw [mem_ball, dist_zero_right, not_lt] at hxb
      exact (hρ₀_supp x hxb).symm
  have hρ₁_int : Integrable ρ₁ volume := hρ₀_int.congr hρ₁_ae.symm
  have hρ₁53_int : Integrable (fun x : R3 ↦ ρ₁ x ^ (5 / 3 : ℝ)) volume :=
    hρ₀53_int.congr (hρ₁_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hρ₁_mass : ∫ x : R3, ρ₁ x ≤ 1 := by
    rw [integral_congr_ae hρ₁_ae]; exact hρ₀_mass
  have hρ₁_en : LiebThirring.thomasFermiEnergy 1 ρ₁ ≤
      LiebThirring.thomasFermiHydrogenEnergy + ε / 2 := by
    rw [thomasFermiEnergy_congr_ae hρ₁_ae]; exact hρ₀_en
  let C_err : ℝ := (11 / 2 : ℝ) + 2 * Real.pi * ((q : ℝ) / 2) ^ 2 * M
  have hC_err_pos : 0 < C_err := by have := Real.pi_pos; positivity
  let thresh : ℝ := C_err / (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (ε / 2))
  let N₀ : ℕ := max 1 (Nat.ceil (thresh ^ 3) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun Z hZ ↦ ?_⟩
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hZ
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := lt_of_lt_of_le zero_lt_one hZ1
  let α : ℝ := ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα3 : α ^ 3 = ((q : ℝ) / 2) ^ 2 * (Z : ℝ) := by
    dsimp only [α]
    rw [mul_pow, ← Real.rpow_natCast (((q : ℝ) / 2) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_natCast ((Z : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul hq2_pos.le, ← Real.rpow_mul hZ_pos.le]
    norm_num
  let ρZ : R3 → ℝ := fun x ↦ (Z : ℝ) * α ^ 3 * ρ₁ (α • x)
  have hρZ_meas : Measurable ρZ :=
    measurable_const.mul (hρ₁_meas.comp (measurable_const_smul α))
  have hρZ_nn (x : R3) : 0 ≤ ρZ x := mul_nonneg (by positivity) (hρ₁_nn _)
  have hρZ_le (x : R3) : ρZ x ≤ (Z : ℝ) * α ^ 3 * M :=
    mul_le_mul_of_nonneg_left (hρ₁_le _) (by positivity)
  have hρZ_supp (x : R3) (hx : R / α ≤ ‖x‖) : ρZ x = 0 := by
    dsimp only [ρZ]
    have hax : R ≤ ‖α • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact (div_le_iff₀ hα_pos).mp hx |>.trans_eq (mul_comm _ _)
    rw [hρ₁_supp _ hax, mul_zero]
  have hρZ_int : Integrable ρZ volume := (hρ₁_int.comp_smul hα_pos.ne').const_mul _
  have hρZ_int_val : ∫ x : R3, ρZ x = (Z : ℝ) * ∫ u : R3, ρ₁ u := by
    dsimp only [ρZ]
    rw [integral_const_mul, Measure.integral_comp_smul volume ρ₁ α]
    have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    rw [hfin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hα_pos 3))]
    field_simp [hα_pos.ne']
  have hρZ_mass : ∫ x : R3, ρZ x ≤ (Z : ℝ) := by
    rw [hρZ_int_val]
    calc (Z : ℝ) * ∫ u : R3, ρ₁ u ≤ (Z : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ₁_mass hZ_pos.le
      _ = (Z : ℝ) := mul_one _
  have hρZ53_int : Integrable (fun x : R3 ↦ ρZ x ^ (5 / 3 : ℝ)) volume := by
    have heq : (fun x : R3 ↦ ρZ x ^ (5 / 3 : ℝ)) =
        fun x ↦ ((Z : ℝ) * α ^ 3) ^ (5 / 3 : ℝ) * ρ₁ (α • x) ^ (5 / 3 : ℝ) := by
      ext x; exact Real.mul_rpow (by positivity) (hρ₁_nn _)
    rw [heq]
    exact (hρ₁53_int.comp_smul hα_pos.ne').const_mul _
  have hρZ_tf : LiebThirring.IsThomasFermiDensity (Z : ℝ) ρZ :=
    (LiebThirring.isThomasFermiDensity_iff (Z : ℝ) ρZ).mpr ⟨hρZ_nn, hρZ_int, hρZ53_int, hρZ_mass⟩
  have hscale := (thomasFermi_scaling_eq hq hZ_pos hρZ_tf).2
  have hρt_eq : (fun x : R3 ↦ (Z : ℝ)⁻¹ * α ^ (-3 : ℝ) * ρZ (α⁻¹ • x)) = ρ₁ := by
    ext x
    dsimp only [ρZ]
    rw [smul_inv_smul₀ hα_pos.ne', Real.rpow_neg hα_pos.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hZ_pos.ne', hα_pos.ne']
  rw [hρt_eq] at hscale
  let pF : R3 → ℝ := fun x ↦ ((6 * Real.pi ^ 2 / (q : ℝ)) * ρZ x) ^ (1 / 3 : ℝ)
  have hpF_meas : Measurable pF := (measurable_const.mul hρZ_meas).pow_const _
  have hpF_nn (x : R3) : 0 ≤ pF x := Real.rpow_nonneg (mul_nonneg (by positivity) (hρZ_nn x)) _
  let pMax : ℝ := ((6 * Real.pi ^ 2 / (q : ℝ)) * ((Z : ℝ) * α ^ 3 * M)) ^ (1 / 3 : ℝ) + 1
  have hpMax_pos : 0 < pMax := by positivity
  have hpF_lt (x : R3) : pF x < pMax := by
    have h1 : pF x ≤ ((6 * Real.pi ^ 2 / (q : ℝ)) * ((Z : ℝ) * α ^ 3 * M)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg (by positivity) (hρZ_nn x))
        (mul_le_mul_of_nonneg_left (hρZ_le x) (by positivity)) (by norm_num)
    linarith
  let Ω : Set (R3 × R3) := {z : R3 × R3 | ‖z.2‖ < pF z.1}
  have hΩ_meas : MeasurableSet Ω :=
    measurableSet_lt (continuous_snd.norm.measurable) (hpF_meas.comp measurable_fst)
  have hΩ_sub : Ω ⊆ ball (0 : R3) (R / α) ×ˢ ball (0 : R3) pMax := by
    rintro ⟨x, p⟩ hxp
    simp only [Ω, mem_ofPred_eq] at hxp
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      by_contra hge
      push Not at hge
      have h0 : pF x = 0 := by
        dsimp only [pF]
        rw [hρZ_supp x hge, mul_zero, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
      rw [h0] at hxp
      linarith [norm_nonneg p]
    · rw [mem_ball, dist_zero_right]
      exact hxp.trans (hpF_lt x)
  have hfin_box : volume (ball (0 : R3) (R / α) ×ˢ ball (0 : R3) pMax) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hΩ_fin : (volume : Measure (R3 × R3)) Ω < ∞ :=
    (measure_mono hΩ_sub).trans_lt hfin_box
  have hΩ_kin : IntegrableOn (fun z : R3 × R3 ↦ ‖z.2‖ ^ 2) Ω volume := by
    refine IntegrableOn.mono_set ?_ hΩ_sub
    refine (integrableOn_const (C := pMax ^ 2) (hs := hfin_box.ne)).mono'
      (continuous_snd.norm.pow 2).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)).mono ?_
    rintro ⟨x, p⟩ ⟨_, hp⟩
    rw [mem_ball, dist_zero_right] at hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg p) hp.le 2
  let ℓ : ℝ := (Z : ℝ) ^ (-(1 / 2 : ℝ))
  have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hZ_pos _
  have hℓ_sq : ℓ ^ 2 = (Z : ℝ)⁻¹ := by
    dsimp only [ℓ]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZ_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  let Γ := Spectral.spinBerezinLiebOp q (Spectral.scaledRadialWindowLp ℓ hℓ_pos) Ω
  obtain ⟨hΓ_adm, hΓ_tr, hΓ_ρ, hΓ_kin⟩ :=
    Spectral.spinBerezinLiebOp_scaledRadialWindow_admissible q hℓ_pos hΩ_meas hΩ_fin hΩ_kin
  have hc2pi_eq : (2 * Real.pi) ^ (-3 : ℝ) = (8 * Real.pi ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  have hpF3 (x : R3) : pF x ^ 3 = (6 * Real.pi ^ 2 / (q : ℝ)) * ρZ x := by
    dsimp only [pF]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (mul_nonneg (by positivity) (hρZ_nn x))]
    norm_num
  have hvol_slice (x : R3) :
      (q : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) *
        (volume : Measure R3).real (ball (0 : R3) (pF x))) = ρZ x := by
    rw [volume_ball_R3_real (hpF_nn x), hpF3 x, hc2pi_eq]
    have hpi := Real.pi_pos
    field_simp [hq_pos.ne', hpi.ne']
    ring
  have hΩ_vol : (q : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) * (volume : Measure (R3 × R3)).real Ω) =
      ∫ x : R3, ρZ x := by
    have hind_int : Integrable (Ω.indicator (fun _ : R3 × R3 ↦ (1 : ℝ)))
        ((volume : Measure R3).prod volume) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hΩ_fin.ne)).integrable_indicator hΩ_meas
    have hvol_eq : (volume : Measure (R3 × R3)).real Ω =
        ∫ z : R3 × R3, Ω.indicator (fun _ ↦ (1 : ℝ)) z ∂(volume.prod volume) := by
      rw [Measure.volume_eq_prod, integral_indicator_const (1 : ℝ) hΩ_meas, smul_eq_mul, mul_one]
    rw [hvol_eq, integral_prod _ hind_int]
    have hslice (x : R3) :
        (∫ p : R3, Ω.indicator (fun _ : R3 × R3 ↦ (1 : ℝ)) (x, p)) =
          (volume : Measure R3).real (ball (0 : R3) (pF x)) := by
      have hset : (fun p : R3 ↦ Ω.indicator (fun _ : R3 × R3 ↦ (1 : ℝ)) (x, p)) =
          (ball (0 : R3) (pF x)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext p
        by_cases hp : ‖p‖ < pF x
        · simp [Ω, hp, mem_ball, dist_zero_right]
        · simp [Ω, hp, mem_ball, dist_zero_right]
      rw [hset, integral_indicator_const (1 : ℝ) isOpen_ball.measurableSet, smul_eq_mul, mul_one]
    simp_rw [hslice, ← integral_const_mul, ← mul_assoc, mul_assoc (q : ℝ)]
    exact integral_congr_ae (ae_of_all _ hvol_slice)
  have hΓ_pb : LiebThirring.IsParticleBoundedDensityMatrix (Z : ℝ) Γ :=
    (LiebThirring.isParticleBoundedDensityMatrix_iff (Z : ℝ) Γ).mpr
      ⟨hΓ_adm, by rw [hΓ_tr, hΩ_vol]; exact hρZ_mass⟩
  let ρtilde : R3 → ℝ := fun y ↦
    ∫ x : R3, PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρZ x
  have hΓ_ρ_eq : LiebThirring.spinOneBodyDensity Γ =ᵐ[volume] ρtilde := by
    refine hΓ_ρ.trans (ae_of_all _ fun y ↦ ?_)
    have hfn_int : Integrable (Ω.indicator (fun z : R3 × R3 ↦
        PotentialTheory.scaledRadialWindow ℓ (y - z.1) ^ 2))
        ((volume : Measure R3).prod volume) := by
      obtain ⟨W, hW⟩ :=
        ((PotentialTheory.continuous_scaledRadialWindow ℓ).pow 2).bounded_above_of_compact_support
          (hasCompactSupport_scaledRadialWindow_sq hℓ_pos)
      have hW' (u : R3) : PotentialTheory.scaledRadialWindow ℓ u ^ 2 ≤ W := by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using hW u
      refine ((integrableOn_const (C := W) (hs := hΩ_fin.ne)).integrable_indicator hΩ_meas).mono'
        ((((PotentialTheory.continuous_scaledRadialWindow ℓ).comp
          (continuous_const.sub continuous_fst)).pow 2).aestronglyMeasurable.indicator hΩ_meas)
        (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ Ω
      · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
        exact hW' _
      · simp [hz]
    dsimp only
    rw [← integral_indicator hΩ_meas, Measure.volume_eq_prod, integral_prod _ hfn_int]
    have hslice (x : R3) :
        (∫ p : R3, Ω.indicator (fun z : R3 × R3 ↦
            PotentialTheory.scaledRadialWindow ℓ (y - z.1) ^ 2) (x, p)) =
          PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 *
            (volume : Measure R3).real (ball (0 : R3) (pF x)) := by
      have hset : (fun p : R3 ↦ Ω.indicator (fun z : R3 × R3 ↦
          PotentialTheory.scaledRadialWindow ℓ (y - z.1) ^ 2) (x, p)) =
          (ball (0 : R3) (pF x)).indicator (fun _ ↦
            PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2) := by
        ext p
        by_cases hp : ‖p‖ < pF x
        · simp [Ω, hp, mem_ball, dist_zero_right]
        · simp [Ω, hp, mem_ball, dist_zero_right]
      rw [hset, integral_indicator_const _ isOpen_ball.measurableSet, smul_eq_mul, mul_comm]
    simp_rw [hslice, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h1 := hvol_slice x
    calc (q : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) *
            (PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 *
              (volume : Measure R3).real (ball (0 : R3) (pF x))))
        = PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 *
            ((q : ℝ) * ((2 * Real.pi) ^ (-3 : ℝ) *
              (volume : Measure R3).real (ball (0 : R3) (pF x)))) := by ring
      _ = PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 * ρZ x := by rw [h1]
  have hΓ_kin_eq : LiebThirring.spinKineticEnergy Γ =
      (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
          (∫ x : R3, ρZ x ^ (5 / 3 : ℝ)) +
        (11 / (2 * ℓ ^ 2)) * ∫ x : R3, ρZ x := by
    rw [hΓ_kin]
    have hterm2 : (q : ℝ) * ((11 / (2 * ℓ ^ 2)) *
        ((2 * Real.pi) ^ (-3 : ℝ) * (volume : Measure (R3 × R3)).real Ω)) =
        (11 / (2 * ℓ ^ 2)) * ∫ x : R3, ρZ x := by
      rw [← hΩ_vol]; ring
    have hterm1 : (q : ℝ) * ((1 / 2 : ℝ) *
        ((2 * Real.pi) ^ (-3 : ℝ) * ∫ z in Ω, ‖z.2‖ ^ 2)) =
        (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
          ∫ x : R3, ρZ x ^ (5 / 3 : ℝ) := by
      have hind_kin : Integrable (Ω.indicator (fun z : R3 × R3 ↦ ‖z.2‖ ^ 2))
          ((volume : Measure R3).prod volume) := hΩ_kin.integrable_indicator hΩ_meas
      rw [← integral_indicator hΩ_meas, Measure.volume_eq_prod, integral_prod _ hind_kin]
      have hslice (x : R3) :
          (∫ p : R3, Ω.indicator (fun z : R3 × R3 ↦ ‖z.2‖ ^ 2) (x, p)) =
            (4 / 5 : ℝ) * Real.pi * pF x ^ 5 := by
        have hset : (fun p : R3 ↦ Ω.indicator (fun z : R3 × R3 ↦ ‖z.2‖ ^ 2) (x, p)) =
            (ball (0 : R3) (pF x)).indicator (fun p : R3 ↦ ‖p‖ ^ 2) := by
          ext p
          by_cases hp : ‖p‖ < pF x
          · simp [Ω, hp, mem_ball, dist_zero_right]
          · simp [Ω, hp, mem_ball, dist_zero_right]
        rw [hset, integral_indicator isOpen_ball.measurableSet,
          integral_norm_sq_ball_R3 (hpF_nn x)]
      simp_rw [hslice, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hpF5 : pF x ^ 5 =
          (6 * Real.pi ^ 2 / (q : ℝ)) ^ (5 / 3 : ℝ) * ρZ x ^ (5 / 3 : ℝ) := by
        dsimp only [pF]
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (mul_nonneg (by positivity) (hρZ_nn x)),
          show (1 / 3 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 3 by norm_num,
          Real.mul_rpow (by positivity) (hρZ_nn x)]
      have h653 : (6 * Real.pi ^ 2 / (q : ℝ)) ^ (5 / 3 : ℝ) =
          (6 * Real.pi ^ 2 / (q : ℝ)) * (6 * Real.pi ^ 2 / (q : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
      have hconst : (6 * Real.pi ^ 2 / (q : ℝ)) ^ (2 / 3 : ℝ) =
          (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      dsimp only
      rw [hpF5, h653, hconst, hc2pi_eq, LiebThirring.thomasFermiKineticConst_def]
      have hpi := Real.pi_pos
      field_simp [hq_pos.ne', hpi.ne']
      ring
    linarith [hterm1, hterm2]
  have hD_le : LiebThirring.directCoulombEnergy (LiebThirring.spinOneBodyDensity Γ) ≤
      LiebThirring.directCoulombEnergy ρZ := by
    rw [directCoulombEnergy_congr_ae hΓ_ρ_eq]
    have hD_int := integrable_directCoulomb_of_bdd_compactSupport (by positivity)
      (div_pos hR_pos hα_pos) hρZ_meas hρZ_nn hρZ_le hρZ_supp
    have hconv_eq : ρtilde = fun y : R3 ↦
        ∫ u : R3, ρZ (y - u) * PotentialTheory.scaledRadialWindow ℓ u ^ 2 := by
      ext y; exact (convolution_window_eq ρZ y).symm
    rw [hconv_eq]
    exact PotentialTheory.directCoulombEnergy_conv_le hρZ_nn hρZ_int
      (fun u ↦ sq_nonneg _) (integrable_scaledRadialWindow_sq hℓ_pos)
      (PotentialTheory.integral_scaledRadialWindow_sq hℓ_pos) hD_int
  have hAtt_ge : LiebThirring.spinNuclearAttraction (Z : ℝ) Γ ≥
      (Z : ℝ) * (∫ x : R3, ρZ x / ‖x‖) - 2 * Real.pi * ((q : ℝ) / 2) ^ 2 * M * (Z : ℝ) ^ 2 := by
    have hρZ_div := hρZ_tf.integrable_div_norm
    have hge := (integral_conv_window_div_norm_ge hℓ_pos hρZ_nn hρZ_int hρZ_div).2
    have hball_bd : ∫ x in ball (0 : R3) ℓ, ρZ x / ‖x‖ ≤
        (Z : ℝ) * α ^ 3 * M * (2 * Real.pi * ℓ ^ 2) := by
      have hdom : IntegrableOn (fun x : R3 ↦ (Z : ℝ) * α ^ 3 * M * ‖x - 0‖⁻¹)
          (ball (0 : R3) ℓ) volume :=
        (PotentialTheory.integrable_inv_norm_sub_ball ℓ 0).const_mul _
      calc ∫ x in ball (0 : R3) ℓ, ρZ x / ‖x‖
          ≤ ∫ x in ball (0 : R3) ℓ, (Z : ℝ) * α ^ 3 * M * ‖x - 0‖⁻¹ := by
            refine setIntegral_mono_on hρZ_div.integrableOn hdom isOpen_ball.measurableSet ?_
            intro x _
            rw [sub_zero, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hρZ_le x) (inv_nonneg.mpr (norm_nonneg x))
        _ = (Z : ℝ) * α ^ 3 * M * (2 * Real.pi * ℓ ^ 2) := by
            rw [integral_const_mul, PotentialTheory.integral_inv_norm_sub_ball_eq hℓ_pos 0,
              norm_zero]
            simp only [hℓ_pos.le, ↓reduceIte]
            ring
    have hsplit := (integral_add_compl
      (isOpen_ball (x := (0 : R3)) (ε := ℓ)).measurableSet hρZ_div).symm
    have hΓ_att_eq : LiebThirring.spinNuclearAttraction (Z : ℝ) Γ =
        (Z : ℝ) * ∫ y : R3, ρtilde y / ‖y‖ := by
      rw [LiebThirring.spinNuclearAttraction_def]
      congr 1
      exact integral_congr_ae (hΓ_ρ_eq.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hΓ_att_eq]
    have hZball : (Z : ℝ) * ((Z : ℝ) * α ^ 3 * M * (2 * Real.pi * ℓ ^ 2)) =
        2 * Real.pi * ((q : ℝ) / 2) ^ 2 * M * (Z : ℝ) ^ 2 := by
      rw [hα3, hℓ_sq]
      field_simp [hZ_pos.ne']
    have hZge := mul_le_mul_of_nonneg_left hge hZ_pos.le
    have hZb := (mul_le_mul_of_nonneg_left hball_bd hZ_pos.le).trans_eq hZball
    have hZsplit : (Z : ℝ) * ∫ x : R3, ρZ x / ‖x‖ =
        (Z : ℝ) * (∫ x in ball (0 : R3) ℓ, ρZ x / ‖x‖) +
          (Z : ℝ) * (∫ x in (ball (0 : R3) ℓ)ᶜ, ρZ x / ‖x‖) := by
      rw [hsplit, mul_add]
    linarith [hZge, hZb, hZsplit]
  have hkin_err : (11 / (2 * ℓ ^ 2)) * ∫ x : R3, ρZ x ≤ (11 / 2 : ℝ) * (Z : ℝ) ^ 2 := by
    have h1 : 11 / (2 * ℓ ^ 2) = (11 / 2 : ℝ) * (Z : ℝ) := by
      rw [hℓ_sq]; field_simp [hZ_pos.ne']
    rw [h1]
    calc (11 / 2 : ℝ) * (Z : ℝ) * ∫ x : R3, ρZ x
        ≤ (11 / 2 : ℝ) * (Z : ℝ) * (Z : ℝ) := mul_le_mul_of_nonneg_left hρZ_mass (by positivity)
      _ = (11 / 2 : ℝ) * (Z : ℝ) ^ 2 := by ring
  have hHF_le_Γ : LiebThirring.hartreeFockGroundStateEnergy q Z ≤
      LiebThirring.hartreeFockEnergy (Z : ℝ) Γ := by
    rw [LiebThirring.hartreeFockGroundStateEnergy_def]
    exact csInf_le (LiebThirring.bddBelow_hartreeFockEnergy_image q (Nat.cast_nonneg Z))
      ⟨Γ, hΓ_pb, rfl⟩
  have hΓ_en : LiebThirring.hartreeFockEnergy (Z : ℝ) Γ ≤
      ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) *
        (LiebThirring.thomasFermiHydrogenEnergy + ε / 2) + C_err * (Z : ℝ) ^ 2 := by
    have hEx : 0 ≤ LiebThirring.exchangeEnergy Γ := LiebThirring.exchangeEnergy_nonneg Γ
    rw [LiebThirring.hartreeFockEnergy_def, hΓ_kin_eq]
    have hD_eq : LiebThirring.directCoulombEnergy ρZ =
        (1 / 2 : ℝ) * ∫ x : R3, ∫ y : R3, ρZ x * ρZ y / ‖x - y‖ :=
      LiebThirring.directCoulombEnergy_def ρZ
    have htf_bd : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) *
          LiebThirring.thomasFermiEnergy 1 ρ₁ ≤
        ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) *
          (LiebThirring.thomasFermiHydrogenEnergy + ε / 2) :=
      mul_le_mul_of_nonneg_left hρ₁_en (by positivity)
    dsimp only [C_err]
    linarith [hD_le, hD_eq, hAtt_ge, hkin_err, hscale, htf_bd, hEx]
  have hZ_large : thresh < (Z : ℝ) ^ (1 / 3 : ℝ) := by
    have hceil : thresh ^ 3 < (Z : ℝ) := by
      have h1 : thresh ^ 3 < (Nat.ceil (thresh ^ 3) + 1 : ℕ) := by
        have := Nat.le_ceil (thresh ^ 3)
        push_cast; linarith
      exact h1.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hZ))
    have hth_nn : 0 ≤ thresh := by positivity
    rw [← Real.rpow_natCast thresh 3] at hceil
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hth_nn 3) hceil (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul hth_nn, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hCerr_bd : C_err * (Z : ℝ) ^ 2 ≤
      ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) * (ε / 2) := by
    have h1 : C_err < ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (ε / 2) * (Z : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 := (div_lt_iff₀ (show 0 < ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * (ε / 2) by positivity)).mp
        hZ_large
      linarith
    have hZ73 : (Z : ℝ) ^ (7 / 3 : ℝ) = (Z : ℝ) ^ (1 / 3 : ℝ) * (Z : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (Z : ℝ) 2, ← Real.rpow_add hZ_pos]; norm_num
    rw [hZ73]
    have h2 := mul_le_mul_of_nonneg_right h1.le (sq_nonneg (Z : ℝ))
    linarith
  linarith [hHF_le_Γ, hΓ_en, hCerr_bd]

end UpperBound

end PaperLib.Variational

end
