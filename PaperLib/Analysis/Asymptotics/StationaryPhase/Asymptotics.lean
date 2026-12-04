/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Asymptotics.StationaryPhase.VanDerCorput
import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fresnel Sine Asymptotics and One-Dimensional Interior Stationary Phase

This module establishes quantitative Fresnel sine and cosine integral bounds and combines them with
the open-interval first-derivative Van der Corput estimate from
`PaperLib.Analysis.Asymptotics.StationaryPhase.VanDerCorput` to prove the one-dimensional interior
stationary phase theorem near a non-degenerate interior critical point:

- **Quantitative Fresnel sine and cosine asymptotics**
  (`PaperLib.Real.abs_integral_sin_sq_sub_le`, `PaperLib.Real.abs_integral_cos_sq_sub_le`,
  `PaperLib.Real.abs_integral_sin_sign_sq_sub_le`): extracting real and imaginary parts from the
  complex Fresnel tail bound `Complex.norm_integral_Icc_exp_I_mul_sq_sub_le` gives the $2 / m$ error
  bound around $\sqrt{\pi / 2}$ (and $\sigma \sqrt{\pi / 2}$ for $\sigma \in \{+1, -1\}$) for all
  $m > 0$.
- **One-dimensional interior stationary phase**
  (`PaperLib.Real.abs_integral_sin_stationaryPhase_sub_le`,
  `PaperLib.Real.isLittleO_integral_sin_stationaryPhase`,
  `PaperLib.Real.isLittleO_abs_integral_sin_stationaryPhase`): splitting $[a, b]$ at
  $x_0 \pm \varepsilon$ with $\varepsilon = r^{-7/16}$ bounds the outer intervals by
  $\frac{4}{\lambda} r^{-9/16}$ via the open-interval first-derivative Van der Corput theorem,
  bounds the cubic Taylor perturbation on $[x_0 - \varepsilon, x_0 + \varepsilon]$ by
  $\frac{M}{2} r^{-3/4}$, and evaluates the quadratic model to within
  $\frac{4}{\lambda} r^{-9/16}$, yielding both the explicit finite-$r$ error bound and the signed
  and unsigned $o(r^{-1/2})$ asymptotics.
- **Bounded third derivative and $C^3$ corollaries**
  (`PaperLib.Real.isLittleO_integral_sin_stationaryPhase_of_deriv3_bdd`,
  `PaperLib.Real.isLittleO_abs_integral_sin_stationaryPhase_of_deriv3_bdd`,
  `PaperLib.Real.isLittleO_integral_sin_stationaryPhase_of_contDiffOn`,
  `PaperLib.Real.isLittleO_abs_integral_sin_stationaryPhase_of_contDiffOn`): a local bound
  $|\psi'''| \le K$ on $[x_0 - \delta, x_0 + \delta] \subset (a, b)$ supplies the cubic Taylor
  estimate with $M = K / 6$, and $\psi \in C^3(a, b)$ supplies both $\delta > 0$ and $K \ge 0$ by
  compactness.
- **Quadratic stationary-phase witness and non-stationary linear contrast**
  (`PaperLib.Real.abs_integral_sin_sq_shift_sub_le`,
  `PaperLib.Real.isLittleO_integral_sin_sq_shift`,
  `PaperLib.Real.isLittleO_abs_integral_sin_sq_shift`,
  `PaperLib.Real.integral_sin_linear_shift_eq_zero`,
  `PaperLib.Real.abs_integral_sin_linear_shift_eq_zero`,
  `PaperLib.Real.norm_integral_exp_linear_shift_le`,
  `PaperLib.Real.tendsto_sqrt_mul_abs_integral_exp_linear_shift`): verifies the
  $\sqrt{\pi / (2r)}$ leading term (and sharp $4 / r$ remainder) on $\psi(x) = (x - 1/2)^2$, and
  contrasts it with the faster $O(r^{-1})$ decay on the non-stationary linear phase
  $\psi(x) = x - 1/2$.

## Main results

- `PaperLib.Real.abs_integral_sin_sq_sub_le`, `PaperLib.Real.abs_integral_cos_sq_sub_le`,
  `PaperLib.Real.abs_integral_sin_sign_sq_sub_le`: quantitative $2 / m$ Fresnel sine and cosine
  bounds.
- `PaperLib.Real.abs_integral_sin_stationaryPhase_sub_le`,
  `PaperLib.Real.isLittleO_integral_sin_stationaryPhase`,
  `PaperLib.Real.isLittleO_abs_integral_sin_stationaryPhase`: quantitative and asymptotic
  one-dimensional interior stationary phase theorems (signed and modulus forms).
- `PaperLib.Real.isLittleO_integral_sin_stationaryPhase_of_deriv3_bdd`,
  `PaperLib.Real.isLittleO_abs_integral_sin_stationaryPhase_of_deriv3_bdd`,
  `PaperLib.Real.isLittleO_integral_sin_stationaryPhase_of_contDiffOn`,
  `PaperLib.Real.isLittleO_abs_integral_sin_stationaryPhase_of_contDiffOn`:
  bounded-third-derivative and $C^3$ interior stationary phase corollaries.
- `PaperLib.Real.abs_integral_sin_sq_shift_sub_le`,
  `PaperLib.Real.isLittleO_integral_sin_sq_shift`,
  `PaperLib.Real.isLittleO_abs_integral_sin_sq_shift`,
  `PaperLib.Real.integral_sin_linear_shift_eq_zero`,
  `PaperLib.Real.abs_integral_sin_linear_shift_eq_zero`,
  `PaperLib.Real.norm_integral_exp_linear_shift_le`,
  `PaperLib.Real.tendsto_sqrt_mul_abs_integral_exp_linear_shift`: quadratic stationary-phase
  witness and non-stationary linear decay contrast.

## References

- E. M. Stein, *Harmonic Analysis (PMS-43)*, Princeton Univ. Press, 1993,
  `doi:10.1515/9781400883929`.
- R. Wong, *Asymptotic Approximations of Integrals*, SIAM, 2001,
  `doi:10.1137/1.9780898719260`.
- L. Hörmander, *Oscillatory integrals and multipliers on $FL^p$*, Ark. Mat. 11 (1973), 1–11,
  `doi:10.1007/bf02388505`.
-/

public section

open Filter MeasureTheory Set _root_.Real PaperLib.MeasureTheory
open scoped Asymptotics Topology

namespace PaperLib.Real

/-! ### Quantitative Fresnel sine and cosine asymptotics -/

private lemma sqrt_pi_mul_sqrt_two_div_two :
    _root_.Real.sqrt _root_.Real.pi * (_root_.Real.sqrt 2 / 2) =
      _root_.Real.sqrt (_root_.Real.pi / 2) := by
  have h2 : _root_.Real.sqrt 2 ≠ 0 := ne_of_gt (_root_.Real.sqrt_pos.mpr zero_lt_two)
  rw [_root_.Real.sqrt_div _root_.Real.pi_nonneg]
  field_simp [h2]
  rw [_root_.Real.sq_sqrt zero_le_two]

private lemma re_sqrt_pi_mul_exp_I_pi_div_four :
    (((_root_.Real.sqrt _root_.Real.pi : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((_root_.Real.pi / 4 : ℝ) : ℂ))).re =
      _root_.Real.sqrt (_root_.Real.pi / 2) := by
  rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
    _root_.Real.cos_pi_div_four, sqrt_pi_mul_sqrt_two_div_two]

private lemma im_sqrt_pi_mul_exp_I_pi_div_four :
    (((_root_.Real.sqrt _root_.Real.pi : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((_root_.Real.pi / 4 : ℝ) : ℂ))).im =
      _root_.Real.sqrt (_root_.Real.pi / 2) := by
  rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
    _root_.Real.sin_pi_div_four, sqrt_pi_mul_sqrt_two_div_two]

/-- **Quantitative Fresnel sine asymptotic**: for every $m > 0$,
$\left|\int_{-m}^m \sin(t^2)\,dt - \sqrt{\pi / 2}\right| \le 2 / m$. -/
theorem abs_integral_sin_sq_sub_le {m : ℝ} (hm : 0 < m) :
    |(∫ t in (-m)..m, _root_.Real.sin (t ^ 2)) -
        _root_.Real.sqrt (_root_.Real.pi / 2)| ≤ 2 / m := by
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))) volume (-m) m :=
    Continuous.intervalIntegrable (by fun_prop) (-m) m
  have him : (∫ t in (-m)..m, Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))).im =
      ∫ t in (-m)..m, _root_.Real.sin (t ^ 2) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.imCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hsub : (∫ t in (-m)..m, _root_.Real.sin (t ^ 2)) - _root_.Real.sqrt (_root_.Real.pi / 2) =
      ((∫ t in (-m)..m, Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))) -
        ((_root_.Real.sqrt _root_.Real.pi : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((_root_.Real.pi / 4 : ℝ) : ℂ))).im := by
    rw [Complex.sub_im, him, im_sqrt_pi_mul_exp_I_pi_div_four]
  rw [hsub, div_eq_mul_inv]
  exact (Complex.abs_im_le_norm _).trans (Complex.norm_integral_Icc_exp_I_mul_sq_sub_le hm)

/-- **Quantitative Fresnel cosine asymptotic**: for every $m > 0$,
$\left|\int_{-m}^m \cos(t^2)\,dt - \sqrt{\pi / 2}\right| \le 2 / m$. -/
theorem abs_integral_cos_sq_sub_le {m : ℝ} (hm : 0 < m) :
    |(∫ t in (-m)..m, _root_.Real.cos (t ^ 2)) -
        _root_.Real.sqrt (_root_.Real.pi / 2)| ≤ 2 / m := by
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))) volume (-m) m :=
    Continuous.intervalIntegrable (by fun_prop) (-m) m
  have hre : (∫ t in (-m)..m, Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))).re =
      ∫ t in (-m)..m, _root_.Real.cos (t ^ 2) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hsub : (∫ t in (-m)..m, _root_.Real.cos (t ^ 2)) - _root_.Real.sqrt (_root_.Real.pi / 2) =
      ((∫ t in (-m)..m, Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))) -
        ((_root_.Real.sqrt _root_.Real.pi : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((_root_.Real.pi / 4 : ℝ) : ℂ))).re := by
    rw [Complex.sub_re, hre, re_sqrt_pi_mul_exp_I_pi_div_four]
  rw [hsub, div_eq_mul_inv]
  exact (Complex.abs_re_le_norm _).trans (Complex.norm_integral_Icc_exp_I_mul_sq_sub_le hm)

/-- **Signed quantitative Fresnel sine asymptotic**: for $\sigma \in \{1, -1\}$ and $m > 0$,
$\left|\int_{-m}^m \sin(\sigma t^2)\,dt - \sigma \sqrt{\pi / 2}\right| \le 2 / m$. -/
theorem abs_integral_sin_sign_sq_sub_le {σ m : ℝ} (hσ : σ = 1 ∨ σ = -1) (hm : 0 < m) :
    |(∫ t in (-m)..m, _root_.Real.sin (σ * t ^ 2)) -
        σ * _root_.Real.sqrt (_root_.Real.pi / 2)| ≤ 2 / m := by
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using abs_integral_sin_sq_sub_le hm
  · have hint : (∫ t in (-m)..m, _root_.Real.sin (-1 * t ^ 2)) =
        -(∫ t in (-m)..m, _root_.Real.sin (t ^ 2)) := by
      simp_rw [neg_one_mul, _root_.Real.sin_neg, intervalIntegral.integral_neg]
    rw [hint,
      show -(∫ t in (-m)..m, _root_.Real.sin (t ^ 2)) -
          -1 * _root_.Real.sqrt (_root_.Real.pi / 2) =
        -((∫ t in (-m)..m, _root_.Real.sin (t ^ 2)) -
          _root_.Real.sqrt (_root_.Real.pi / 2)) by ring,
      abs_neg]
    exact abs_integral_sin_sq_sub_le hm

/-! ### Helper estimates for one-dimensional interior stationary phase -/

private lemma intervalIntegrable_sin_of_continuousOn_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Ioo a b)) :
    IntervalIntegrable (fun x ↦ _root_.Real.sin (g x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hsin : ContinuousOn (fun x ↦ _root_.Real.sin (g x)) (Ioo a b) :=
    _root_.Real.continuous_sin.comp_continuousOn hg
  have hae : AEStronglyMeasurable (fun x ↦ _root_.Real.sin (g x))
      (volume.restrict (Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsin.aestronglyMeasurable measurableSet_Ioo
  refine (intervalIntegrable_const (a := a) (b := b) (μ := volume) (c := (1 : ℝ))).1.mono' hae ?_
  exact Eventually.of_forall fun x ↦ by
    simp only [_root_.Real.norm_eq_abs, _root_.Real.abs_sin_le_one]

private lemma const_sign_and_monotone_of_continuousOn_deriv2
    {ψ' ψ'' : ℝ → ℝ} {a b x₀ lam : ℝ} (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : ContinuousOn ψ'' (Ioo a b))
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hψ''_at : |ψ'' x₀| = lam) :
    let σ : ℝ := if 0 < ψ'' x₀ then 1 else -1
    (σ = 1 ∨ σ = -1) ∧ ψ'' x₀ = σ * lam ∧
      (MonotoneOn ψ' (Ioo a b) ∨ AntitoneOn ψ' (Ioo a b)) := by
  dsimp only
  have hx₀_mem : x₀ ∈ Ioo a b := ⟨hax₀, hx₀b⟩
  have hne : ∀ x ∈ Ioo a b, ψ'' x ≠ 0 := fun x hx h0 ↦ by
    have h := hψ''_ge x hx
    rw [h0, abs_zero] at h
    linarith
  by_cases hpos : 0 < ψ'' x₀
  · simp only [hpos, ↓reduceIte]
    have hx₀_eq : ψ'' x₀ = lam := by rwa [abs_of_pos hpos] at hψ''_at
    refine ⟨Or.inl trivial, by linarith, Or.inl ?_⟩
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (fun x hx ↦ (hψ' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hψ' x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx_in : x ∈ Ioo a b := interior_subset hx
    by_contra hlt
    push Not at hlt
    have hmem : (0 : ℝ) ∈ Icc (ψ'' x) (ψ'' x₀) := ⟨hlt.le, hpos.le⟩
    obtain ⟨c, hc_mem, hc_zero⟩ :=
      isPreconnected_Ioo.intermediate_value hx_in hx₀_mem hψ''_cont hmem
    exact hne c hc_mem hc_zero
  · simp only [hpos, ↓reduceIte]
    have hneg : ψ'' x₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hne x₀ hx₀_mem)
    have hx₀_eq : ψ'' x₀ = -lam := by
      rw [abs_of_neg hneg] at hψ''_at
      linarith
    refine ⟨Or.inr trivial, by linarith, Or.inr ?_⟩
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo a b)
      (fun x hx ↦ (hψ' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hψ' x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx_in : x ∈ Ioo a b := interior_subset hx
    by_contra hgt
    push Not at hgt
    have hmem : (0 : ℝ) ∈ Icc (ψ'' x₀) (ψ'' x) := ⟨hneg.le, hgt.le⟩
    obtain ⟨c, hc_mem, hc_zero⟩ :=
      isPreconnected_Ioo.intermediate_value hx₀_mem hx_in hψ''_cont hmem
    exact hne c hc_mem hc_zero

private lemma abs_deriv_ge_on_left_Ioo
    {ψ' ψ'' : ℝ → ℝ} {a b x₀ lam ε : ℝ} (hx₀b : x₀ < b)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hε : 0 < ε) :
    ∀ x ∈ Ioo a (x₀ - ε), lam * ε ≤ |ψ' x| := by
  intro x hx
  have hxx₀ : x < x₀ := by linarith [hx.2]
  have hsub : Icc x x₀ ⊆ Ioo a b := fun t ht ↦ ⟨hx.1.trans_le ht.1, ht.2.trans_lt hx₀b⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hxx₀
    (fun t ht ↦ (hψ' t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ' t (hsub (Ioo_subset_Icc_self ht)))
  have hsub_pos : 0 < x₀ - x := sub_pos.mpr hxx₀
  have hprod : -ψ' x = ψ'' ξ * (x₀ - x) := by
    rw [hψ'_zero, zero_sub] at hξ_eq
    exact ((eq_div_iff hsub_pos.ne').mp hξ_eq).symm
  have h1 : lam ≤ |ψ'' ξ| := hψ''_ge ξ (hsub (Ioo_subset_Icc_self hξ_mem))
  have h2 : ε ≤ x₀ - x := by linarith [hx.2]
  calc lam * ε ≤ |ψ'' ξ| * (x₀ - x) := mul_le_mul h1 h2 hε.le (abs_nonneg _)
    _ = |ψ'' ξ * (x₀ - x)| := by rw [abs_mul, abs_of_pos hsub_pos]
    _ = |ψ' x| := by rw [← hprod, abs_neg]

private lemma abs_deriv_ge_on_right_Ioo
    {ψ' ψ'' : ℝ → ℝ} {a b x₀ lam ε : ℝ} (hax₀ : a < x₀)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hε : 0 < ε) :
    ∀ x ∈ Ioo (x₀ + ε) b, lam * ε ≤ |ψ' x| := by
  intro x hx
  have hx₀x : x₀ < x := by linarith [hx.1]
  have hsub : Icc x₀ x ⊆ Ioo a b := fun t ht ↦ ⟨hax₀.trans_le ht.1, ht.2.trans_lt hx.2⟩
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hx₀x
    (fun t ht ↦ (hψ' t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ' t (hsub (Ioo_subset_Icc_self ht)))
  have hsub_pos : 0 < x - x₀ := sub_pos.mpr hx₀x
  have hprod : ψ' x = ψ'' η * (x - x₀) := by
    rw [hψ'_zero, sub_zero] at hη_eq
    exact ((eq_div_iff hsub_pos.ne').mp hη_eq).symm
  have h1 : lam ≤ |ψ'' η| := hψ''_ge η (hsub (Ioo_subset_Icc_self hη_mem))
  have h2 : ε ≤ x - x₀ := by linarith [hx.1]
  calc lam * ε ≤ |ψ'' η| * (x - x₀) := mul_le_mul h1 h2 hε.le (abs_nonneg _)
    _ = |ψ'' η * (x - x₀)| := by rw [abs_mul, abs_of_pos hsub_pos]
    _ = |ψ' x| := by rw [← hprod]

private lemma integral_abs_sub_cube {x₀ ε : ℝ} (hε : 0 < ε) :
    (∫ x in (x₀ - ε)..(x₀ + ε), |x - x₀| ^ 3) = ε ^ 4 / 2 := by
  have hshift := intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ |s| ^ 3) x₀
    (a := x₀ - ε) (b := x₀ + ε)
  rw [show x₀ - ε - x₀ = -ε by ring, show x₀ + ε - x₀ = ε by ring] at hshift
  rw [hshift]
  have hcont : Continuous (fun s : ℝ ↦ |s| ^ 3) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hcont.intervalIntegrable (-ε) 0) (hcont.intervalIntegrable 0 ε)]
  have hneg : (∫ s in (-ε)..0, |s| ^ 3) = ∫ s in (0 : ℝ)..ε, |s| ^ 3 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun s : ℝ ↦ |s| ^ 3) (a := 0) (b := ε)
    simpa only [neg_zero, abs_neg] using hcomp.symm
  have hpos : (∫ s in (0 : ℝ)..ε, |s| ^ 3) = ε ^ 4 / 4 := by
    have hcongr : (∫ s in (0 : ℝ)..ε, |s| ^ 3) = ∫ s in (0 : ℝ)..ε, s ^ 3 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hε.le] at hs
      rw [abs_of_nonneg hs.1]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) ε, HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (s ^ 3) s :=
      fun s _ ↦ by
        convert (hasDerivAt_pow 4 s).div_const (4 : ℝ) using 1
        ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 ε)]
    ring
  rw [hneg, hpos]
  ring

private lemma abs_integral_sin_sub_sin_quad_le
    {ψ : ℝ → ℝ} {x₀ c r M ε : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε)
    (hψ_zero : ψ x₀ = 0) (hψ_cont : ContinuousOn ψ (Icc (x₀ - ε) (x₀ + ε)))
    (hTaylor : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), |ψ x - c * (x - x₀) ^ 2| ≤ M * |x - x₀| ^ 3) :
    |(∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ψ x)) -
        ∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * (c * (x - x₀) ^ 2))| ≤
      (M / 2) * (r * ε ^ 4) := by
  have hle : x₀ - ε ≤ x₀ + ε := by linarith
  have hint1 : IntervalIntegrable (fun x ↦ _root_.Real.sin (r * ψ x)) volume (x₀ - ε) (x₀ + ε) :=
    (_root_.Real.continuous_sin.comp_continuousOn
      (continuousOn_const.mul hψ_cont)).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable
      (fun x ↦ _root_.Real.sin (r * (c * (x - x₀) ^ 2))) volume (x₀ - ε) (x₀ + ε) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_maj : IntervalIntegrable
      (fun x ↦ (r * M) * |x - x₀| ^ 3) volume (x₀ - ε) (x₀ + ε) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_sub hint1 hint2, ← _root_.Real.norm_eq_abs]
  have hbd : ‖∫ x in (x₀ - ε)..(x₀ + ε),
      (_root_.Real.sin (r * ψ x) - _root_.Real.sin (r * (c * (x - x₀) ^ 2)))‖ ≤
      ∫ x in (x₀ - ε)..(x₀ + ε), (r * M) * |x - x₀| ^ 3 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ hint_maj
    filter_upwards with x hx
    rw [_root_.Real.norm_eq_abs]
    rcases eq_or_ne x x₀ with rfl | -
    · rw [hψ_zero, sub_self, mul_zero, zero_pow (by norm_num), mul_zero, mul_zero, sub_self,
        abs_zero]
      exact mul_nonneg (mul_nonneg hr.le hM) (pow_nonneg le_rfl 3)
    · calc |_root_.Real.sin (r * ψ x) - _root_.Real.sin (r * (c * (x - x₀) ^ 2))|
          ≤ |r * ψ x - r * (c * (x - x₀) ^ 2)| := _root_.Real.abs_sin_sub_sin_le _ _
        _ = r * |ψ x - c * (x - x₀) ^ 2| := by rw [← mul_sub, abs_mul, abs_of_pos hr]
        _ ≤ r * (M * |x - x₀| ^ 3) :=
            mul_le_mul_of_nonneg_left (hTaylor x ⟨hx.1.le, hx.2⟩) hr.le
        _ = (r * M) * |x - x₀| ^ 3 := by ring
  refine hbd.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_abs_sub_cube hε]
  exact le_of_eq (by ring)

private lemma abs_integral_sin_quad_model_sub_le
    {x₀ σ r lam ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hlam : 0 < lam) (hε : 0 < ε) :
    |(∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ((σ * lam / 2) * (x - x₀) ^ 2))) -
        σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)| ≤
      4 / (r * (lam * ε)) := by
  let k : ℝ := _root_.Real.sqrt (r * lam / 2)
  have hk_pos : 0 < k := _root_.Real.sqrt_pos.mpr (by positivity)
  have hk_sq : k ^ 2 = r * lam / 2 := _root_.Real.sq_sqrt (by positivity)
  have hcongr : (∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ((σ * lam / 2) * (x - x₀) ^ 2))) =
      ∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (σ * (k * (x - x₀)) ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1
    rw [mul_pow, hk_sq]
    ring
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ _root_.Real.sin (σ * (k * s) ^ 2)) x₀ (a := x₀ - ε) (b := x₀ + ε)
  rw [show x₀ - ε - x₀ = -ε by ring, show x₀ + ε - x₀ = ε by ring] at hshift
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ _root_.Real.sin (σ * t ^ 2)) hk_pos.ne' (a := -ε) (b := ε)
  simp only [mul_neg, smul_eq_mul] at hscale
  have hlead : k⁻¹ * (σ * _root_.Real.sqrt (_root_.Real.pi / 2)) =
      σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam) := by
    have h2 : _root_.Real.sqrt 2 ≠ 0 := ne_of_gt (_root_.Real.sqrt_pos.mpr zero_lt_two)
    have hrl : _root_.Real.sqrt (r * lam) ≠ 0 :=
      ne_of_gt (_root_.Real.sqrt_pos.mpr (mul_pos hr hlam))
    dsimp only [k]
    rw [_root_.Real.sqrt_div (mul_nonneg hr.le hlam.le), _root_.Real.sqrt_div _root_.Real.pi_nonneg]
    field_simp [h2, hrl]
  rw [hcongr, hshift, hscale, ← hlead, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
  calc k⁻¹ * |(∫ x in (-(k * ε))..(k * ε), _root_.Real.sin (σ * x ^ 2)) -
          σ * _root_.Real.sqrt (_root_.Real.pi / 2)|
      ≤ k⁻¹ * (2 / (k * ε)) :=
        mul_le_mul_of_nonneg_left
          (abs_integral_sin_sign_sq_sub_le hσ (mul_pos hk_pos hε)) (inv_nonneg.mpr hk_pos.le)
    _ = 2 / (k ^ 2 * ε) := by field_simp [hk_pos.ne', hε.ne']
    _ = 4 / (r * (lam * ε)) := by rw [hk_sq]; field_simp [hr.ne', hlam.ne', hε.ne']; ring

/-! ### One-dimensional interior stationary phase -/

/-- **Quantitative one-dimensional interior stationary phase**: if $a < x_0 < b$, $\lambda > 0$,
$\psi$ is twice differentiable on $(a, b)$ with continuous $\psi''$, $\psi(x_0) = \psi'(x_0) = 0$,
$|\psi''(x)| \ge \lambda$ on $(a, b)$, $|\psi''(x_0)| = \lambda$, and $\psi$ satisfies the cubic
Taylor bound $|\psi(x) - \frac{1}{2}\psi''(x_0)(x - x_0)^2| \le M |x - x_0|^3$ on
$[x_0 - \delta, x_0 + \delta] \subseteq (a, b)$, then for every $r > 0$ with $r^{-7/16} \le \delta$,
setting $\sigma = \mathrm{sgn}(\psi''(x_0)) \in \{+1, -1\}$ gives
$\left|\int_a^b \sin(r \psi(x))\,dx - \sigma \sqrt{\pi} / \sqrt{r\lambda}\right|
\le \frac{8}{\lambda} r^{-9/16} + \frac{M}{2} r^{-3/4}$. -/
theorem abs_integral_sin_stationaryPhase_sub_le
    {ψ ψ' ψ'' : ℝ → ℝ} {a b x₀ lam δ M r : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hδ_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b)
    (hψ : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : ContinuousOn ψ'' (Ioo a b))
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hψ''_at : |ψ'' x₀| = lam)
    (hTaylor : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      |ψ x - (ψ'' x₀ / 2) * (x - x₀) ^ 2| ≤ M * |x - x₀| ^ 3)
    (hr : 0 < r) (hε_le : r ^ (-(7 / 16 : ℝ)) ≤ δ) :
    |(∫ x in a..b, _root_.Real.sin (r * ψ x)) -
        (if 0 < ψ'' x₀ then (1 : ℝ) else -1) *
          _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)| ≤
      (8 / lam) * r ^ (-(9 / 16 : ℝ)) + (M / 2) * r ^ (-(3 / 4 : ℝ)) := by
  let ε : ℝ := r ^ (-(7 / 16 : ℝ))
  let σ : ℝ := if 0 < ψ'' x₀ then 1 else -1
  have hε_pos : 0 < ε := _root_.Real.rpow_pos_of_pos hr _
  have ha_lt_δ : a < x₀ - δ := (hδ_sub ⟨le_rfl, by linarith [hδ]⟩).1
  have hδ_lt_b : x₀ + δ < b := (hδ_sub ⟨by linarith [hδ], le_rfl⟩).2
  have ha_lt_u : a < x₀ - ε := by linarith
  have hv_lt_b : x₀ + ε < b := by linarith
  have huv : x₀ - ε ≤ x₀ + ε := by linarith
  have hab : a ≤ b := (hax₀.trans hx₀b).le
  have hε_sub_δ : Icc (x₀ - ε) (x₀ + ε) ⊆ Icc (x₀ - δ) (x₀ + δ) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hσ_cases, hψ''_x₀_eq, hψ'_mono⟩ :=
    const_sign_and_monotone_of_continuousOn_deriv2 hax₀ hx₀b hlam hψ' hψ''_cont hψ''_ge hψ''_at
  have hψ_cont : ContinuousOn ψ (Ioo a b) :=
    fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  have hF_int : IntervalIntegrable (fun x ↦ _root_.Real.sin (r * ψ x)) volume a b :=
    intervalIntegrable_sin_of_continuousOn_Ioo hab (continuousOn_const.mul hψ_cont)
  have hint_left : IntervalIntegrable (fun x ↦ _root_.Real.sin (r * ψ x)) volume a (x₀ - ε) :=
    hF_int.mono_set' (by
      rw [uIoc_of_le ha_lt_u.le, uIoc_of_le hab]
      exact Ioc_subset_Ioc_right (huv.trans hv_lt_b.le))
  have hint_mid : IntervalIntegrable (fun x ↦ _root_.Real.sin (r * ψ x)) volume (x₀ - ε) (x₀ + ε) :=
    hF_int.mono_set' (by
      rw [uIoc_of_le huv, uIoc_of_le hab]
      exact Ioc_subset_Ioc ha_lt_u.le hv_lt_b.le)
  have hint_right : IntervalIntegrable (fun x ↦ _root_.Real.sin (r * ψ x)) volume (x₀ + ε) b :=
    hF_int.mono_set' (by
      rw [uIoc_of_le hv_lt_b.le, uIoc_of_le hab]
      exact Ioc_subset_Ioc_left (ha_lt_u.le.trans huv))
  have hsplit : (∫ x in a..b, _root_.Real.sin (r * ψ x)) =
      (∫ x in a..(x₀ - ε), _root_.Real.sin (r * ψ x)) +
        (∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ψ x)) +
        (∫ x in (x₀ + ε)..b, _root_.Real.sin (r * ψ x)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid,
      intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint_mid) hint_right]
  have hsub_left : Ioo a (x₀ - ε) ⊆ Ioo a b :=
    fun x hx ↦ ⟨hx.1, hx.2.trans (huv.trans_lt hv_lt_b)⟩
  have hsub_right : Ioo (x₀ + ε) b ⊆ Ioo a b :=
    fun x hx ↦ ⟨(ha_lt_u.trans_le huv).trans hx.1, hx.2⟩
  have hbd_left : |∫ x in a..(x₀ - ε), _root_.Real.sin (r * ψ x)| ≤ 2 / (r * (lam * ε)) :=
    abs_integral_sin_le_of_monotoneOn_deriv_Ioo ha_lt_u.le hr (mul_pos hlam hε_pos)
      (fun x hx ↦ hψ x (hsub_left hx))
      (hψ'_mono.imp (fun h ↦ h.mono hsub_left) (fun h ↦ h.mono hsub_left))
      (abs_deriv_ge_on_left_Ioo hx₀b hψ' hψ'_zero hψ''_ge hε_pos)
  have hbd_right : |∫ x in (x₀ + ε)..b, _root_.Real.sin (r * ψ x)| ≤ 2 / (r * (lam * ε)) :=
    abs_integral_sin_le_of_monotoneOn_deriv_Ioo hv_lt_b.le hr (mul_pos hlam hε_pos)
      (fun x hx ↦ hψ x (hsub_right hx))
      (hψ'_mono.imp (fun h ↦ h.mono hsub_right) (fun h ↦ h.mono hsub_right))
      (abs_deriv_ge_on_right_Ioo hax₀ hψ' hψ'_zero hψ''_ge hε_pos)
  have hTaylor_ε : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
      |ψ x - (σ * lam / 2) * (x - x₀) ^ 2| ≤ M * |x - x₀| ^ 3 := by
    intro x hx
    rw [← hψ''_x₀_eq]
    exact hTaylor x (hε_sub_δ hx)
  have hbd_taylor :
      |(∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ψ x)) -
          ∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ((σ * lam / 2) * (x - x₀) ^ 2))| ≤
        (M / 2) * (r * ε ^ 4) :=
    abs_integral_sin_sub_sin_quad_le hr hM hε_pos hψ_zero
      (hψ_cont.mono (hε_sub_δ.trans hδ_sub)) hTaylor_ε
  have hbd_quad :
      |(∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ((σ * lam / 2) * (x - x₀) ^ 2))) -
          σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)| ≤
        4 / (r * (lam * ε)) :=
    abs_integral_sin_quad_model_sub_le hσ_cases hr hlam hε_pos
  have hexp1 : (r * ε)⁻¹ = r ^ (-(9 / 16 : ℝ)) := by
    dsimp only [ε]
    conv_lhs => arg 1; arg 1; rw [← _root_.Real.rpow_one r]
    rw [← _root_.Real.rpow_add hr, ← _root_.Real.rpow_neg hr.le]
    norm_num
  have hexp2 : r * ε ^ 4 = r ^ (-(3 / 4 : ℝ)) := by
    dsimp only [ε]
    rw [← _root_.Real.rpow_natCast _ 4, ← _root_.Real.rpow_mul hr.le]
    conv_lhs => arg 1; rw [← _root_.Real.rpow_one r]
    rw [← _root_.Real.rpow_add hr]
    norm_num
  have hsum_vdc :
      2 / (r * (lam * ε)) + 2 / (r * (lam * ε)) + 4 / (r * (lam * ε)) =
        (8 / lam) * r ^ (-(9 / 16 : ℝ)) := by
    calc 2 / (r * (lam * ε)) + 2 / (r * (lam * ε)) + 4 / (r * (lam * ε))
        = (8 / lam) * (r * ε)⁻¹ := by field_simp [hr.ne', hlam.ne', hε_pos.ne']; ring
      _ = (8 / lam) * r ^ (-(9 / 16 : ℝ)) := by rw [hexp1]
  let IL := ∫ x in a..(x₀ - ε), _root_.Real.sin (r * ψ x)
  let IM := ∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ψ x)
  let IR := ∫ x in (x₀ + ε)..b, _root_.Real.sin (r * ψ x)
  let IQ := ∫ x in (x₀ - ε)..(x₀ + ε), _root_.Real.sin (r * ((σ * lam / 2) * (x - x₀) ^ 2))
  let L := σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)
  rw [hsplit]
  change |(IL + IM + IR) - L| ≤ _
  have hdecomp : (IL + IM + IR) - L = IL + IR + (IM - IQ) + (IQ - L) := by ring
  rw [hdecomp]
  calc |IL + IR + (IM - IQ) + (IQ - L)|
      ≤ |IL + IR + (IM - IQ)| + |IQ - L| := abs_add_le _ _
    _ ≤ |IL + IR| + |IM - IQ| + |IQ - L| := by gcongr; exact abs_add_le _ _
    _ ≤ |IL| + |IR| + |IM - IQ| + |IQ - L| := by gcongr; exact abs_add_le _ _
    _ ≤ 2 / (r * (lam * ε)) + 2 / (r * (lam * ε)) +
          (M / 2) * (r * ε ^ 4) + 4 / (r * (lam * ε)) := by gcongr
    _ = (2 / (r * (lam * ε)) + 2 / (r * (lam * ε)) + 4 / (r * (lam * ε))) +
          (M / 2) * (r * ε ^ 4) := by ring
    _ = (8 / lam) * r ^ (-(9 / 16 : ℝ)) + (M / 2) * r ^ (-(3 / 4 : ℝ)) := by
          rw [hsum_vdc, hexp2]

/-- **Signed asymptotic interior stationary phase**: under the hypotheses of
`abs_integral_sin_stationaryPhase_sub_le`, as $r \to \infty$,
$\int_a^b \sin(r \psi(x))\,dx - \mathrm{sgn}(\psi''(x_0)) \sqrt{\pi} / \sqrt{r\lambda}
= o(r^{-1/2})$. -/
theorem isLittleO_integral_sin_stationaryPhase
    {ψ ψ' ψ'' : ℝ → ℝ} {a b x₀ lam δ M : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hδ_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b)
    (hψ : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : ContinuousOn ψ'' (Ioo a b))
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hψ''_at : |ψ'' x₀| = lam)
    (hTaylor : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      |ψ x - (ψ'' x₀ / 2) * (x - x₀) ^ 2| ≤ M * |x - x₀| ^ 3) :
    (fun r : ℝ ↦ (∫ x in a..b, _root_.Real.sin (r * ψ x)) -
        (if 0 < ψ'' x₀ then (1 : ℝ) else -1) *
          _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have htend1 : Tendsto (fun r : ℝ ↦ (8 / lam) * r ^ (-(1 / 16 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).const_mul (8 / lam)
    have htend2 : Tendsto (fun r : ℝ ↦ (M / 2) * r ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (M / 2)
    have htend_maj : Tendsto
        (fun r : ℝ ↦ (8 / lam) * r ^ (-(1 / 16 : ℝ)) + (M / 2) * r ^ (-(1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      simpa using htend1.add htend2
    have hε_ev : ∀ᶠ r : ℝ in atTop, r ^ (-(7 / 16 : ℝ)) ≤ δ :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 16)).eventually
        (gt_mem_nhds hδ)).mono fun _ h ↦ h.le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_maj)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hε_ev] with r hr hε_r
    have hrpow_pos : 0 < r ^ (-(1 / 2 : ℝ)) := _root_.Real.rpow_pos_of_pos hr _
    rw [_root_.Real.norm_eq_abs, abs_div, abs_of_pos hrpow_pos]
    have hmain := abs_integral_sin_stationaryPhase_sub_le hax₀ hx₀b hlam hδ hM hδ_sub
      hψ hψ' hψ''_cont hψ_zero hψ'_zero hψ''_ge hψ''_at hTaylor hr hε_r
    have h1 : r ^ (-(9 / 16 : ℝ)) / r ^ (-(1 / 2 : ℝ)) = r ^ (-(1 / 16 : ℝ)) := by
      rw [← _root_.Real.rpow_sub hr]
      norm_num
    have h2 : r ^ (-(3 / 4 : ℝ)) / r ^ (-(1 / 2 : ℝ)) = r ^ (-(1 / 4 : ℝ)) := by
      rw [← _root_.Real.rpow_sub hr]
      norm_num
    calc |(∫ x in a..b, _root_.Real.sin (r * ψ x)) -
            (if 0 < ψ'' x₀ then (1 : ℝ) else -1) *
              _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)| /
          r ^ (-(1 / 2 : ℝ))
        ≤ ((8 / lam) * r ^ (-(9 / 16 : ℝ)) + (M / 2) * r ^ (-(3 / 4 : ℝ))) /
            r ^ (-(1 / 2 : ℝ)) := div_le_div_of_nonneg_right hmain hrpow_pos.le
      _ = (8 / lam) * (r ^ (-(9 / 16 : ℝ)) / r ^ (-(1 / 2 : ℝ))) +
            (M / 2) * (r ^ (-(3 / 4 : ℝ)) / r ^ (-(1 / 2 : ℝ))) := by ring
      _ = (8 / lam) * r ^ (-(1 / 16 : ℝ)) + (M / 2) * r ^ (-(1 / 4 : ℝ)) := by rw [h1, h2]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact False.elim ((_root_.Real.rpow_pos_of_pos hr _).ne' h0)

private lemma isLittleO_abs_of_isLittleO_signed {I : ℝ → ℝ} {σ lam : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (h : (fun r : ℝ ↦ I r - σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) :
    (fun r : ℝ ↦ |I r| - _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) h
  refine Eventually.of_forall fun r ↦ ?_
  rw [one_mul, _root_.Real.norm_eq_abs, _root_.Real.norm_eq_abs]
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpos : 0 ≤ _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam) :=
    div_nonneg (_root_.Real.sqrt_nonneg _) (_root_.Real.sqrt_nonneg _)
  have hlead : |σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)| =
      _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam) := by
    rw [mul_div_assoc, abs_mul, hσ_abs, one_mul, abs_of_nonneg hpos]
  change |(|I r| - _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))| ≤
    |I r - σ * _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam)|
  rw [← hlead]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- **Unsigned asymptotic interior stationary phase**: under the hypotheses of
`abs_integral_sin_stationaryPhase_sub_le`, as $r \to \infty$,
$\left|\int_a^b \sin(r \psi(x))\,dx\right| - \sqrt{\pi} / \sqrt{r\lambda} = o(r^{-1/2})$. -/
theorem isLittleO_abs_integral_sin_stationaryPhase
    {ψ ψ' ψ'' : ℝ → ℝ} {a b x₀ lam δ M : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hδ_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b)
    (hψ : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : ContinuousOn ψ'' (Ioo a b))
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hψ''_at : |ψ'' x₀| = lam)
    (hTaylor : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      |ψ x - (ψ'' x₀ / 2) * (x - x₀) ^ 2| ≤ M * |x - x₀| ^ 3) :
    (fun r : ℝ ↦ |∫ x in a..b, _root_.Real.sin (r * ψ x)| -
        _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) :=
  isLittleO_abs_of_isLittleO_signed (by split_ifs <;> simp)
    (isLittleO_integral_sin_stationaryPhase hax₀ hx₀b hlam hδ hM hδ_sub
      hψ hψ' hψ''_cont hψ_zero hψ'_zero hψ''_ge hψ''_at hTaylor)

/-! ### Bounded third derivative and $C^3$ corollaries -/

private lemma nonneg_of_hasDerivAt_nonneg_Icc {g g' : ℝ → ℝ} {δ : ℝ}
    (hg0 : 0 ≤ g 0) (hg : ∀ s ∈ Icc 0 δ, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc 0 δ, 0 ≤ g' s) {s : ℝ} (hs : s ∈ Icc 0 δ) : 0 ≤ g s := by
  have hmono : MonotoneOn g (Icc 0 δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hg' t (interior_subset ht))
  exact hg0.trans (hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1)

private lemma abs_le_cube_div_six_on_Icc {g g' g'' g''' : ℝ → ℝ} {δ K : ℝ}
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hg''0 : g'' 0 = 0)
    (hg : ∀ s ∈ Icc 0 δ, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc 0 δ, HasDerivAt g' (g'' s) s)
    (hg'' : ∀ s ∈ Icc 0 δ, HasDerivAt g'' (g''' s) s)
    (hg''' : ∀ s ∈ Icc 0 δ, |g''' s| ≤ K) :
    ∀ s ∈ Icc 0 δ, |g s| ≤ (K / 6) * s ^ 3 := by
  have h2_up : ∀ s ∈ Icc 0 δ, g'' s ≤ K * s := fun s hs ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Icc (g := fun t ↦ K * t - g'' t)
      (g' := fun t ↦ K - g''' t) (by simp [hg''0])
      (fun t ht ↦ ((hasDerivAt_id t).const_mul K |>.congr_deriv (mul_one K)).sub (hg'' t ht))
      (fun t ht ↦ by linarith [(abs_le.mp (hg''' t ht)).2]) hs
    linarith
  have h2_lo : ∀ s ∈ Icc 0 δ, -(K * s) ≤ g'' s := fun s hs ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Icc (g := fun t ↦ K * t + g'' t)
      (g' := fun t ↦ K + g''' t) (by simp [hg''0])
      (fun t ht ↦ ((hasDerivAt_id t).const_mul K |>.congr_deriv (mul_one K)).add (hg'' t ht))
      (fun t ht ↦ by linarith [(abs_le.mp (hg''' t ht)).1]) hs
    linarith
  have hsq : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (K / 2) * u ^ 2) (K * t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul (K / 2) using 1
    ring
  have h1_up : ∀ s ∈ Icc 0 δ, g' s ≤ (K / 2) * s ^ 2 := fun s hs ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Icc (g := fun t ↦ (K / 2) * t ^ 2 - g' t)
      (g' := fun t ↦ K * t - g'' t) (by simp [hg'0])
      (fun t ht ↦ (hsq t).sub (hg' t ht))
      (fun t ht ↦ sub_nonneg.mpr (h2_up t ht)) hs
    linarith
  have h1_lo : ∀ s ∈ Icc 0 δ, -((K / 2) * s ^ 2) ≤ g' s := fun s hs ↦ by
    have h := nonneg_of_hasDerivAt_nonneg_Icc (g := fun t ↦ (K / 2) * t ^ 2 + g' t)
      (g' := fun t ↦ K * t + g'' t) (by simp [hg'0])
      (fun t ht ↦ (hsq t).add (hg' t ht))
      (fun t ht ↦ by linarith [h2_lo t ht]) hs
    linarith
  have hcu : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (K / 6) * u ^ 3) ((K / 2) * t ^ 2) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).const_mul (K / 6) using 1
    ring
  intro s hs
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := nonneg_of_hasDerivAt_nonneg_Icc (g := fun t ↦ (K / 6) * t ^ 3 + g t)
      (g' := fun t ↦ (K / 2) * t ^ 2 + g' t) (by simp [hg0])
      (fun t ht ↦ (hcu t).add (hg t ht))
      (fun t ht ↦ by linarith [h1_lo t ht]) hs
    linarith
  · have h := nonneg_of_hasDerivAt_nonneg_Icc (g := fun t ↦ (K / 6) * t ^ 3 - g t)
      (g' := fun t ↦ (K / 2) * t ^ 2 - g' t) (by simp [hg0])
      (fun t ht ↦ (hcu t).sub (hg t ht))
      (fun t ht ↦ sub_nonneg.mpr (h1_up t ht)) hs
    linarith

private lemma abs_sub_quad_le_of_deriv3_bdd
    {ψ ψ' ψ'' ψ''' : ℝ → ℝ} {x₀ δ K : ℝ}
    (hψ : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt ψ'' (ψ''' x) x)
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : ψ' x₀ = 0)
    (hψ'''_le : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), |ψ''' x| ≤ K) :
    ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      |ψ x - (ψ'' x₀ / 2) * (x - x₀) ^ 2| ≤ (K / 6) * |x - x₀| ^ 3 := by
  let f : ℝ → ℝ := fun x ↦ ψ x - (ψ'' x₀ / 2) * (x - x₀) ^ 2
  let f' : ℝ → ℝ := fun x ↦ ψ' x - ψ'' x₀ * (x - x₀)
  let f'' : ℝ → ℝ := fun x ↦ ψ'' x - ψ'' x₀
  have hf : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ (ψ'' x₀ / 2) * (t - x₀) ^ 2)
        (ψ'' x₀ * (x - x₀)) x :=
      ((((hasDerivAt_id x).sub_const x₀).pow 2).const_mul (ψ'' x₀ / 2)).congr_deriv
        (by dsimp; ring)
    exact (hψ x hx).sub hq
  have hf' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt f' (f'' x) x := fun x hx ↦
    (hψ' x hx).sub ((((hasDerivAt_id x).sub_const x₀).const_mul (ψ'' x₀)).congr_deriv (mul_one _))
  have hf'' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt f'' (ψ''' x) x :=
    fun x hx ↦ (hψ'' x hx).sub_const (ψ'' x₀)
  have hf0 : f x₀ = 0 := by simp [f, hψ_zero]
  have hf'0 : f' x₀ = 0 := by simp [f', hψ'_zero]
  have hf''0 : f'' x₀ = 0 := by simp [f'']
  intro x hx
  change |f x| ≤ (K / 6) * |x - x₀| ^ 3
  rcases le_total x₀ x with hx₀x | hxx₀
  · have hs : x - x₀ ∈ Icc 0 δ := ⟨sub_nonneg.mpr hx₀x, by linarith [hx.2]⟩
    have hmem : ∀ s ∈ Icc 0 δ, x₀ + s ∈ Icc (x₀ - δ) (x₀ + δ) :=
      fun s hs' ↦ ⟨by linarith [hs'.1, hs'.2], by linarith [hs'.2]⟩
    have hbd := abs_le_cube_div_six_on_Icc (g := fun s ↦ f (x₀ + s))
      (g' := fun s ↦ f' (x₀ + s)) (g'' := fun s ↦ f'' (x₀ + s))
      (g''' := fun s ↦ ψ''' (x₀ + s))
      (by simp [hf0]) (by simp [hf'0]) (by simp [hf''0])
      (fun s hs' ↦
        ((hf (x₀ + s) (hmem s hs')).comp s ((hasDerivAt_id s).const_add x₀)).congr_deriv
          (mul_one _))
      (fun s hs' ↦
        ((hf' (x₀ + s) (hmem s hs')).comp s ((hasDerivAt_id s).const_add x₀)).congr_deriv
          (mul_one _))
      (fun s hs' ↦
        ((hf'' (x₀ + s) (hmem s hs')).comp s ((hasDerivAt_id s).const_add x₀)).congr_deriv
          (mul_one _))
      (fun s hs' ↦ hψ'''_le (x₀ + s) (hmem s hs')) (x - x₀) hs
    simpa [abs_of_nonneg hs.1] using hbd
  · have hs : x₀ - x ∈ Icc 0 δ := ⟨sub_nonneg.mpr hxx₀, by linarith [hx.1]⟩
    have hmem : ∀ s ∈ Icc 0 δ, x₀ - s ∈ Icc (x₀ - δ) (x₀ + δ) :=
      fun s hs' ↦ ⟨by linarith [hs'.2], by linarith [hs'.1, hs'.2]⟩
    have hsub_d : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ x₀ - id u) (-1) s :=
      fun s ↦ ((hasDerivAt_id s).const_sub x₀).congr_deriv (by ring)
    have hbd := abs_le_cube_div_six_on_Icc (g := fun s ↦ f (x₀ - s))
      (g' := fun s ↦ -f' (x₀ - s)) (g'' := fun s ↦ f'' (x₀ - s))
      (g''' := fun s ↦ -ψ''' (x₀ - s))
      (by simp [hf0]) (by simp [hf'0]) (by simp [hf''0])
      (fun s hs' ↦
        ((hf (x₀ - s) (hmem s hs')).comp s (hsub_d s)).congr_deriv (by ring))
      (fun s hs' ↦
        (((hf' (x₀ - s) (hmem s hs')).comp s (hsub_d s)).neg).congr_deriv (by ring))
      (fun s hs' ↦
        ((hf'' (x₀ - s) (hmem s hs')).comp s (hsub_d s)).congr_deriv (by ring))
      (fun s hs' ↦ by rw [abs_neg]; exact hψ'''_le (x₀ - s) (hmem s hs')) (x₀ - x) hs
    have habs : |x - x₀| = x₀ - x := by rw [abs_sub_comm, abs_of_nonneg hs.1]
    rw [habs]
    simpa [sub_sub_cancel] using hbd

/-- **Signed interior stationary phase under a local third-derivative bound**: if $\psi$ satisfies
the interior stationary-phase hypotheses on $(a, b)$ and has a third derivative $\psi'''$ bounded
by $|\psi'''(x)| \le K$ on $[x_0 - \delta, x_0 + \delta] \subseteq (a, b)$, then
$\int_a^b \sin(r \psi(x))\,dx - \mathrm{sgn}(\psi''(x_0)) \sqrt{\pi} / \sqrt{r\lambda}
= o(r^{-1/2})$ as $r \to \infty$. -/
theorem isLittleO_integral_sin_stationaryPhase_of_deriv3_bdd
    {ψ ψ' ψ'' ψ''' : ℝ → ℝ} {a b x₀ lam δ K : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hδ_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b)
    (hψ : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : ContinuousOn ψ'' (Ioo a b))
    (hψ'' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt ψ'' (ψ''' x) x)
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hψ''_at : |ψ'' x₀| = lam)
    (hψ'''_le : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), |ψ''' x| ≤ K) :
    (fun r : ℝ ↦ (∫ x in a..b, _root_.Real.sin (r * ψ x)) -
        (if 0 < ψ'' x₀ then (1 : ℝ) else -1) *
          _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) :=
  isLittleO_integral_sin_stationaryPhase hax₀ hx₀b hlam hδ (div_nonneg hK (by norm_num)) hδ_sub
    hψ hψ' hψ''_cont hψ_zero hψ'_zero hψ''_ge hψ''_at
    (abs_sub_quad_le_of_deriv3_bdd (fun x hx ↦ hψ x (hδ_sub hx))
      (fun x hx ↦ hψ' x (hδ_sub hx)) hψ'' hψ_zero hψ'_zero hψ'''_le)

/-- **Unsigned interior stationary phase under a local third-derivative bound**: if $\psi$
satisfies the interior stationary-phase hypotheses on $(a, b)$ and has a third derivative $\psi'''$
bounded by $|\psi'''(x)| \le K$ on $[x_0 - \delta, x_0 + \delta] \subseteq (a, b)$, then
$\left|\int_a^b \sin(r \psi(x))\,dx\right| - \sqrt{\pi} / \sqrt{r\lambda} = o(r^{-1/2})$ as
$r \to \infty$. -/
theorem isLittleO_abs_integral_sin_stationaryPhase_of_deriv3_bdd
    {ψ ψ' ψ'' ψ''' : ℝ → ℝ} {a b x₀ lam δ K : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hδ_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b)
    (hψ : ∀ x ∈ Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : ContinuousOn ψ'' (Ioo a b))
    (hψ'' : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), HasDerivAt ψ'' (ψ''' x) x)
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : ψ' x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |ψ'' x|) (hψ''_at : |ψ'' x₀| = lam)
    (hψ'''_le : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), |ψ''' x| ≤ K) :
    (fun r : ℝ ↦ |∫ x in a..b, _root_.Real.sin (r * ψ x)| -
        _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) :=
  isLittleO_abs_integral_sin_stationaryPhase hax₀ hx₀b hlam hδ (div_nonneg hK (by norm_num)) hδ_sub
    hψ hψ' hψ''_cont hψ_zero hψ'_zero hψ''_ge hψ''_at
    (abs_sub_quad_le_of_deriv3_bdd (fun x hx ↦ hψ x (hδ_sub hx))
      (fun x hx ↦ hψ' x (hδ_sub hx)) hψ'' hψ_zero hψ'_zero hψ'''_le)

/-- **Signed $C^3$ interior stationary phase**: if $a < x_0 < b$, $\lambda > 0$,
$\psi \in C^3(a, b)$ satisfies $\psi(x_0) = \psi'(x_0) = 0$, $|\psi''(x)| \ge \lambda$ on $(a, b)$,
and $|\psi''(x_0)| = \lambda$, then
$\int_a^b \sin(r \psi(x))\,dx - \mathrm{sgn}(\psi''(x_0)) \sqrt{\pi} / \sqrt{r\lambda}
= o(r^{-1/2})$ as $r \to \infty$. -/
theorem isLittleO_integral_sin_stationaryPhase_of_contDiffOn
    {ψ : ℝ → ℝ} {a b x₀ lam : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam)
    (hψ : ContDiffOn ℝ 3 ψ (Ioo a b))
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : deriv ψ x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |deriv (deriv ψ) x|)
    (hψ''_at : |deriv (deriv ψ) x₀| = lam) :
    (fun r : ℝ ↦ (∫ x in a..b, _root_.Real.sin (r * ψ x)) -
        (if 0 < deriv (deriv ψ) x₀ then (1 : ℝ) else -1) *
          _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) := by
  let δ : ℝ := min (x₀ - a) (b - x₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hax₀) (sub_pos.mpr hx₀b))
  have hδ_a : δ ≤ (x₀ - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ_b : δ ≤ (b - x₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hδ_sub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hψ1 : ContDiffOn ℝ 2 (deriv ψ) (Ioo a b) :=
    hψ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hψ2 : ContDiffOn ℝ 1 (deriv (deriv ψ)) (Ioo a b) :=
    hψ1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hψ3_cont : ContinuousOn (deriv (deriv (deriv ψ))) (Ioo a b) :=
    hψ2.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hne : (Icc (x₀ - δ) (x₀ + δ)).Nonempty := ⟨x₀, by linarith, by linarith⟩
  obtain ⟨xm, -, hxm_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuous_abs.comp_continuousOn hψ3_cont).mono hδ_sub)
  refine isLittleO_integral_sin_stationaryPhase_of_deriv3_bdd
    hax₀ hx₀b hlam hδ (abs_nonneg (deriv (deriv (deriv ψ)) xm)) hδ_sub
    (fun x hx ↦ ((hψ.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt)
    (fun x hx ↦ ((hψ1.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt)
    hψ2.continuousOn
    (fun x hx ↦ ((hψ2.contDiffAt (isOpen_Ioo.mem_nhds (hδ_sub hx))).differentiableAt
      one_ne_zero).hasDerivAt)
    hψ_zero hψ'_zero hψ''_ge hψ''_at fun x hx ↦ hxm_max hx

/-- **Unsigned $C^3$ interior stationary phase**: if $a < x_0 < b$, $\lambda > 0$,
$\psi \in C^3(a, b)$ satisfies $\psi(x_0) = \psi'(x_0) = 0$, $|\psi''(x)| \ge \lambda$ on $(a, b)$,
and $|\psi''(x_0)| = \lambda$, then
$\left|\int_a^b \sin(r \psi(x))\,dx\right| - \sqrt{\pi} / \sqrt{r\lambda} = o(r^{-1/2})$ as
$r \to \infty$. -/
theorem isLittleO_abs_integral_sin_stationaryPhase_of_contDiffOn
    {ψ : ℝ → ℝ} {a b x₀ lam : ℝ}
    (hax₀ : a < x₀) (hx₀b : x₀ < b) (hlam : 0 < lam)
    (hψ : ContDiffOn ℝ 3 ψ (Ioo a b))
    (hψ_zero : ψ x₀ = 0) (hψ'_zero : deriv ψ x₀ = 0)
    (hψ''_ge : ∀ x ∈ Ioo a b, lam ≤ |deriv (deriv ψ) x|)
    (hψ''_at : |deriv (deriv ψ) x₀| = lam) :
    (fun r : ℝ ↦ |∫ x in a..b, _root_.Real.sin (r * ψ x)| -
        _root_.Real.sqrt _root_.Real.pi / _root_.Real.sqrt (r * lam))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) :=
  isLittleO_abs_of_isLittleO_signed (by split_ifs <;> simp)
    (isLittleO_integral_sin_stationaryPhase_of_contDiffOn hax₀ hx₀b hlam hψ
      hψ_zero hψ'_zero hψ''_ge hψ''_at)

/-! ### Quadratic stationary-phase witness and non-stationary linear decay -/

/-- **Quantitative quadratic stationary-phase witness**: for $\psi(x) = (x - 1/2)^2$ on $[0, 1]$
and every $r > 0$,
$\left|\int_0^1 \sin(r (x - 1/2)^2)\,dx - \sqrt{\pi / (2 r)}\right| \le 4 / r$. -/
theorem abs_integral_sin_sq_shift_sub_le {r : ℝ} (hr : 0 < r) :
    |(∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2) ^ 2)) -
        _root_.Real.sqrt (_root_.Real.pi / (2 * r))| ≤
      4 / r := by
  have hsr_pos : 0 < _root_.Real.sqrt r := _root_.Real.sqrt_pos.mpr hr
  have hsr_sq : _root_.Real.sqrt r ^ 2 = r := _root_.Real.sq_sqrt hr.le
  have hcongr : (∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2) ^ 2)) =
      ∫ x in (0 : ℝ)..1, _root_.Real.sin ((_root_.Real.sqrt r * (x - 1 / 2)) ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1
    rw [mul_pow, hsr_sq]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ _root_.Real.sin ((_root_.Real.sqrt r * s) ^ 2)) (1 / 2 : ℝ) (a := 0) (b := 1)
  rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hshift
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ _root_.Real.sin (t ^ 2)) hsr_pos.ne' (a := -(1 / 2)) (b := 1 / 2)
  simp only [mul_neg, smul_eq_mul, mul_one_div] at hscale
  have hlead : (_root_.Real.sqrt r)⁻¹ * _root_.Real.sqrt (_root_.Real.pi / 2) =
      _root_.Real.sqrt (_root_.Real.pi / (2 * r)) := by
    conv_rhs =>
      rw [show _root_.Real.pi / (2 * r) = (_root_.Real.pi / 2) / r by ring,
        _root_.Real.sqrt_div (by positivity), div_eq_inv_mul]
  rw [hcongr, hshift, hscale, ← hlead, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hsr_pos)]
  calc (_root_.Real.sqrt r)⁻¹ *
        |(∫ x in (-(_root_.Real.sqrt r / 2))..(_root_.Real.sqrt r / 2), _root_.Real.sin (x ^ 2)) -
          _root_.Real.sqrt (_root_.Real.pi / 2)|
      ≤ (_root_.Real.sqrt r)⁻¹ * (2 / (_root_.Real.sqrt r / 2)) :=
        mul_le_mul_of_nonneg_left (abs_integral_sin_sq_sub_le (half_pos hsr_pos))
          (inv_nonneg.mpr hsr_pos.le)
    _ = 4 / (_root_.Real.sqrt r ^ 2) := by field_simp [hsr_pos.ne']; ring
    _ = 4 / r := by rw [hsr_sq]

/-- **Signed asymptotic quadratic stationary-phase witness**: for $\psi(x) = (x - 1/2)^2$ on
$[0, 1]$, instantiating the interior stationary phase theorem gives
$\int_0^1 \sin(r (x - 1/2)^2)\,dx - \sqrt{\pi / (2r)} = o(r^{-1/2})$ as $r \to \infty$. -/
theorem isLittleO_integral_sin_sq_shift :
    (fun r : ℝ ↦ (∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2) ^ 2)) -
        _root_.Real.sqrt (_root_.Real.pi / (2 * r)))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) := by
  have hmain := isLittleO_integral_sin_stationaryPhase
    (ψ := fun x ↦ (x - 1 / 2) ^ 2) (ψ' := fun x ↦ 2 * (x - 1 / 2)) (ψ'' := fun _ ↦ 2)
    (a := 0) (b := 1) (x₀ := 1 / 2) (lam := 2) (δ := 1 / 4) (M := 0)
    (by norm_num) (by norm_num) two_pos (by norm_num) le_rfl
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x _ ↦ (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).congr_deriv (by dsimp; ring))
    (fun x _ ↦ (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul 2).congr_deriv (mul_one 2))
    continuousOn_const (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num) (by norm_num) (fun _ _ ↦ by norm_num)
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
  have hite : (if (0 : ℝ) < 2 then (1 : ℝ) else -1) = 1 := by norm_num
  rw [hite, one_mul, mul_comm r 2, ← _root_.Real.sqrt_div _root_.Real.pi_nonneg]

/-- **Unsigned asymptotic quadratic stationary-phase witness**: for $\psi(x) = (x - 1/2)^2$ on
$[0, 1]$,
$\left|\int_0^1 \sin(r (x - 1/2)^2)\,dx\right| - \sqrt{\pi / (2r)} = o(r^{-1/2})$ as
$r \to \infty$. -/
theorem isLittleO_abs_integral_sin_sq_shift :
    (fun r : ℝ ↦ |∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2) ^ 2)| -
        _root_.Real.sqrt (_root_.Real.pi / (2 * r)))
      =o[atTop] fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) := by
  have hmain := isLittleO_abs_integral_sin_stationaryPhase
    (ψ := fun x ↦ (x - 1 / 2) ^ 2) (ψ' := fun x ↦ 2 * (x - 1 / 2)) (ψ'' := fun _ ↦ 2)
    (a := 0) (b := 1) (x₀ := 1 / 2) (lam := 2) (δ := 1 / 4) (M := 0)
    (by norm_num) (by norm_num) two_pos (by norm_num) le_rfl
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x _ ↦ (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).congr_deriv (by dsimp; ring))
    (fun x _ ↦ (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul 2).congr_deriv (mul_one 2))
    continuousOn_const (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num) (by norm_num) (fun _ _ ↦ by norm_num)
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
  rw [mul_comm r 2, ← _root_.Real.sqrt_div _root_.Real.pi_nonneg]

/-- **Non-stationary linear sine integral witness**: for the non-stationary phase
$\psi(x) = x - 1/2$ on $[0, 1]$ ($\psi(1/2) = 0$ but $\psi'(1/2) = 1 \neq 0$), oddness about
$x = 1/2$ gives $\int_0^1 \sin(r (x - 1/2))\,dx = 0$ for every $r \in \mathbb{R}$. -/
theorem integral_sin_linear_shift_eq_zero (r : ℝ) :
    ∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2)) = 0 := by
  have href : ∀ x : ℝ,
      _root_.Real.sin (r * ((1 - x) - 1 / 2)) = -_root_.Real.sin (r * (x - 1 / 2)) :=
    fun x ↦ by rw [show r * ((1 - x) - 1 / 2) = -(r * (x - 1 / 2)) by ring, _root_.Real.sin_neg]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ _root_.Real.sin (r * (x - 1 / 2))) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hcomp
  have hneg : (∫ x in (0 : ℝ)..1, _root_.Real.sin (r * ((1 - x) - 1 / 2))) =
      -(∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2))) := by
    simp_rw [href, intervalIntegral.integral_neg]
  linarith

/-- **Modulus of the non-stationary linear sine integral witness**: for every $r \in \mathbb{R}$,
$\left|\int_0^1 \sin(r (x - 1/2))\,dx\right| = 0$. -/
theorem abs_integral_sin_linear_shift_eq_zero (r : ℝ) :
    |∫ x in (0 : ℝ)..1, _root_.Real.sin (r * (x - 1 / 2))| = 0 := by
  rw [integral_sin_linear_shift_eq_zero, abs_zero]

/-- **Quantitative $O(r^{-1})$ decay for the non-stationary linear complex exponential**: for
$\psi(x) = x - 1/2$ on $[0, 1]$ and every $r > 0$,
$\left\|\int_0^1 e^{i r (x - 1/2)}\,dx\right\| \le 2 / r$. -/
theorem norm_integral_exp_linear_shift_le {r : ℝ} (hr : 0 < r) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((r * (x - 1 / 2) : ℝ) : ℂ))‖ ≤ 2 / r :=
  norm_integral_exp_I_le_of_monotoneOn_deriv_Ioo zero_le_one hr
    (fun x _ ↦ (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul r).congr_deriv (mul_one r))
    (Or.inl monotoneOn_const)
    (fun _ _ ↦ (abs_of_pos hr).ge)

/-- **Vanishing $r^{1/2}$-rescaled limit for the non-stationary linear phase**: because
$\psi'(1/2) = 1 \neq 0$, the oscillatory integral $\int_0^1 e^{i r (x - 1/2)}\,dx$ decays at rate
$O(r^{-1})$ rather than $\Theta(r^{-1/2})$, so
$\lim_{r \to \infty} \sqrt{r}\,\left\|\int_0^1 e^{i r (x - 1/2)}\,dx\right\| = 0$. -/
theorem tendsto_sqrt_mul_abs_integral_exp_linear_shift :
    Tendsto
      (fun r : ℝ ↦ _root_.Real.sqrt r *
        ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((r * (x - 1 / 2) : ℝ) : ℂ))‖)
      atTop (𝓝 0) := by
  have htend : Tendsto (fun r : ℝ ↦ 2 * r ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  refine squeeze_zero'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦
      mul_nonneg (_root_.Real.sqrt_nonneg r) (norm_nonneg _))
    ?_ htend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  calc _root_.Real.sqrt r *
        ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((r * (x - 1 / 2) : ℝ) : ℂ))‖
      ≤ _root_.Real.sqrt r * (2 / r) :=
        mul_le_mul_of_nonneg_left (norm_integral_exp_linear_shift_le hr)
          (_root_.Real.sqrt_nonneg r)
    _ = 2 * (r ^ (1 / 2 : ℝ) / r ^ (1 : ℝ)) := by
        rw [_root_.Real.sqrt_eq_rpow, _root_.Real.rpow_one]
        ring
    _ = 2 * r ^ (-(1 / 2 : ℝ)) := by
        rw [← _root_.Real.rpow_sub hr]
        norm_num

end PaperLib.Real
