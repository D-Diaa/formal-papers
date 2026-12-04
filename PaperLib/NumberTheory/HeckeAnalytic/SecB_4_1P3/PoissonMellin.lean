module

public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mellin–Poisson Summation on Geometric Progressions and Geometric Vertical Integrals

This module develops the Mellin–Poisson summation formula on geometric progressions
$\{\theta^k : k \in \mathbb{Z}\}$ for $\theta > 1$, together with its imaginary-axis and
one-sided specializations and geometric-series vertical Mellin integrals.

## Main declarations

- `TauCeti.LFunctions.summable_mellin_progression`,
  `TauCeti.LFunctions.summable_rpow_mul_exp_mul_comp_rpow`,
  `TauCeti.LFunctions.tsum_mellin_eq_log_mul_tsum_zpow`: Mellin–Poisson summation formula on
  $\{\theta^k : k \in \mathbb{Z}\}$ with vertical shift $c$ and phase $\alpha$.
- `TauCeti.LFunctions.tsum_mellin_imag_eq_log_mul_tsum_zpow`,
  `TauCeti.LFunctions.tsum_mellin_imag_eq_log_mul_tsum_pnat_of_support_Ioi_one`:
  imaginary-axis ($c = 0$) and one-sided ($\mathrm{supp}(f) \subseteq (1, \infty)$) corollaries
  for a unit-modulus twist $\omega$.
- `TauCeti.LFunctions.verticalIntegral_log_div_one_sub_eq_neg_tsum_mellinInv`,
  `TauCeti.LFunctions.verticalIntegral_log_div_one_sub_eq_tsum_mellinInv_of_neg`,
  `TauCeti.LFunctions.verticalIntegral_sub_verticalIntegral_mellin_eq_neg_tsum`:
  vertical Mellin integrals against $(\log \theta) / (1 - \omega^{-1} \theta^s)$ for
  $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(s) < 0$, and their difference via Mellin inversion.

## Source correspondence

- Mellin–Poisson summation on geometric progressions:
  `TauCeti.LFunctions.summable_mellin_progression`,
  `TauCeti.LFunctions.summable_rpow_mul_exp_mul_comp_rpow`,
  `TauCeti.LFunctions.tsum_mellin_eq_log_mul_tsum_zpow`,
  `TauCeti.LFunctions.tsum_mellin_imag_eq_log_mul_tsum_zpow`,
  `TauCeti.LFunctions.tsum_mellin_imag_eq_log_mul_tsum_pnat_of_support_Ioi_one`.
- Geometric-series vertical Mellin integrals:
  `TauCeti.LFunctions.verticalIntegral_log_div_one_sub_eq_neg_tsum_mellinInv`,
  `TauCeti.LFunctions.verticalIntegral_log_div_one_sub_eq_tsum_mellinInv_of_neg`,
  `TauCeti.LFunctions.verticalIntegral_sub_verticalIntegral_mellin_eq_neg_tsum`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped FourierTransform Topology

namespace TauCeti.LFunctions

/-! ### Logarithmic-coordinate Mellin transform -/

private lemma integral_comp_neg_real (g : ℝ → ℂ) : (∫ u : ℝ, g (-u)) = ∫ u : ℝ, g u := by
  simpa using Measure.integral_comp_mul_left g (-1 : ℝ)

/-- Logarithmic change of variables for the Mellin transform with integrand ordered as
`f (Real.exp u) * Complex.exp (s * u)`. -/
private lemma mellin_eq_integral_comp_exp_mul (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ u : ℝ, f (Real.exp u) * Complex.exp (s * (u : ℂ)) := by
  have h1 : mellin f s = ∫ u : ℝ, Complex.exp (-s * (u : ℂ)) * f (Real.exp (-u)) := by
    rw [mellin_eq_fourier, fourier_eq']
    congr 1 with u
    have hre : ((Real.exp (-s.re * u) : ℝ) : ℂ) = Complex.exp (-(s.re : ℂ) * (u : ℂ)) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    simp only [smul_eq_mul, Complex.real_smul, RCLike.inner_apply, conj_trivial]
    rw [hre, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    conv_rhs => rw [← Complex.re_add_im s]
    push_cast
    field_simp [hpi]
    ring
  rw [h1, ← integral_comp_neg_real (fun u : ℝ ↦ f (Real.exp u) * Complex.exp (s * (u : ℂ)))]
  congr 1 with u
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-! ### Auxiliary lemmas for Mellin–Poisson summation -/

private lemma tendsto_cocompact_affine {a b : ℝ} (ha : a ≠ 0) :
    Tendsto (fun x : ℝ ↦ a * x + b) (cocompact ℝ) (cocompact ℝ) := by
  have h := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).isClosedEmbedding
    |>.tendsto_cocompact
  exact h.congr fun _ ↦ rfl

private lemma isBigO_rpow_comp_affine_atTop {b a d : ℝ} (ha : a ≠ 0) :
    (fun x : ℝ ↦ |a * x + d| ^ (-b)) =O[atTop] (fun x : ℝ ↦ |x| ^ (-b)) := by
  have h1 : (fun x : ℝ ↦ |a * x + d| / |x|) =ᶠ[atTop] (fun x : ℝ ↦ |a + d / x|) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← abs_div, add_div, mul_div_cancel_right₀ _ hx.ne']
  have hlim : Tendsto (fun x : ℝ ↦ |a * x + d| / |x|) atTop (𝓝 |a|) := by
    refine Tendsto.congr' h1.symm ?_
    have h0 : Tendsto (fun x : ℝ ↦ a + d / x) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using h0.abs
  have hbig : (fun x : ℝ ↦ (|a * x + d| / |x|) ^ (-b)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hlim.rpow_const (Or.inl (abs_ne_zero.mpr ha))).isBigO_one ℝ
  have hmul := hbig.mul (isBigO_refl (fun x : ℝ ↦ |x| ^ (-b)) atTop)
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [div_rpow (abs_nonneg _) (abs_nonneg _), div_mul_cancel₀]
  exact (rpow_pos_of_pos (abs_pos.mpr hx.ne') _).ne'

private lemma isBigO_rpow_comp_affine {b a d : ℝ} (ha : a ≠ 0) :
    (fun x : ℝ ↦ |a * x + d| ^ (-b)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-b)) := by
  have hbot : (fun x : ℝ ↦ |a * x + d| ^ (-b)) =O[atBot] (fun x : ℝ ↦ |x| ^ (-b)) := by
    have h := (isBigO_rpow_comp_affine_atTop (b := b) (a := -a) (d := d)
      (neg_ne_zero.mpr ha)).comp_tendsto tendsto_neg_atBot_atTop
    refine h.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · simp [Function.comp_apply]
    · simp [Function.comp_apply]
  simpa [cocompact_eq_atBot_atTop, isBigO_sup] using
    ⟨hbot, isBigO_rpow_comp_affine_atTop (b := b) (d := d) ha⟩

private lemma fourier_scaled_exp_eq_mellin {θ : ℝ} (hθ : 1 < θ) (c α : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun v : ℝ ↦ ((Real.exp (-c * (v * Real.log θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ)) * f (Real.exp (-(v * Real.log θ)))) ξ =
      (Real.log θ : ℂ)⁻¹ *
        mellin f ((c : ℂ) + (Complex.I * ((α : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ))) /
          (Real.log θ : ℂ)) := by
  set L : ℝ := Real.log θ
  have hL : 0 < L := Real.log_pos hθ
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  let s : ℂ := (c : ℂ) + (Complex.I * ((α : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ))) / (L : ℂ)
  rw [fourier_eq', mellin_eq_integral_comp_exp_mul,
    ← integral_comp_neg_real (fun u : ℝ ↦ f (Real.exp u) * Complex.exp (s * (u : ℂ)))]
  have hcomp := Measure.integral_comp_mul_right
    (fun u : ℝ ↦ f (Real.exp (-u)) * Complex.exp (s * ((-u : ℝ) : ℂ))) L
  have hcomp' :
      (∫ v : ℝ, f (Real.exp (-(v * L))) * Complex.exp (s * ((-(v * L) : ℝ) : ℂ))) =
        (L : ℂ)⁻¹ * ∫ u : ℝ, f (Real.exp (-u)) * Complex.exp (s * ((-u : ℝ) : ℂ)) := by
    simpa [abs_of_pos (inv_pos.mpr hL), Complex.real_smul] using hcomp
  rw [← hcomp']
  congr 1 with v
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp : ((Real.exp (-c * (v * L)) : ℝ) : ℂ) =
      Complex.exp (-(c : ℂ) * ((v : ℂ) * (L : ℂ))) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hexp]
  have hmul : Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
      (Complex.exp (-(c : ℂ) * ((v : ℂ) * (L : ℂ))) *
        Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ)) * f (Real.exp (-(v * L)))) =
      f (Real.exp (-(v * L))) *
        (Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
          Complex.exp (-(c : ℂ) * ((v : ℂ) * (L : ℂ))) *
          Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ))) := by ring
  rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  dsimp only [s]
  push_cast
  field_simp [hLc]
  ring

private lemma isBigO_scaled_exp_of_decay {θ : ℝ} (hθ : 1 < θ) {c α b : ℝ} {f : ℝ → ℂ}
    (hf_decay : (fun u : ℝ ↦ Real.exp (c * u) • f (Real.exp u)) =O[cocompact ℝ]
      (fun u : ℝ ↦ |u| ^ (-b))) :
    (fun v : ℝ ↦ ((Real.exp (-c * (v * Real.log θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ)) * f (Real.exp (-(v * Real.log θ)))) =O[
        cocompact ℝ]
      (fun v : ℝ ↦ |v| ^ (-b)) := by
  set L : ℝ := Real.log θ
  have hL : 0 < L := Real.log_pos hθ
  have ht : Tendsto (fun v : ℝ ↦ (-L) * v + 0) (cocompact ℝ) (cocompact ℝ) :=
    tendsto_cocompact_affine (neg_ne_zero.mpr hL.ne')
  have htrans := (hf_decay.comp_tendsto ht).trans
    (isBigO_rpow_comp_affine (b := b) (a := -L) (d := 0) (neg_ne_zero.mpr hL.ne'))
  refine IsBigO.of_norm_left (htrans.norm_left.congr' (Eventually.of_forall fun v ↦ ?_)
    EventuallyEq.rfl)
  dsimp only [Function.comp_apply]
  have hphase : ‖Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ))‖ = 1 := by
    have harg : -Complex.I * (α : ℂ) * (v : ℂ) = (((-α * v : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have harg1 : (-L) * v + 0 = -(v * L) := by ring
  have harg2 : c * (-(v * L)) = -c * (v * L) := by ring
  rw [harg1, harg2, norm_mul, norm_mul, hphase, mul_one, Complex.real_smul, norm_mul]

private lemma isBigO_fourier_scaled_exp_of_decay {θ : ℝ} (hθ : 1 < θ) {c α b : ℝ} {f : ℝ → ℂ}
    (hmellin_decay : (fun t : ℝ ↦ mellin f ((c : ℂ) + (t : ℂ) * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ ↦ |t| ^ (-b))) :
    𝓕 (fun v : ℝ ↦ ((Real.exp (-c * (v * Real.log θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ)) * f (Real.exp (-(v * Real.log θ)))) =O[
        cocompact ℝ]
      (fun ξ : ℝ ↦ |ξ| ^ (-b)) := by
  set L : ℝ := Real.log θ
  have hL : 0 < L := Real.log_pos hθ
  have ha : 2 * Real.pi / L ≠ 0 := by positivity
  have ht : Tendsto (fun ξ : ℝ ↦ (2 * Real.pi / L) * ξ + α / L) (cocompact ℝ) (cocompact ℝ) :=
    tendsto_cocompact_affine ha
  have hscaled := ((hmellin_decay.comp_tendsto ht).trans
    (isBigO_rpow_comp_affine (b := b) (a := 2 * Real.pi / L) (d := α / L) ha)).const_mul_left
    (L : ℂ)⁻¹
  refine hscaled.congr' (Eventually.of_forall fun ξ ↦ ?_) EventuallyEq.rfl
  rw [fourier_scaled_exp_eq_mellin hθ c α f ξ]
  dsimp only [Function.comp_apply]
  congr 2
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  change (c : ℂ) + (((2 * Real.pi / L * ξ + α / L : ℝ) : ℂ) * Complex.I) =
    (c : ℂ) + Complex.I * ((α : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ)) / (L : ℂ)
  push_cast
  field_simp [hLc]
  ring

/-! ### Mellin–Poisson summation on geometric progressions -/

/-- Summability of the Mellin-side series in the Mellin–Poisson summation formula on
`{θ ^ k : k : ℤ}` for `θ > 1`. -/
theorem summable_mellin_progression {θ : ℝ} (hθ : 1 < θ) (c α : ℝ) {f : ℝ → ℂ} {b : ℝ}
    (hb : 1 < b)
    (hmellin_decay : (fun t : ℝ ↦ mellin f ((c : ℂ) + (t : ℂ) * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ ↦ |t| ^ (-b))) :
    Summable (fun m : ℤ ↦ mellin f ((c : ℂ) +
      (Complex.I * ((α : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ))) / (Real.log θ : ℂ))) := by
  have hF := isBigO_fourier_scaled_exp_of_decay hθ (c := c) (α := α) hmellin_decay
  have hsum : Summable (fun m : ℤ ↦
      𝓕 (fun v : ℝ ↦ ((Real.exp (-c * (v * Real.log θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ)) * f (Real.exp (-(v * Real.log θ)))) m) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hF.comp_tendsto Int.tendsto_coe_cofinite)
  have hL : (Real.log θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hθ).ne'
  refine (hsum.mul_left (Real.log θ : ℂ)).congr fun m ↦ ?_
  rw [fourier_scaled_exp_eq_mellin hθ c α f (m : ℝ), ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  rfl

/-- Summability of the geometric-progression series in the Mellin–Poisson summation formula on
`{θ ^ k : k : ℤ}` for `θ > 1`. -/
theorem summable_rpow_mul_exp_mul_comp_rpow {θ : ℝ} (hθ : 1 < θ) (c α : ℝ) {f : ℝ → ℂ} {b : ℝ}
    (hb : 1 < b)
    (hf_decay : (fun u : ℝ ↦ Real.exp (c * u) • f (Real.exp u)) =O[cocompact ℝ]
      (fun u : ℝ ↦ |u| ^ (-b))) :
    Summable (fun k : ℤ ↦ ((θ ^ (c * (k : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (α : ℂ) * (k : ℂ)) * f (θ ^ (k : ℝ))) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hF := isBigO_scaled_exp_of_decay hθ (c := c) (α := α) hf_decay
  have hsum : Summable (fun k : ℤ ↦
      ((Real.exp (-c * ((k : ℝ) * Real.log θ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (α : ℂ) * ((k : ℝ) : ℂ)) *
        f (Real.exp (-((k : ℝ) * Real.log θ)))) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hF.comp_tendsto Int.tendsto_coe_cofinite)
  refine (Equiv.neg ℤ).summable_iff.mp (hsum.congr fun k ↦ ?_)
  simp only [Function.comp_apply, Equiv.neg_apply]
  have h1 : Real.exp (-((k : ℝ) * Real.log θ)) = θ ^ ((-k : ℤ) : ℝ) := by
    rw [Real.rpow_def_of_pos hθ0]; congr 1; push_cast; ring
  have h2 : Real.exp (-c * ((k : ℝ) * Real.log θ)) = θ ^ (c * ((-k : ℤ) : ℝ)) := by
    rw [Real.rpow_def_of_pos hθ0]; congr 1; push_cast; ring
  rw [h1, h2]
  congr 3
  push_cast
  ring

/-- Mellin–Poisson summation formula on the geometric progression `{θ ^ k : k : ℤ}` (`θ > 1`) with
vertical shift `c` and phase `α`: under `|·| ^ (-b)` (`b > 1`) decay on both sides, the discrete
vertical Mellin sum equals `log θ` times the twisted geometric-progression sum. -/
theorem tsum_mellin_eq_log_mul_tsum_zpow {θ : ℝ} (hθ : 1 < θ) (c α : ℝ) {f : ℝ → ℂ} {b : ℝ}
    (hb : 1 < b) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_decay : (fun u : ℝ ↦ Real.exp (c * u) • f (Real.exp u)) =O[cocompact ℝ]
      (fun u : ℝ ↦ |u| ^ (-b)))
    (hmellin_decay : (fun t : ℝ ↦ mellin f ((c : ℂ) + (t : ℂ) * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ ↦ |t| ^ (-b))) :
    ∑' m : ℤ, mellin f ((c : ℂ) +
        (Complex.I * ((α : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ))) / (Real.log θ : ℂ)) =
      (Real.log θ : ℂ) * ∑' k : ℤ, ((θ ^ (c * (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (α : ℂ) * (k : ℂ)) * f (θ ^ (k : ℝ)) := by
  set L : ℝ := Real.log θ
  have hL : 0 < L := Real.log_pos hθ
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let F : ℝ → ℂ := fun v ↦
    ((Real.exp (-c * (v * L)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ)) * f (Real.exp (-(v * L)))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun v : ℝ ↦ ((Real.exp (-c * (v * L)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
    have h2 : Continuous (fun v : ℝ ↦ Complex.exp (-Complex.I * (α : ℂ) * (v : ℂ))) :=
      Complex.continuous_exp.comp (by fun_prop)
    have h3 : Continuous (fun v : ℝ ↦ f (Real.exp (-(v * L)))) :=
      hf_cont.comp_continuous (Real.continuous_exp.comp (by fun_prop)) fun _ ↦ Real.exp_pos _
    exact (h1.mul h2).mul h3
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hF_cont hb
    (isBigO_scaled_exp_of_decay hθ hf_decay)
    (isBigO_fourier_scaled_exp_of_decay hθ hmellin_decay) 0
  have h_lhs : ∑' k : ℤ, F (0 + (k : ℝ)) =
      ∑' k : ℤ, ((θ ^ (c * (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (α : ℂ) * (k : ℂ)) * f (θ ^ (k : ℝ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [F, Equiv.neg_apply, zero_add]
    have h1 : Real.exp (-(((-k : ℤ) : ℝ) * L)) = θ ^ (k : ℝ) := by
      rw [Real.rpow_def_of_pos hθ0]; congr 1; push_cast; ring
    have h2 : Real.exp (-c * (((-k : ℤ) : ℝ) * L)) = θ ^ (c * (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hθ0]; congr 1; push_cast; ring
    rw [h1, h2]
    congr 3
    push_cast
    ring
  have h_rhs : ∑' m : ℤ, 𝓕 F (m : ℝ) * fourier m ((0 : ℝ) : UnitAddCircle) =
      (L : ℂ)⁻¹ * ∑' m : ℤ, mellin f ((c : ℂ) +
        (Complex.I * ((α : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ))) / (L : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hfev : fourier m ((0 : ℝ) : UnitAddCircle) = 1 := fourier_eval_zero m
    rw [hfev, mul_one, fourier_scaled_exp_eq_mellin hθ c α f (m : ℝ)]
    rfl
  rw [h_lhs, h_rhs] at hpois
  have hfinal := congrArg ((L : ℂ) * ·) hpois
  rw [← mul_assoc, mul_inv_cancel₀ hLc, one_mul] at hfinal
  exact hfinal.symm

/-! ### Imaginary-axis and one-sided corollaries -/

/-- Imaginary-axis (`c = 0`) Mellin–Poisson summation on `{θ ^ k : k : ℤ}` with a unit-modulus
twist `ω` (`‖ω‖ = 1`). -/
theorem tsum_mellin_imag_eq_log_mul_tsum_zpow {θ : ℝ} (hθ : 1 < θ) {ω : ℂ} (hω : ‖ω‖ = 1)
    {f : ℝ → ℂ} {b : ℝ} (hb : 1 < b) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_decay : (fun u : ℝ ↦ f (Real.exp u)) =O[cocompact ℝ] (fun u : ℝ ↦ |u| ^ (-b)))
    (hmellin_decay : (fun t : ℝ ↦ mellin f ((t : ℂ) * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ ↦ |t| ^ (-b))) :
    ∑' m : ℤ, mellin f
        ((Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ)) =
      (Real.log θ : ℂ) * ∑' k : ℤ, ω ^ k * f (θ ^ (k : ℝ)) := by
  have hω0 : ω ≠ 0 := by intro h0; simp [h0] at hω
  have hlog : Complex.log ω = (Complex.arg ω : ℂ) * Complex.I := by
    rw [Complex.log, hω, Real.log_one, ofReal_zero, zero_add]
  have hexp_arg : Complex.exp (Complex.I * (Complex.arg ω : ℂ)) = ω := by
    rw [mul_comm, ← hlog, Complex.exp_log hω0]
  have hmain := tsum_mellin_eq_log_mul_tsum_zpow hθ 0 (Complex.arg ω) hb hf_cont
    (by simpa using hf_decay) (by simpa using hmellin_decay)
  have h_lhs : ∑' m : ℤ, mellin f
        ((Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ)) =
      ∑' m : ℤ, mellin f (((0 : ℝ) : ℂ) +
        (Complex.I * ((Complex.arg ω : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ))) / (Real.log θ : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    congr 1; rw [ofReal_zero, zero_add, hlog]; ring
  have h_rhs : ∑' k : ℤ, ((θ ^ (0 * (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg ω : ℂ) * (k : ℂ)) * f (θ ^ (k : ℝ)) =
      ∑' k : ℤ, ω ^ k * f (θ ^ (k : ℝ)) := by
    refine tsum_congr fun k ↦ ?_
    rw [zero_mul, Real.rpow_zero, ofReal_one, one_mul,
      mul_comm (Complex.I * (Complex.arg ω : ℂ)), Complex.exp_int_mul, hexp_arg]
  rw [h_lhs, hmain, h_rhs]

/-- One-sided (`supp f ⊆ (1, ∞)`) imaginary-axis Mellin–Poisson summation on `{θ ^ k : k : ℕ+}`
for `θ > 1` and a unit-modulus twist `ω` (`‖ω‖ = 1`). -/
theorem tsum_mellin_imag_eq_log_mul_tsum_pnat_of_support_Ioi_one {θ : ℝ} (hθ : 1 < θ) {ω : ℂ}
    (hω : ‖ω‖ = 1) {f : ℝ → ℂ} {b : ℝ} (hb : 1 < b) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_supp : ∀ x ≤ (1 : ℝ), f x = 0)
    (hf_decay : (fun u : ℝ ↦ f (Real.exp u)) =O[cocompact ℝ] (fun u : ℝ ↦ |u| ^ (-b)))
    (hmellin_decay : (fun t : ℝ ↦ mellin f ((t : ℂ) * Complex.I)) =O[cocompact ℝ]
      (fun t : ℝ ↦ |t| ^ (-b))) :
    ∑' m : ℤ, mellin f
        ((Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ)) =
      (Real.log θ : ℂ) * ∑' k : ℕ+, ω ^ (k : ℕ) * f (θ ^ (k : ℕ)) := by
  rw [tsum_mellin_imag_eq_log_mul_tsum_zpow hθ hω hb hf_cont hf_decay hmellin_decay]
  congr 1
  have hinj : Function.Injective (fun k : ℕ+ ↦ (k : ℤ)) := fun _ _ h ↦
    PNat.coe_injective (Int.ofNat.inj h)
  have hsupp : Function.support (fun k : ℤ ↦ ω ^ k * f (θ ^ (k : ℝ))) ⊆
      Set.range (fun k : ℕ+ ↦ (k : ℤ)) := by
    intro k hk
    by_contra hnot
    have hk_le : k ≤ 0 := by
      by_contra hpos
      push Not at hpos
      refine hnot ⟨⟨k.toNat, by omega⟩, ?_⟩
      change (k.toNat : ℤ) = k
      omega
    have hpow_le : θ ^ (k : ℝ) ≤ 1 := by
      have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk_le
      calc θ ^ (k : ℝ) ≤ θ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hθ.le hk_r
        _ = 1 := Real.rpow_zero θ
    exact hk (by dsimp only; rw [hf_supp _ hpow_le, mul_zero])
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  rw [zpow_natCast, Int.cast_natCast, Real.rpow_natCast]

/-! ### Geometric-series vertical Mellin integrals -/

private lemma norm_inv_mul_cpow_vertical {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ} (hω : ‖ω‖ = 1) (t : ℝ) :
    ‖ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ = θ ^ a := by
  rw [norm_mul, norm_inv, hω, inv_one, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hθ)]
  simp

private lemma vertical_geom_ratio_pos {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ} (hω : ‖ω‖ = 1) (ha : 0 < a)
    (t : ℝ) :
    (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      -∑' k : ℕ+, ω ^ (k : ℕ) * (θ : ℂ) ^ (-((k : ℕ) : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hω0 : ω ≠ 0 := by intro h0; simp [h0] at hω
  set s : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  set z : ℂ := ω * (θ : ℂ) ^ (-s)
  have hznorm : ‖z‖ < 1 := by
    have hnorm : ‖z‖ = θ ^ (-a) := by
      dsimp only [z, s]
      rw [norm_mul, hω, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hθ0]
      simp
    rw [hnorm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hθ (neg_lt_zero.mpr ha)
  have hz_inv : z⁻¹ = ω⁻¹ * (θ : ℂ) ^ s := by
    dsimp only [z]; rw [mul_inv, Complex.cpow_neg, inv_inv]
  have h1_sub : (1 - ω⁻¹ * (θ : ℂ) ^ s)⁻¹ = -(z * (1 - z)⁻¹) := by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hznorm; exact lt_irrefl 1 hznorm
    have hz0 : z ≠ 0 := mul_ne_zero hω0 <| by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hθ0.ne')]; exact Complex.exp_ne_zero _
    have hsub_ne : 1 - z⁻¹ ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h0).symm).symm)
    rw [← hz_inv]
    apply mul_left_cancel₀ hsub_ne
    rw [mul_inv_cancel₀ hsub_ne]
    field_simp [hne, hz0]
    ring
  rw [h1_sub, ← tsum_geometric_of_norm_lt_one hznorm, ← tsum_mul_left]
  congr 1
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hn : ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) = n + 1 := rfl
  rw [hn, ← pow_succ']
  dsimp only [z]
  rw [mul_pow, ← Complex.cpow_nat_mul]
  congr 2
  ring

private lemma vertical_geom_ratio_neg {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ} (hω : ‖ω‖ = 1) (ha : a < 0)
    (t : ℝ) :
    (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      ∑' k : ℕ, ω⁻¹ ^ k * (θ : ℂ) ^ ((k : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  set s : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  set z : ℂ := ω⁻¹ * (θ : ℂ) ^ s
  have hznorm : ‖z‖ < 1 := by
    rw [norm_inv_mul_cpow_vertical hθ hω t]
    exact Real.rpow_lt_one_of_one_lt_of_neg hθ ha
  rw [← tsum_geometric_of_norm_lt_one hznorm]
  refine tsum_congr fun k ↦ ?_
  dsimp only [z]
  rw [mul_pow, ← Complex.cpow_nat_mul]

/-- Vertical Mellin integral against `(log θ) / (1 - ω⁻¹ * θ ^ s)` on the line `Re s = a > 0`
expands as `-(log θ)` times the geometric sum of inverse Mellin transforms at `θ ^ k` (`k : ℕ+`). -/
theorem verticalIntegral_log_div_one_sub_eq_neg_tsum_mellinInv {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (ha : 0 < a) {Φ : ℂ → ℂ} (hΦ : Complex.VerticalIntegrable Φ a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I))) =
      -(Real.log θ : ℂ) * ∑' k : ℕ+, ω ^ (k : ℕ) * mellinInv a Φ (θ ^ (k : ℕ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let F : ℕ+ → ℝ → ℂ := fun k t ↦
    Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      (ω ^ (k : ℕ) * (θ : ℂ) ^ (-((k : ℕ) : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)))
  have hF_norm : ∀ k : ℕ+, ∀ t : ℝ,
      ‖F k t‖ = (θ ^ (-a)) ^ (k : ℕ) * ‖Φ ((a : ℂ) + (t : ℂ) * I)‖ := by
    intro k t
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, hω, one_pow, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hθ0]
    have hre : (-((k : ℕ) : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)).re = -((k : ℕ) : ℝ) * a := by
      simp
    rw [hre, mul_comm (‖Φ _‖)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]; congr 1; ring
  have hF_meas : ∀ k : ℕ+, AEStronglyMeasurable (F k) volume := fun k ↦
    hΦ.aestronglyMeasurable.mul <| Continuous.aestronglyMeasurable <|
      continuous_const.mul <| Continuous.cpow continuous_const (by fun_prop) fun _ ↦
        Or.inl (by simp [hθ0])
  have hF_int : ∀ k : ℕ+, Integrable (F k) volume := fun k ↦
    (hΦ.norm.const_mul _).mono' (hF_meas k) (Eventually.of_forall fun t ↦ (hF_norm k t).le)
  have hF_sum : Summable (fun k : ℕ+ ↦ ∫ t : ℝ, ‖F k t‖) := by
    have hgeom : Summable (fun k : ℕ+ ↦ (θ ^ (-a)) ^ (k : ℕ)) :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg hθ0.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hθ (neg_lt_zero.mpr ha))).comp_injective
        PNat.coe_injective
    refine (hgeom.mul_right (∫ t : ℝ, ‖Φ ((a : ℂ) + (t : ℂ) * I)‖)).congr fun k ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (hF_norm k t).symm)
  have hpoint : ∀ t : ℝ,
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I))) =
        -(Real.log θ : ℂ) * ∑' k : ℕ+, F k t := fun t ↦ by
    rw [div_eq_mul_inv, vertical_geom_ratio_pos hθ hω ha t, mul_neg, mul_neg,
      ← mul_assoc, mul_comm (Φ _), mul_assoc, ← tsum_mul_left, neg_mul]
  simp_rw [hpoint, integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← mul_assoc,
    mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]
  have hterm : ∫ t : ℝ, F k t =
      ω ^ (k : ℕ) * ∫ t : ℝ, ((θ ^ (k : ℕ) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) *
        Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    congr 1 with t
    dsimp only [F]
    have hpow : ((θ ^ (k : ℕ) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) =
        (θ : ℂ) ^ (-((k : ℕ) : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg hθ0.le]
      congr 1; push_cast; ring
    rw [hpow]; ring
  rw [hterm]; simp only [smul_eq_mul]; ring

/-- Vertical Mellin integral against `(log θ) / (1 - ω⁻¹ * θ ^ s)` on the line `Re s = a < 0`
expands as `log θ` times the geometric sum of inverse Mellin transforms at `θ ^ (-k)` (`k : ℕ`). -/
theorem verticalIntegral_log_div_one_sub_eq_tsum_mellinInv_of_neg {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (ha : a < 0) {Φ : ℂ → ℂ} (hΦ : Complex.VerticalIntegrable Φ a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I))) =
      (Real.log θ : ℂ) * ∑' k : ℕ, ω⁻¹ ^ k * mellinInv a Φ ((θ : ℝ) ^ (-(k : ℤ))) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let F : ℕ → ℝ → ℂ := fun k t ↦
    Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      (ω⁻¹ ^ k * (θ : ℂ) ^ ((k : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)))
  have hF_norm : ∀ k : ℕ, ∀ t : ℝ, ‖F k t‖ = (θ ^ a) ^ k * ‖Φ ((a : ℂ) + (t : ℂ) * I)‖ := by
    intro k t
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, hω, inv_one, one_pow, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hθ0]
    have hre : ((k : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)).re = (k : ℝ) * a := by simp
    rw [hre, mul_comm (‖Φ _‖)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, mul_comm]
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦
    hΦ.aestronglyMeasurable.mul <| Continuous.aestronglyMeasurable <|
      continuous_const.mul <| Continuous.cpow continuous_const (by fun_prop) fun _ ↦
        Or.inl (by simp [hθ0])
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦
    (hΦ.norm.const_mul _).mono' (hF_meas k) (Eventually.of_forall fun t ↦ (hF_norm k t).le)
  have hF_sum : Summable (fun k : ℕ ↦ ∫ t : ℝ, ‖F k t‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (θ ^ a) ^ k) :=
      summable_geometric_of_lt_one (Real.rpow_nonneg hθ0.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hθ ha)
    refine (hgeom.mul_right (∫ t : ℝ, ‖Φ ((a : ℂ) + (t : ℂ) * I)‖)).congr fun k ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (hF_norm k t).symm)
  have hpoint : ∀ t : ℝ,
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I))) =
        (Real.log θ : ℂ) * ∑' k : ℕ, F k t := fun t ↦ by
    rw [div_eq_mul_inv, vertical_geom_ratio_neg hθ hω ha t, ← mul_assoc, mul_comm (Φ _),
      mul_assoc, ← tsum_mul_left]
  simp_rw [hpoint, integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← mul_assoc,
    mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]
  have hterm : ∫ t : ℝ, F k t =
      ω⁻¹ ^ k * ∫ t : ℝ, (((θ : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) *
        Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    congr 1 with t
    dsimp only [F]
    have hpow : (((θ : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) =
        (θ : ℂ) ^ ((k : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg hθ0.le]
      congr 1; push_cast; ring
    rw [hpow]; ring
  rw [hterm]; simp only [smul_eq_mul]; ring

private lemma norm_mellinInv_le (σ : ℝ) (Φ : ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    ‖mellinInv σ Φ x‖ ≤ ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖) * x ^ (-σ) := by
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) • Φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      x ^ (-σ) * ∫ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1 with y
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  calc (1 / (2 * Real.pi)) *
        ‖∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) • Φ ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (-σ) * ∫ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖) * x ^ (-σ) := by ring

/-- Difference of the vertical Mellin integrals at `Re s = a` and `Re s = -a` (`a > 0`) for
`mellin f` against `(log θ) / (1 - ω⁻¹ * θ ^ s)`, yielding `-(log θ)` times the full two-sided
geometric-progression sum `∑' k : ℤ, ω ^ k * f (θ ^ k)`. -/
theorem verticalIntegral_sub_verticalIntegral_mellin_eq_neg_tsum {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (ha : 0 < a) {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Ioi 0))
    (hconv_pos : MellinConvergent f a) (hconv_neg : MellinConvergent f (-a))
    (hvert_pos : Complex.VerticalIntegrable (mellin f) a)
    (hvert_neg : Complex.VerticalIntegrable (mellin f) (-a)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin f ((a : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)))) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin f (((-a : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ (((-a : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) =
      -(Real.log θ : ℂ) * ∑' k : ℤ, ω ^ k * f (θ ^ (k : ℝ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hr : θ ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hθ (neg_lt_zero.mpr ha)
  rw [verticalIntegral_log_div_one_sub_eq_neg_tsum_mellinInv hθ hω ha hvert_pos,
    verticalIntegral_log_div_one_sub_eq_tsum_mellinInv_of_neg hθ hω (neg_lt_zero.mpr ha) hvert_neg]
  have hpos_eq : ∀ k : ℕ+, mellinInv a (mellin f) (θ ^ (k : ℕ)) = f (θ ^ (k : ℕ)) := fun k ↦
    mellinInv_mellin_eq a f (pow_pos hθ0 _) hconv_pos hvert_pos
      (hf_cont.continuousAt (Ioi_mem_nhds (pow_pos hθ0 _)))
  have hneg_eq : ∀ k : ℕ,
      mellinInv (-a) (mellin f) ((θ : ℝ) ^ (-(k : ℤ))) = f ((θ : ℝ) ^ (-(k : ℤ))) := fun k ↦
    mellinInv_mellin_eq (-a) f (zpow_pos hθ0 _) (by simpa using hconv_neg) hvert_neg
      (hf_cont.continuousAt (Ioi_mem_nhds (zpow_pos hθ0 _)))
  simp_rw [hpos_eq, hneg_eq]
  have hsum_pos : Summable (fun k : ℕ+ ↦ ω ^ (k : ℕ) * f (θ ^ (k : ℕ))) := by
    have hgeom := ((summable_geometric_of_lt_one (Real.rpow_nonneg hθ0.le _) hr).comp_injective
      PNat.coe_injective).mul_left ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖mellin f ((a : ℂ) + (y : ℂ) * I)‖)
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [norm_mul, norm_pow, hω, one_pow, one_mul, ← hpos_eq k]
    refine (norm_mellinInv_le a (mellin f) (pow_pos hθ0 _)).trans_eq ?_
    dsimp only [Function.comp_apply]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hθ0.le, mul_comm]
  have hsum_neg : Summable (fun k : ℕ ↦ ω⁻¹ ^ k * f ((θ : ℝ) ^ (-(k : ℤ)))) := by
    have hgeom := (summable_geometric_of_lt_one (Real.rpow_nonneg hθ0.le _) hr).mul_left
      ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖mellin f (((-a : ℝ) : ℂ) + (y : ℂ) * I)‖)
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_inv, hω, inv_one, one_pow, one_mul, ← hneg_eq k]
    refine (norm_mellinInv_le (-a) (mellin f) (zpow_pos hθ0 _)).trans_eq ?_
    congr 1
    rw [← Real.rpow_intCast, ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hθ0.le]
    congr 1; push_cast; ring
  have hsplit : ∑' k : ℤ, ω ^ k * f (θ ^ (k : ℝ)) =
      (∑' k : ℕ+, ω ^ (k : ℕ) * f (θ ^ (k : ℕ))) +
        ∑' k : ℕ, ω⁻¹ ^ k * f ((θ : ℝ) ^ (-(k : ℤ))) := by
    let e : ℕ+ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun k : ℕ+ ↦ (k : ℤ)) (fun k : ℕ ↦ -(k : ℤ))
        invFun := fun z ↦
          if h : 0 < z then Sum.inl ⟨z.toNat, by omega⟩ else Sum.inr (-z).toNat
        left_inv := by
          rintro (k | k)
          · simp only [Sum.elim_inl, Int.natCast_pos, k.pos, ↓reduceDIte, Int.toNat_natCast]
            rfl
          · simp
        right_inv := by
          intro z
          by_cases h : 0 < z
          · simp only [h, ↓reduceDIte]
            change (z.toNat : ℤ) = z
            omega
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            omega }
    rw [← e.tsum_eq]
    have hl : (fun k : ℕ+ ↦ ω ^ (e (.inl k)) * f (θ ^ ((e (.inl k) : ℤ) : ℝ))) =
        fun k : ℕ+ ↦ ω ^ (k : ℕ) * f (θ ^ (k : ℕ)) := by
      ext k; simp [e, zpow_natCast, Real.rpow_natCast]
    have hr' : (fun k : ℕ ↦ ω ^ (e (.inr k)) * f (θ ^ ((e (.inr k) : ℤ) : ℝ))) =
        fun k : ℕ ↦ ω⁻¹ ^ k * f ((θ : ℝ) ^ (-(k : ℤ))) := by
      ext k; simp [e, zpow_neg, zpow_natCast, inv_pow]
    have hsum_l : Summable ((fun x : ℕ+ ⊕ ℕ ↦ ω ^ (e x) * f (θ ^ ((e x : ℤ) : ℝ))) ∘ Sum.inl) := by
      simpa only [Function.comp_def, hl] using hsum_pos
    have hsum_r : Summable ((fun x : ℕ+ ⊕ ℕ ↦ ω ^ (e x) * f (θ ^ ((e x : ℤ) : ℝ))) ∘ Sum.inr) := by
      simpa only [Function.comp_def, hr'] using hsum_neg
    rw [Summable.tsum_sum hsum_l hsum_r]
    simp only [hl, hr']
  rw [hsplit]
  ring

end TauCeti.LFunctions
