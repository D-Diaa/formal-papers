module

public import PaperLib.Analysis.Convolution.BoundaryHolder
public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Subharmonic Radial Mollification, Smooth-Difference Poisson–Jensen, and Sharpness

Second-moment mollifier constants, singularity-free smooth-difference radial Poisson–Jensen
identities, sharp $L^1$ radial-mollification error bounds for $C^2$ subharmonic functions,
boundary-collar $O(\delta^{1 + \alpha})$ Hölder estimates, and an explicit $C^2$ annular
subharmonic (and plurisubharmonic) sharpness witness on finite-dimensional real inner product
spaces (`MeasureTheory`).

## Main declarations

* `MeasureTheory.mollifierSecondMomentConst`, `MeasureTheory.mollifierSecondMomentConst_nonneg`,
  `MeasureTheory.mollifierSecondMomentConst_pos`,
  `MeasureTheory.mollifierSecondMomentConst_normalizedRadialBump_pos`,
  `MeasureTheory.integral_norm_sq_mul_rescaledMollifier`: normalized second-moment constant
  $c_2(\varphi) = \frac{1}{2 \dim E} \int_E \|y\|^2 \varphi(y)\,\mathrm{d}y$ and strict positivity.
* `MeasureTheory.radialMollifierPotential`, `MeasureTheory.radialMollifierPotential_nonneg`,
  `MeasureTheory.radialMollifierPotential_eq_zero_of_le_norm`,
  `MeasureTheory.contDiff_radialMollifierPotential`,
  `MeasureTheory.laplacian_radialMollifierPotential`,
  `MeasureTheory.integral_radialMollifierPotential`,
  `MeasureTheory.radialMollification_sub_radialMollification_eq_integral_laplacian`:
  singularity-free smooth-difference radial potential solving
  $\Delta w_{\varepsilon, \delta} = \varphi_\delta - \varphi_{\varepsilon\delta}$ in every
  dimension $\dim E \ge 1$ and the exact Poisson–Jensen identity
  $u^\delta(x) - u^{\varepsilon\delta}(x) = \int_E w_{\varepsilon, \delta}(y)\,\Delta u(x - y)$.
* `MeasureTheory.le_radialMollification_of_laplacian_nonneg`,
  `MeasureTheory.integrableOn_radialMollification_sub_and_setIntegral_le`,
  `MeasureTheory.setIntegral_radialMollification_sub_le_of_laplacian_nonneg`,
  `MeasureTheory.setIntegral_shrunkDomain_two_mul_radialMollification_sub_le`,
  `MeasureTheory.setIntegral_radialMollification_normalizedRadialBump_sub_le`,
  `MeasureTheory.setIntegral_shrunkDomain_two_mul_radialMollification_normalizedRadialBump_sub_le`:
  sub-mean-value inequality and sharp repaired $L^1$ mollification error bounds on $\Omega_\delta$
  and $\Omega_{2\delta}$.
* `MeasureTheory.abs_radialMollification_sub_le_of_hasBoundaryHolderOnWith`,
  `MeasureTheory.setIntegral_collar_radialMollification_sub_le`,
  `MeasureTheory.setIntegral_shrunkDomain_radialMollification_sub_le_rpow_one_add`:
  boundary-collar $O(\delta^{1 + \alpha})$ estimate and combined interior-plus-collar
  $O(\delta^{1 + \alpha})$ total $L^1$ mollification bound.
* `MeasureTheory.radialAnnularSubharmonic`, `MeasureTheory.contDiff_radialAnnularSubharmonic`,
  `MeasureTheory.laplacian_radialAnnularSubharmonic_nonneg`,
  `MeasureTheory.isPlurisubharmonicOn_radialAnnularSubharmonic`,
  `MeasureTheory.shrunkDomain_ball_eq_ball`,
  `MeasureTheory.setIntegral_radialMollification_radialAnnularSubharmonic_pos`,
  `MeasureTheory.exists_contDiff_laplacian_nonneg_setIntegral_mollification_pos_laplacian_zero`,
  `MeasureTheory.exists_plurisubharmonic_setIntegral_mollification_pos_laplacian_zero`:
  explicit $C^2$ annular subharmonic / plurisubharmonic counterexample refuting the shrunk-domain
  Laplacian RHS for every constant.
-/

public section
noncomputable section

namespace MeasureTheory

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Interval Laplacian NNReal

/-! ### Section 1: Second-moment constant of a mollifier -/

section SecondMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {δ : ℝ}

/-- Normalized second-moment constant
$c_2(\varphi) = \frac{1}{2 \dim E} \int_E \|y\|^2 \varphi(y)\,\mathrm{d}y$ of a mollifier kernel
$\varphi : E \to \mathbb{R}$. -/
def mollifierSecondMomentConst (φ : E → ℝ) : ℝ :=
  (1 / (2 * (Module.finrank ℝ E : ℝ))) * ∫ y : E, ‖y‖ ^ 2 * φ y

/-- Definitional formula for `MeasureTheory.mollifierSecondMomentConst`. -/
theorem mollifierSecondMomentConst_def (φ : E → ℝ) :
    mollifierSecondMomentConst φ =
      (1 / (2 * (Module.finrank ℝ E : ℝ))) * ∫ y : E, ‖y‖ ^ 2 * φ y := by rfl

/-- Nonnegativity $c_2(\varphi) \ge 0$ whenever $\varphi \ge 0$. -/
theorem mollifierSecondMomentConst_nonneg (hφ : ∀ y, 0 ≤ φ y) :
    0 ≤ mollifierSecondMomentConst φ :=
  mul_nonneg (by positivity) (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hφ y))

/-- Strict positivity $c_2(\varphi) > 0$ on a nontrivial space for a continuous nonnegative kernel
supported in $B_1(0)$ with $\varphi(0) > 0$. -/
theorem mollifierSecondMomentConst_pos [Nontrivial E] (hφ_cont : Continuous φ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ0 : 0 < φ 0) :
    0 < mollifierSecondMomentConst φ := by
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [mollifierSecondMomentConst_def]; refine mul_pos (by positivity) ?_
  obtain ⟨r, hr, hr_pos⟩ := Metric.mem_nhds_iff.mp
    (hφ_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hφ0))
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) zero_le_one
  let y₀ : E := (r / 2) • e
  have hy₀_norm : ‖y₀‖ = r / 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have hy₀_pos : 0 < ‖y₀‖ ^ 2 * φ y₀ := mul_pos (by rw [hy₀_norm]; positivity)
    (hr_pos (by rw [mem_ball_zero_iff, hy₀_norm]; linarith))
  exact ((continuous_norm.pow 2).mul hφ_cont).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((rescaledMollifier_one φ ▸ hasCompactSupport_rescaledMollifier zero_lt_one hφ_supp).mul_left)
    (fun y ↦ mul_nonneg (sq_nonneg _) (hφ_nn y)) hy₀_pos.ne'

/-- Strict positivity $c_2(\widetilde{\Phi}_E) > 0$ for `MeasureTheory.normalizedRadialBump`. -/
theorem mollifierSecondMomentConst_normalizedRadialBump_pos [Nontrivial E] :
    0 < mollifierSecondMomentConst (normalizedRadialBump : E → ℝ) :=
  mollifierSecondMomentConst_pos (contDiff_normalizedRadialBump (n := 0)).continuous
    normalizedRadialBump_nonneg (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
    normalizedRadialBump_pos_at_zero

/-- Quadratic Haar dilation scaling
$\int_E \|y\|^2 \varphi_\delta(y)\,\mathrm{d}y = \delta^2 \int_E \|y\|^2 \varphi(y)\,\mathrm{d}y$
for $\delta > 0$. -/
theorem integral_norm_sq_mul_rescaledMollifier (hδ : 0 < δ) :
    ∫ y : E, ‖y‖ ^ 2 * rescaledMollifier φ δ y = δ ^ 2 * ∫ y : E, ‖y‖ ^ 2 * φ y := by
  have hpt : ∀ y : E, ‖y‖ ^ 2 * rescaledMollifier φ δ y =
      (δ ^ 2 * δ ^ (-(Module.finrank ℝ E : ℝ))) * (‖δ⁻¹ • y‖ ^ 2 * φ (δ⁻¹ • y)) := fun y ↦ by
    rw [rescaledMollifier_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_pow,
      inv_pow]
    have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'; field_simp
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y : E ↦ ‖y‖ ^ 2 * φ y) δ⁻¹
      (hR := inv_nonneg.mpr hδ.le),
    smul_eq_mul, inv_pow, inv_inv, Real.rpow_neg hδ.le, Real.rpow_natCast]
  have hd_ne : δ ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero (Module.finrank ℝ E) hδ.ne'; field_simp
end SecondMoment

/-! ### Section 2: Smooth-difference radial potential and Poisson–Jensen identity -/

section RadialPotential1D
private def radialDiffProfile (d : ℕ) (η : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  η t - ε ^ (-(d : ℝ)) * η (t / ε ^ 2)

private def radialPotentialDeriv (d : ℕ) (η : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * radialDiffProfile d η ε (s ^ 2 * u)

private def radialPotential (d : ℕ) (η : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  ∫ v in u..1, (-radialPotentialDeriv d η ε v)

private lemma contDiff_radialDiffProfile {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hη : ContDiff ℝ 1 η) :
    ContDiff ℝ 1 (radialDiffProfile d η ε) :=
  hη.sub (contDiff_const.mul (hη.comp (contDiff_id.div_const (ε ^ 2))))

private lemma hasDerivAt_radialPotentialDeriv {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hη : ContDiff ℝ 1 η) (u : ℝ) :
    HasDerivAt (radialPotentialDeriv d η ε)
      ((1 / 2 : ℝ) *
        ∫ s in (0 : ℝ)..1, s ^ (d + 1) * deriv (radialDiffProfile d η ε) (s ^ 2 * u)) u := by
  let h := radialDiffProfile d η ε; have hh : ContDiff ℝ 1 h := contDiff_radialDiffProfile hη
  let K : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ (d - 1) * h (p.2 ^ 2 * p.1)
  have hK : ContDiff ℝ 1 K :=
    (contDiff_snd.pow (d - 1)).mul (hh.comp ((contDiff_snd.pow 2).mul contDiff_fst))
  have hdiff := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := K) isOpen_univ
    hK.contDiffOn (x₀ := u) (a := (0 : ℝ)) (b := 1) (subset_univ _)).2
  have hpart : ∀ s : ℝ, fderiv ℝ K (u, s) (1, 0) = s ^ (d + 1) * deriv h (s ^ 2 * u) := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ K (x, s)) (fderiv ℝ K (u, s) (1, 0)) u := by
      simpa only [Function.comp_def, id_eq] using
        (hK.differentiable one_ne_zero (u, s)).hasFDerivAt.comp_hasDerivAt u
          (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u s))
    have hlin : HasDerivAt (fun x : ℝ ↦ s ^ 2 * x) (s ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (s ^ 2)
    have h2 : HasDerivAt (fun x ↦ K (x, s)) (s ^ (d - 1) * (deriv h (s ^ 2 * u) * s ^ 2)) u := by
      simpa only [Function.comp_def] using
        (((hh.differentiable one_ne_zero (s ^ 2 * u)).hasDerivAt).comp u hlin).const_mul
          (s ^ (d - 1))
    have hpow : s ^ (d - 1) * s ^ 2 = s ^ (d + 1) := by
      rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
    rw [h1.unique h2, ← hpow]; ring
  have hmul := hdiff.const_mul (1 / 2 : ℝ); simp_rw [hpart] at hmul; exact hmul

private lemma contDiff_radialPotentialDeriv {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hη : ContDiff ℝ 1 η) : ContDiff ℝ 1 (radialPotentialDeriv d η ε) := by
  have hh : ContDiff ℝ 1 (radialDiffProfile d η ε) := contDiff_radialDiffProfile hη
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_radialPotentialDeriv hd hη u).differentiableAt,
    by simp, contDiff_zero.mpr ?_⟩
  rw [show deriv (radialPotentialDeriv d η ε) = fun u ↦ (1 / 2 : ℝ) *
      ∫ s in (0 : ℝ)..1, s ^ (d + 1) * deriv (radialDiffProfile d η ε) (s ^ 2 * u) from
    funext fun u ↦ (hasDerivAt_radialPotentialDeriv hd hη u).deriv]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_snd.pow (d + 1)).mul
      ((hh.continuous_deriv le_rfl).comp ((continuous_snd.pow 2).mul continuous_fst))) 0 1)

private lemma hasDerivAt_radialPotential {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hη : ContDiff ℝ 1 η) (u : ℝ) :
    HasDerivAt (radialPotential d η ε) (radialPotentialDeriv d η ε u) u := by
  have hcont : Continuous (fun v ↦ -radialPotentialDeriv d η ε v) :=
    (contDiff_radialPotentialDeriv hd hη).continuous.neg
  have h1 := intervalIntegral.integral_hasDerivAt_left (f := fun v ↦ -radialPotentialDeriv d η ε v)
    (hcont.intervalIntegrable u 1)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt
  rw [neg_neg] at h1; exact h1

private lemma contDiff_radialPotential {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hη : ContDiff ℝ 1 η) : ContDiff ℝ 2 (radialPotential d η ε) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_radialPotential hd hη u).differentiableAt, by simp, ?_⟩
  rw [show deriv (radialPotential d η ε) = radialPotentialDeriv d η ε from
    funext fun u ↦ (hasDerivAt_radialPotential hd hη u).deriv]
  exact contDiff_radialPotentialDeriv hd hη

private lemma radialPotential_ode {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hη : ContDiff ℝ 1 η) (u : ℝ) :
    4 * u * deriv (deriv (radialPotential d η ε)) u +
      2 * (d : ℝ) * deriv (radialPotential d η ε) u = radialDiffProfile d η ε u := by
  let h := radialDiffProfile d η ε; have hh : ContDiff ℝ 1 h := contDiff_radialDiffProfile hη
  have hF_eq : deriv (radialPotential d η ε) = radialPotentialDeriv d η ε :=
    funext fun v ↦ (hasDerivAt_radialPotential hd hη v).deriv
  have hF'_eq : deriv (deriv (radialPotential d η ε)) u =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (d + 1) * deriv h (s ^ 2 * u) := by
    rw [hF_eq]; exact (hasDerivAt_radialPotentialDeriv hd hη u).deriv
  have hp : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ d) ((d : ℝ) * s ^ (d - 1)) s := fun s _ ↦ hasDerivAt_pow d s
  have hq : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ h (t ^ 2 * u)) (deriv h (s ^ 2 * u) * (2 * s * u)) s := fun s _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * u) (2 * s * u) s := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 s).mul_const u
    simpa only [Function.comp_def] using
      ((hh.differentiable one_ne_zero (s ^ 2 * u)).hasDerivAt).comp s hsq
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp hq
    ((continuous_const.mul (continuous_id.pow (d - 1))).intervalIntegrable 0 1)
    ((((hh.continuous_deriv le_rfl).comp ((continuous_id.pow 2).mul continuous_const)).mul
      ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable 0 1)
  have hlhs : ∫ s in (0 : ℝ)..1, s ^ d * (deriv h (s ^ 2 * u) * (2 * s * u)) =
      4 * u * deriv (deriv (radialPotential d η ε)) u := by
    rw [hF'_eq, show 4 * u * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (d + 1) * deriv h (s ^ 2 * u)) =
      (2 * u) * ∫ s in (0 : ℝ)..1, s ^ (d + 1) * deriv h (s ^ 2 * u) by ring,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [pow_succ]; ring
  have hrhs : ∫ s in (0 : ℝ)..1, (d : ℝ) * s ^ (d - 1) * h (s ^ 2 * u) =
      2 * (d : ℝ) * deriv (radialPotential d η ε) u := by
    rw [hF_eq, radialPotentialDeriv,
      show 2 * (d : ℝ) * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * h (s ^ 2 * u)) =
        (d : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * h (s ^ 2 * u) by ring,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hlhs, hrhs, one_pow, one_mul, one_pow, one_mul, zero_pow (by omega), zero_mul, sub_zero]
    at hibp; linarith

private lemma integral_pow_mul_radial_change {d : ℕ} {η : ℝ → ℝ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..1, s ^ (d - 1) * η ((a * s) ^ 2) =
      (a ^ d)⁻¹ * ∫ t in (0 : ℝ)..a, t ^ (d - 1) * η (t ^ 2) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ t ^ (d - 1) * η (t ^ 2)) (a := (0 : ℝ)) (b := 1) ha.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hfac : ∀ s : ℝ, (a * s) ^ (d - 1) * η ((a * s) ^ 2) =
      a ^ (d - 1) * (s ^ (d - 1) * η ((a * s) ^ 2)) := fun s ↦ by rw [mul_pow]; ring
  simp_rw [hfac] at hcomp; rw [intervalIntegral.integral_const_mul] at hcomp
  have had : a * a ^ (d - 1) = a ^ d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
  have hmul : a ^ d * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * η ((a * s) ^ 2) =
      ∫ t in (0 : ℝ)..a, t ^ (d - 1) * η (t ^ 2) := calc
    a ^ d * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * η ((a * s) ^ 2)
        = a * (a ^ (d - 1) * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * η ((a * s) ^ 2)) := by
          rw [← mul_assoc, had]
    _ = a * (a⁻¹ * ∫ t in (0 : ℝ)..a, t ^ (d - 1) * η (t ^ 2)) := by rw [hcomp]
    _ = ∫ t in (0 : ℝ)..a, t ^ (d - 1) * η (t ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [← hmul, inv_mul_cancel_left₀ (pow_ne_zero d ha.ne')]

private lemma radialPotentialDeriv_eq_neg_integral_of_pos {d : ℕ} {η : ℝ → ℝ} {ε : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hη_cont : Continuous η) {u : ℝ} (hu : 0 < u) :
    radialPotentialDeriv d η ε u =
      -(1 / (2 * Real.sqrt u ^ d)) *
        ∫ t in Real.sqrt u..(Real.sqrt u / ε), t ^ (d - 1) * η (t ^ 2) := by
  let r := Real.sqrt u; have hr : 0 < r := Real.sqrt_pos.mpr hu
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu.le
  have h1 : ∀ s : ℝ, s ^ (d - 1) * radialDiffProfile d η ε (s ^ 2 * u) =
      s ^ (d - 1) * η ((r * s) ^ 2) -
        ε ^ (-(d : ℝ)) * (s ^ (d - 1) * η (((r / ε) * s) ^ 2)) := fun s ↦ by
    simp only [radialDiffProfile]
    rw [show s ^ 2 * u / ε ^ 2 = (r / ε * s) ^ 2 by rw [mul_pow, div_pow, hr2]; ring,
      show s ^ 2 * u = (r * s) ^ 2 by rw [mul_pow, hr2]; ring]; ring
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (d - 1) * η ((r * s) ^ 2)) volume 0 1 :=
    ((continuous_id.pow (d - 1)).mul
      (hη_cont.comp ((continuous_const.mul continuous_id).pow 2))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ ε ^ (-(d : ℝ)) * (s ^ (d - 1) * η (((r / ε) * s) ^ 2))) volume 0 1 :=
    (continuous_const.mul ((continuous_id.pow (d - 1)).mul
      (hη_cont.comp ((continuous_const.mul continuous_id).pow 2)))).intervalIntegrable 0 1
  rw [radialPotentialDeriv, intervalIntegral.integral_congr (fun s _ ↦ h1 s),
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_pow_mul_radial_change hd hr, integral_pow_mul_radial_change hd (div_pos hr hε)]
  have hcoeff : ε ^ (-(d : ℝ)) * ((r / ε) ^ d)⁻¹ = (r ^ d)⁻¹ := by
    rw [Real.rpow_neg hε.le, Real.rpow_natCast, div_pow, inv_div]
    have hεd : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'
    have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'; field_simp
  rw [← mul_assoc, hcoeff, ← mul_sub]
  have hf_cont : Continuous (fun t : ℝ ↦ t ^ (d - 1) * η (t ^ 2)) :=
    (continuous_id.pow (d - 1)).mul (hη_cont.comp (continuous_id.pow 2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable 0 r) (hf_cont.intervalIntegrable r (r / ε))
  have hsub : (∫ t in (0 : ℝ)..r, t ^ (d - 1) * η (t ^ 2)) -
      ∫ t in (0 : ℝ)..(r / ε), t ^ (d - 1) * η (t ^ 2) =
      -∫ t in r..(r / ε), t ^ (d - 1) * η (t ^ 2) := by linarith
  rw [hsub]; dsimp only [r]; ring

private lemma radialPotentialDeriv_nonpos {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη_cont : Continuous η) (hη_nn : ∀ t, 0 ≤ η t)
    {u : ℝ} (hu : 0 ≤ u) : radialPotentialDeriv d η ε u ≤ 0 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [radialPotentialDeriv]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonneg.mp ?_)
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    rw [mul_zero, radialDiffProfile, zero_div, neg_nonneg]
    have hεd : (1 : ℝ) ≤ ε ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hε0.le, Real.rpow_natCast, one_le_inv₀ (pow_pos hε0 d)]
      exact pow_le_one₀ hε0.le hε1.le
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.1 _) (by nlinarith [hη_nn 0])
  · rw [radialPotentialDeriv_eq_neg_integral_of_pos hd hε0 hη_cont hu_pos]
    have hr : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hle : Real.sqrt u ≤ Real.sqrt u / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (intervalIntegral.integral_nonneg hle fun t ht ↦
        mul_nonneg (pow_nonneg (hr.le.trans ht.1) _) (hη_nn _))

private lemma radialPotentialDeriv_eq_zero_of_one_le {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη_cont : Continuous η) (hη_supp : ∀ t, 1 ≤ t → η t = 0)
    {u : ℝ} (hu : 1 ≤ u) : radialPotentialDeriv d η ε u = 0 := by
  rw [radialPotentialDeriv_eq_neg_integral_of_pos hd hε0 hη_cont (zero_lt_one.trans_le hu)]
  have hr1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu
  have hle : Real.sqrt u ≤ Real.sqrt u / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  rw [(intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le hle] at ht; have ht1 : 1 ≤ t := hr1.trans ht.1
    rw [hη_supp (t ^ 2) (by nlinarith), mul_zero]).trans intervalIntegral.integral_zero, mul_zero]

private lemma radialPotential_nonneg {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη_cont : Continuous η) (hη_nn : ∀ t, 0 ≤ η t)
    (hη_supp : ∀ t, 1 ≤ t → η t = 0) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ radialPotential d η ε u := by
  rw [radialPotential]
  rcases le_total u 1 with hu1 | h1u
  · exact intervalIntegral.integral_nonneg hu1 fun v hv ↦
      neg_nonneg.mpr (radialPotentialDeriv_nonpos hd hε0 hε1 hη_cont hη_nn (hu.trans hv.1))
  · exact ((intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_ge h1u] at hv
      rw [radialPotentialDeriv_eq_zero_of_one_le hd hε0 hε1 hη_cont hη_supp hv.1, neg_zero]).trans
      intervalIntegral.integral_zero).ge

private lemma radialPotential_eq_zero_of_one_le {d : ℕ} {η : ℝ → ℝ} {ε : ℝ} (hd : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη_cont : Continuous η) (hη_supp : ∀ t, 1 ≤ t → η t = 0)
    {u : ℝ} (hu : 1 ≤ u) : radialPotential d η ε u = 0 :=
  (intervalIntegral.integral_congr fun v hv ↦ by
    rw [Set.uIcc_of_ge hu] at hv
    rw [radialPotentialDeriv_eq_zero_of_one_le hd hε0 hε1 hη_cont hη_supp hv.1, neg_zero]).trans
    intervalIntegral.integral_zero
end RadialPotential1D

section RadialPotentialDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Singularity-free smooth-difference radial potential
$w_{\varepsilon, \delta}(y) = \delta^{2 - \dim E} G_{\varepsilon}(\|\delta^{-1} y\|^2)$ solving
$\Delta w_{\varepsilon, \delta} = \varphi_\delta - \varphi_{\varepsilon\delta}$ for
$\varphi(y) = \eta(\|y\|^2)$. -/
def radialMollifierPotential (η : ℝ → ℝ) (ε δ : ℝ) (y : E) : ℝ :=
  δ ^ (2 - (Module.finrank ℝ E : ℝ)) *
    ∫ v in (‖δ⁻¹ • y‖ ^ 2)..1,
      -((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (Module.finrank ℝ E - 1) *
        (η (s ^ 2 * v) - ε ^ (-(Module.finrank ℝ E : ℝ)) * η (s ^ 2 * v / ε ^ 2)))

/-- Definitional formula for `MeasureTheory.radialMollifierPotential`. -/
theorem radialMollifierPotential_def (η : ℝ → ℝ) (ε δ : ℝ) :
    (radialMollifierPotential η ε δ : E → ℝ) = fun y ↦
      δ ^ (2 - (Module.finrank ℝ E : ℝ)) *
        ∫ v in (‖δ⁻¹ • y‖ ^ 2)..1,
          -((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (Module.finrank ℝ E - 1) *
            (η (s ^ 2 * v) - ε ^ (-(Module.finrank ℝ E : ℝ)) * η (s ^ 2 * v / ε ^ 2))) := by rfl

/-- Pointwise evaluation of `MeasureTheory.radialMollifierPotential`. -/
@[simp, grind =] theorem radialMollifierPotential_apply (η : ℝ → ℝ) (ε δ : ℝ) (y : E) :
    radialMollifierPotential η ε δ y =
      δ ^ (2 - (Module.finrank ℝ E : ℝ)) *
        ∫ v in (‖δ⁻¹ • y‖ ^ 2)..1,
          -((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (Module.finrank ℝ E - 1) *
            (η (s ^ 2 * v) - ε ^ (-(Module.finrank ℝ E : ℝ)) * η (s ^ 2 * v / ε ^ 2))) := by rfl

private lemma radialMollifierPotential_eq_radialPotential (η : ℝ → ℝ) (ε δ : ℝ) (y : E) :
    radialMollifierPotential η ε δ y =
      δ ^ (2 - (Module.finrank ℝ E : ℝ)) *
        radialPotential (Module.finrank ℝ E) η ε (‖δ⁻¹ • y‖ ^ 2) := rfl
end RadialPotentialDef

section RadialPotentialND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} {η : ℝ → ℝ} {ε δ : ℝ}
/-- Nonnegativity $w_{\varepsilon, \delta}(y) \ge 0$ everywhere on a nontrivial space for
$0 < \varepsilon < 1$ and $\delta > 0$. -/
theorem radialMollifierPotential_nonneg [Nontrivial E] (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hη_cont : Continuous η) (hη_nn : ∀ t, 0 ≤ η t) (hη_supp : ∀ t, 1 ≤ t → η t = 0) (y : E) :
    0 ≤ radialMollifierPotential η ε δ y :=
  mul_nonneg (Real.rpow_nonneg hδ.le _)
    (radialPotential_nonneg Module.finrank_pos hε0 hε1 hη_cont hη_nn hη_supp (sq_nonneg _))

/-- Support vanishing $w_{\varepsilon, \delta}(y) = 0$ whenever $\|y\| \ge \delta$. -/
theorem radialMollifierPotential_eq_zero_of_le_norm [Nontrivial E] (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hη_cont : Continuous η) (hη_supp : ∀ t, 1 ≤ t → η t = 0)
    {y : E} (hy : δ ≤ ‖y‖) : radialMollifierPotential η ε δ y = 0 := by
  have h1 : 1 ≤ ‖δ⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]; exact (one_le_inv_mul₀ hδ).mpr hy
  rw [radialMollifierPotential_eq_radialPotential,
    radialPotential_eq_zero_of_one_le Module.finrank_pos hε0 hε1 hη_cont hη_supp (by nlinarith),
    mul_zero]

/-- $C^2$ regularity of `MeasureTheory.radialMollifierPotential` on $E$. -/
theorem contDiff_radialMollifierPotential [Nontrivial E] (hη : ContDiff ℝ 1 η) (ε δ : ℝ) :
    ContDiff ℝ 2 (radialMollifierPotential η ε δ : E → ℝ) :=
  contDiff_const.mul ((contDiff_radialPotential Module.finrank_pos hη).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.const_smul δ⁻¹)))

/-- Exact Laplacian identity
$\Delta w_{\varepsilon, \delta}(y) = \varphi_\delta(y) - \varphi_{\varepsilon\delta}(y)$
for $\varphi(y) = \eta(\|y\|^2)$ in every dimension $\dim E \ge 1$. -/
theorem laplacian_radialMollifierPotential [Nontrivial E] (hε0 : 0 < ε) (hδ : 0 < δ)
    (hη : ContDiff ℝ 1 η) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (y : E) :
    Δ (radialMollifierPotential η ε δ : E → ℝ) y =
      rescaledMollifier φ δ y - rescaledMollifier φ (ε * δ) y := by
  let G := radialPotential (Module.finrank ℝ E) η ε
  have hG : ContDiff ℝ 2 G := contDiff_radialPotential Module.finrank_pos hη
  let c : ℝ := δ ^ (2 - (Module.finrank ℝ E : ℝ))
  have hfun : (radialMollifierPotential η ε δ : E → ℝ) =
      c • fun z : E ↦ (fun w : E ↦ G (‖w‖ ^ 2)) (δ⁻¹ • z) :=
    funext fun z ↦ radialMollifierPotential_eq_radialPotential η ε δ z
  have hinner_diff : ContDiff ℝ 2 (fun z : E ↦ (fun w : E ↦ G (‖w‖ ^ 2)) (δ⁻¹ • z)) :=
    (hG.comp (contDiff_norm_sq ℝ)).comp (contDiff_id.const_smul δ⁻¹)
  rw [hfun, laplacian_smul c hinner_diff.contDiffAt,
    congr_fun (TauCeti.laplacian_comp_smul_right δ⁻¹ (fun w : E ↦ G (‖w‖ ^ 2))) y,
    hG.laplacian_comp_norm_sq (δ⁻¹ • y), radialPotential_ode Module.finrank_pos hη]
  simp only [c, smul_eq_mul, radialDiffProfile, rescaledMollifier_apply, hφ]
  have hsc : δ ^ (2 - (Module.finrank ℝ E : ℝ)) * (δ⁻¹) ^ 2 = δ ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [Real.rpow_sub hδ, Real.rpow_two, Real.rpow_neg hδ.le, Real.rpow_natCast, inv_pow]
    have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
    have hδd : δ ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero (Module.finrank ℝ E) hδ.ne'; field_simp
  have hprod : δ ^ (-(Module.finrank ℝ E : ℝ)) * ε ^ (-(Module.finrank ℝ E : ℝ)) =
      (ε * δ) ^ (-(Module.finrank ℝ E : ℝ)) := by rw [Real.mul_rpow hε0.le hδ.le, mul_comm]
  have hnorm : ‖δ⁻¹ • y‖ ^ 2 / ε ^ 2 = ‖(ε * δ)⁻¹ • y‖ ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hε0 hδ).le), mul_pow, mul_pow, mul_inv,
      mul_pow]; ring
  rw [← mul_assoc, hsc, mul_sub, ← mul_assoc, hprod, hnorm]
end RadialPotentialND

section ShrunkDomainHelper
private lemma exists_closedBall_subset_of_mem_shrunkDomain {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} {δ : ℝ} {x : X} (hx : x ∈ shrunkDomain Ω δ) :
    ∃ r : ℝ, δ < r ∧ closedBall x r ⊆ Ω := by
  rcases eq_or_ne Ω univ with rfl | hne
  · exact ⟨δ + 1, by linarith, subset_univ _⟩
  · have hlt : δ < infDist x Ωᶜ := (mem_shrunkDomain_iff.mp hx).2.resolve_left hne
    refine ⟨(δ + infDist x Ωᶜ) / 2, by linarith, fun y hy ↦ notMem_compl_iff.mp <|
      notMem_of_dist_lt_infDist <| ((dist_comm x y).trans_le (mem_closedBall.mp hy)).trans_lt
        (by linarith)⟩

private lemma continuous_of_radial_profile {E : Type*} [SeminormedAddCommGroup E] {φ : E → ℝ}
    {η : ℝ → ℝ} (hη : Continuous η) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) : Continuous φ :=
  (show φ = fun z ↦ η (‖z‖ ^ 2) from funext hφ) ▸ hη.comp (continuous_norm.pow 2)

private lemma nonneg_of_radial_profile {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {η : ℝ → ℝ}
    (hη_nn : ∀ t, 0 ≤ η t) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (z : E) : 0 ≤ φ z :=
  hφ z ▸ hη_nn _

private lemma eq_zero_of_one_le_norm_of_radial_profile {E : Type*} [NormedAddCommGroup E]
    {φ : E → ℝ} {η : ℝ → ℝ} (hη_supp : ∀ t, 1 ≤ t → η t = 0) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2))
    (z : E) (hz : 1 ≤ ‖z‖) : φ z = 0 := by
  rw [hφ z]; exact hη_supp _ (by nlinarith [norm_nonneg z])
end ShrunkDomainHelper

section SmoothDifferencePoissonJensen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {φ u : E → ℝ} {η : ℝ → ℝ} {ε δ : ℝ}

private lemma integrable_mul_rescaledMollifier_of_continuousOn {r : ℝ} {x : E} (hr : 0 < r)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hu : ContinuousOn u (closedBall x r)) :
    Integrable (fun y : E ↦ u (x - y) * rescaledMollifier φ r y) volume := by
  have hcont : ContinuousOn (fun y : E ↦ u (x - y) * rescaledMollifier φ r y) (closedBall 0 r) :=
    (hu.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
      change x - y ∈ closedBall x r
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_closedBall_zero_iff.mp hy).mul
      (contDiff_rescaledMollifier r (contDiff_zero.mpr hφ_cont)).continuous.continuousOn
  have h_ind : (fun y : E ↦ u (x - y) * rescaledMollifier φ r y) =
      (closedBall 0 r).indicator (fun y : E ↦ u (x - y) * rescaledMollifier φ r y) := by
    ext y; by_cases hy : y ∈ closedBall (0 : E) r
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; rw [mem_closedBall_zero_iff] at hy; push Not at hy
      rw [rescaledMollifier_eq_zero_of_le_norm hr hφ_supp hy.le, mul_zero]
  rw [h_ind, integrable_indicator_iff isClosed_closedBall.measurableSet]
  exact hcont.integrableOn_compact (isCompact_closedBall 0 r)

private lemma radialMollification_sub_eq_integral_of_continuousOn {r : ℝ} {x : E} (hr : 0 < r)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hu : ContinuousOn u (closedBall x r)) :
    radialMollification φ r u x - u x =
      ∫ y : E, (u (x - y) - u x) * rescaledMollifier φ r y := by
  have hu_int := integrable_mul_rescaledMollifier_of_continuousOn hr hφ_cont hφ_supp hu
  have hc_int : Integrable (fun y : E ↦ u x * rescaledMollifier φ r y) volume :=
    (integrable_rescaledMollifier hr (hφ_cont.integrable_of_hasCompactSupport
      (rescaledMollifier_one φ ▸
        hasCompactSupport_rescaledMollifier zero_lt_one hφ_supp))).const_mul (u x)
  have hc : ∫ y : E, u x * rescaledMollifier φ r y = u x := by
    rw [integral_const_mul, integral_rescaledMollifier hr, hφ_int, mul_one]
  calc radialMollification φ r u x - u x
      = (∫ y : E, u (x - y) * rescaledMollifier φ r y) -
          ∫ y : E, u x * rescaledMollifier φ r y := by rw [radialMollification_apply, hc]
    _ = ∫ y : E, (u (x - y) * rescaledMollifier φ r y - u x * rescaledMollifier φ r y) :=
          (integral_sub hu_int hc_int).symm
    _ = ∫ y : E, (u (x - y) - u x) * rescaledMollifier φ r y :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

private lemma integral_laplacian_mul_eq_integral_mul_laplacian_of_tsupport_subset_closedBall
    (hΩ : IsOpen Ω) (hδ : 0 < δ) {x : E} (hx : x ∈ shrunkDomain Ω δ)
    (hu : ContDiffOn ℝ 2 u Ω) {v : E → ℝ} (hv : ContDiff ℝ 2 v)
    (hv_supp : tsupport v ⊆ closedBall x δ) :
    ∫ z : E, Δ v z * u z = ∫ z : E, v z * Δ u z := by
  obtain ⟨r, hrδ, hrΩ⟩ := exists_closedBall_subset_of_mem_shrunkDomain hx
  let χ : ContDiffBump x := ⟨(δ + r) / 2, r, by linarith, by linarith⟩
  let u' : E → ℝ := fun z ↦ χ z * u z
  have hu'_diff : ContDiff ℝ 2 u' := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ Ω
    · exact (χ.contDiff (n := 2)).contDiffAt.mul (hu.contDiffAt (hΩ.mem_nhds hz))
    · have hχ0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun ht ↦
        hz (hrΩ (χ.tsupport_eq ▸ ht))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hχ0.mono fun w hw ↦ by simp only [u', hw, Pi.zero_apply, zero_mul])
  have hg1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hu'_diff (hv.of_le one_le_two) (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x δ) ((subset_tsupport v).trans hv_supp))
  have hg2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hv (hu'_diff.of_le one_le_two) χ.hasCompactSupport.mul_right
  have heq' : ∫ z : E, Δ v z * u' z = ∫ z : E, v z * Δ u' z := by
    have hcomm : ∫ z : E, ⟪∇ u' z, ∇ v z⟫_ℝ = ∫ z : E, ⟪∇ v z, ∇ u' z⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_comm _ _)
    have hmul := neg_inj.mp (show -∫ z : E, v z * Δ u' z = -∫ z : E, u' z * Δ v z by
      rw [← hg1, hcomm, hg2])
    simpa only [mul_comm] using hmul.symm
  have hu'_nhds : ∀ z ∈ closedBall x δ, u' =ᶠ[𝓝 z] u := fun z hz ↦
    (χ.eventuallyEq_one_of_mem_ball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt
      (by change δ < (δ + r) / 2; linarith)))).mono fun w hw ↦ by simp [u', hw]
  have hΔv_supp : tsupport (Δ v) ⊆ closedBall x δ :=
    (TauCeti.tsupport_laplacian_subset v).trans hv_supp
  have hlhs : ∫ z : E, Δ v z * u' z = ∫ z : E, Δ v z * u z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; by_cases hz : z ∈ closedBall x δ
      · rw [(hu'_nhds z hz).self_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hz (hΔv_supp ht)), zero_mul, zero_mul])
  have hrhs : ∫ z : E, v z * Δ u' z = ∫ z : E, v z * Δ u z :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; by_cases hz : z ∈ closedBall x δ
      · rw [(laplacian_congr_nhds (hu'_nhds z hz)).self_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hz (hv_supp ht)), zero_mul, zero_mul])
  rw [← hlhs, heq', hrhs]

/-- **Smooth-difference radial Poisson–Jensen identity**: for a radial $C^1$ profile
$\varphi(y) = \eta(\|y\|^2)$ vanishing outside $B_1(0)$, a $C^2$ function $u$ on an open set
$\Omega$, $x \in \Omega_\delta$, and $0 < \varepsilon < 1$,
$$u^\delta(x) - u^{\varepsilon\delta}(x)
  = \int_E w_{\varepsilon, \delta}(y)\,\Delta u(x - y)\,\mathrm{d}y.$$ -/
theorem radialMollification_sub_radialMollification_eq_integral_laplacian [Nontrivial E]
    (hΩ : IsOpen Ω) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hη : ContDiff ℝ 1 η) (hη_supp : ∀ t, 1 ≤ t → η t = 0)
    (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (hu : ContDiffOn ℝ 2 u Ω)
    {x : E} (hx : x ∈ shrunkDomain Ω δ) :
    radialMollification φ δ u x - radialMollification φ (ε * δ) u x =
      ∫ y : E, radialMollifierPotential η ε δ y * Δ u (x - y) := by
  let w : E → ℝ := radialMollifierPotential η ε δ
  have hw_even : ∀ y : E, w (-y) = w y := fun y ↦ by
    simp [w, radialMollifierPotential_apply, norm_neg]
  let v : E → ℝ := fun z ↦ w (x - z)
  have hv_eq : v = fun z ↦ w (z + (-x)) := funext fun z ↦ by
    dsimp only [v]; rw [show z + (-x) = -(x - z) by abel, hw_even]
  have hv_diff : ContDiff ℝ 2 v :=
    hv_eq ▸ (contDiff_radialMollifierPotential hη ε δ).comp (contDiff_id.add contDiff_const)
  have hv_supp : tsupport v ⊆ closedBall x δ := closure_minimal (fun z hz ↦ by
    rw [Function.mem_support] at hz; rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
    by_contra! hgt
    exact hz (radialMollifierPotential_eq_zero_of_le_norm hε0 hε1 hδ hη.continuous hη_supp hgt.le))
    isClosed_closedBall
  have hgreen := integral_laplacian_mul_eq_integral_mul_laplacian_of_tsupport_subset_closedBall
    hΩ hδ hx hu hv_diff hv_supp
  have hΔv : ∀ z : E, Δ v z = rescaledMollifier φ δ (x - z) - rescaledMollifier φ (ε * δ) (x - z) :=
    fun z ↦ by
      rw [hv_eq, congr_fun (TauCeti.laplacian_comp_add_right w (-x)) z,
        laplacian_radialMollifierPotential hε0 hδ hη hφ, show z + (-x) = -(x - z) by abel]
      simp only [rescaledMollifier_apply, hφ, smul_neg, norm_neg]
  have hφ_supp := eq_zero_of_one_le_norm_of_radial_profile hη_supp hφ
  have hφ_cont := continuous_of_radial_profile hη.continuous hφ
  have hcb := closedBall_subset_of_mem_shrunkDomain hx
  have hlhs : ∫ z : E, Δ v z * u z =
      radialMollification φ δ u x - radialMollification φ (ε * δ) u x := by
    have hrewrite : (fun z : E ↦ Δ v z * u z) =
        fun z : E ↦ (rescaledMollifier φ δ (x - z) - rescaledMollifier φ (ε * δ) (x - z)) *
          u (x - (x - z)) := funext fun z ↦ by rw [hΔv z, sub_sub_cancel]
    rw [hrewrite, MeasureTheory.integral_sub_left_eq_self
      (fun y : E ↦ (rescaledMollifier φ δ y - rescaledMollifier φ (ε * δ) y) * u (x - y)) volume x]
    simp_rw [sub_mul, mul_comm _ (u _)]
    rw [integral_sub
      (integrable_mul_rescaledMollifier_of_continuousOn hδ hφ_cont hφ_supp
        (hu.continuousOn.mono hcb))
      (integrable_mul_rescaledMollifier_of_continuousOn (mul_pos hε0 hδ) hφ_cont hφ_supp
        (hu.continuousOn.mono ((closedBall_subset_closedBall
          (mul_le_of_le_one_left hδ.le hε1.le)).trans hcb))),
      radialMollification_apply, radialMollification_apply]
  have hrhs : ∫ z : E, v z * Δ u z = ∫ y : E, w y * Δ u (x - y) := by
    have hrewrite : (fun z : E ↦ v z * Δ u z) = fun z : E ↦ w (x - z) * Δ u (x - (x - z)) :=
      funext fun z ↦ by simp only [v, sub_sub_cancel]
    rw [hrewrite, MeasureTheory.integral_sub_left_eq_self (fun y : E ↦ w y * Δ u (x - y)) volume x]
  rw [← hlhs, hgreen, hrhs]

/-- Total mass of the smooth-difference radial potential:
$\int_E w_{\varepsilon, \delta}(y)\,\mathrm{d}y = (1 - \varepsilon^2)\,\delta^2\,c_2(\varphi)$. -/
theorem integral_radialMollifierPotential [Nontrivial E] (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hη : ContDiff ℝ 1 η) (hη_supp : ∀ t, 1 ≤ t → η t = 0)
    (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) :
    ∫ y : E, radialMollifierPotential η ε δ y =
      (1 - ε ^ 2) * δ ^ 2 * mollifierSecondMomentConst φ := by
  have hpj := radialMollification_sub_radialMollification_eq_integral_laplacian (E := E)
    (Ω := univ) (u := fun z : E ↦ ‖z‖ ^ 2) isOpen_univ hε0 hε1 hδ hη hη_supp hφ
    (contDiff_norm_sq ℝ).contDiffOn (x := 0) (by simp)
  simp_rw [TauCeti.laplacian_norm_sq, integral_mul_const] at hpj
  have hlhs : radialMollification φ δ (fun z : E ↦ ‖z‖ ^ 2) 0 -
      radialMollification φ (ε * δ) (fun z : E ↦ ‖z‖ ^ 2) 0 =
      (1 - ε ^ 2) * δ ^ 2 * ∫ y : E, ‖y‖ ^ 2 * φ y := by
    simp only [radialMollification_apply, zero_sub, norm_neg]
    rw [integral_norm_sq_mul_rescaledMollifier hδ,
      integral_norm_sq_mul_rescaledMollifier (mul_pos hε0 hδ)]; ring
  rw [hlhs] at hpj
  have hd : (2 * (Module.finrank ℝ E : ℝ)) ≠ 0 := by
    have : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos; positivity
  rw [mollifierSecondMomentConst_def, eq_div_of_mul_eq hd hpj.symm]; ring

/-- Pointwise approximation $u^r(x) \to u(x)$ as $r \to 0^+$ at any point $x \in \Omega$ of an
open set where $u$ is continuous. -/
theorem tendsto_radialMollification_of_continuousOn (hΩ : IsOpen Ω)
    (hφ_cont : Continuous φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y : E, φ y = 1) (hu : ContinuousOn u Ω) {x : E} (hx : x ∈ Ω) :
    Tendsto (fun r : ℝ ↦ radialMollification φ r u x) (𝓝[>] 0) (𝓝 (u x)) := by
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀
  obtain ⟨r₁, hr₁, hr₁Ω⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨r₂, hr₂, hr₂_cont⟩ := Metric.mem_nhds_iff.mp
    ((hu.continuousAt (hΩ.mem_nhds hx)).preimage_mem_nhds
      (Metric.ball_mem_nhds (u x) (half_pos hε₀)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr₁) hr₂)] with r ⟨hr_pos, hr_lt⟩
  have hcb_Ω : closedBall x r ⊆ Ω := fun z hz ↦ hr₁Ω (by
    rw [mem_ball]; exact (mem_closedBall.mp hz).trans_lt
      (hr_lt.trans_le ((min_le_left _ _).trans_lt (half_lt_self hr₁)).le))
  have hcb_ball : closedBall x r ⊆ ball x r₂ := fun z hz ↦ by
    rw [mem_ball]; exact (mem_closedBall.mp hz).trans_lt (hr_lt.trans_le (min_le_right _ _))
  rw [Real.dist_eq, radialMollification_sub_eq_integral_of_continuousOn hr_pos hφ_cont hφ_supp
    hφ_int (hu.mono hcb_Ω)]
  have hφ_i := integrable_rescaledMollifier hr_pos (hφ_cont.integrable_of_hasCompactSupport
    (rescaledMollifier_one φ ▸ hasCompactSupport_rescaledMollifier zero_lt_one hφ_supp))
  have hbound : ‖∫ y : E, (u (x - y) - u x) * rescaledMollifier φ r y‖ ≤
      ∫ y : E, (ε₀ / 2) * rescaledMollifier φ r y := by
    refine norm_integral_le_of_norm_le (hφ_i.const_mul (ε₀ / 2)) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rescaledMollifier_nonneg hr_pos.le hφ_nn y)]
    by_cases hy : r ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le_norm hr_pos hφ_supp hy, mul_zero, mul_zero]
    · push Not at hy
      have hlt : |u (x - y) - u x| < ε₀ / 2 := by
        simpa [Real.dist_eq] using hr₂_cont (hcb_ball (by
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.le))
      exact mul_le_mul_of_nonneg_right hlt.le (rescaledMollifier_nonneg hr_pos.le hφ_nn y)
  rw [integral_const_mul, integral_rescaledMollifier hr_pos, hφ_int, mul_one, Real.norm_eq_abs]
    at hbound; linarith

/-- **Sub-mean-value inequality for $C^2$ subharmonic functions**: if $u \in C^2(\Omega)$ satisfies
$\Delta u \ge 0$ on open $\Omega$, then $u(x) \le u^\delta(x)$ for every $x \in \Omega_\delta$ and
every radial $C^1$ probability kernel $\varphi(y) = \eta(\|y\|^2)$ supported in $B_1(0)$. -/
theorem le_radialMollification_of_laplacian_nonneg [Nontrivial E] (hΩ : IsOpen Ω) (hδ : 0 < δ)
    (hη : ContDiff ℝ 1 η) (hη_nn : ∀ t, 0 ≤ η t) (hη_supp : ∀ t, 1 ≤ t → η t = 0)
    (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (hφ_int : ∫ z : E, φ z = 1)
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z)
    {x : E} (hx : x ∈ shrunkDomain Ω δ) : u x ≤ radialMollification φ δ u x := by
  have hφ_cont := continuous_of_radial_profile hη.continuous hφ
  have hφ_nn := nonneg_of_radial_profile hη_nn hφ
  have hφ_supp := eq_zero_of_one_le_norm_of_radial_profile hη_supp hφ
  have hmul : Tendsto (fun ε : ℝ ↦ ε * δ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_mul_const δ).tendsto 0).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun ε hε ↦ mul_pos hε hδ⟩
  refine le_of_tendsto ((tendsto_radialMollification_of_continuousOn hΩ hφ_cont hφ_nn hφ_supp
    hφ_int hu.continuousOn (shrunkDomain_subset Ω δ hx)).comp hmul) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hpj := radialMollification_sub_radialMollification_eq_integral_laplacian hΩ hε0 hε1 hδ hη
    hη_supp hφ hu hx
  have hnn : 0 ≤ ∫ y : E, radialMollifierPotential η ε δ y * Δ u (x - y) := by
    refine integral_nonneg fun y ↦ ?_
    change 0 ≤ radialMollifierPotential η ε δ y * Δ u (x - y)
    by_cases hy : δ ≤ ‖y‖
    · rw [radialMollifierPotential_eq_zero_of_le_norm hε0 hε1 hδ hη.continuous hη_supp hy, zero_mul]
    · push Not at hy
      exact mul_nonneg (radialMollifierPotential_nonneg hε0 hε1 hδ hη.continuous hη_nn hη_supp y)
        (hΔ (x - y) (closedBall_subset_of_mem_shrunkDomain hx (by
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.le)))
  change radialMollification φ (ε * δ) u x ≤ radialMollification φ δ u x
  linarith

private lemma continuousOn_radialMollification_shrunkDomain (hδ : 0 < δ)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0)
    (hu : ContinuousOn u Ω) : ContinuousOn (radialMollification φ δ u) (shrunkDomain Ω δ) := by
  intro x₀ hx₀
  obtain ⟨r, hrδ, hrΩ⟩ := exists_closedBall_subset_of_mem_shrunkDomain hx₀
  let g : E → ℝ := (closedBall x₀ r).indicator u
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((hu.mono hrΩ).integrableOn_compact (isCompact_closedBall x₀ r))
  have hg_cont : Continuous (radialMollification φ δ g) :=
    (contDiff_radialMollification (n := 0) hδ hφ_supp (contDiff_zero.mpr hφ_cont)
      hg_int.locallyIntegrable).continuous
  have hEq : radialMollification φ δ u =ᶠ[𝓝 x₀] radialMollification φ δ g := by
    filter_upwards [ball_mem_nhds x₀ (sub_pos.mpr hrδ)] with x hx
    simp only [radialMollification_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    by_cases hy : δ ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hy, mul_zero, mul_zero]
    · push Not at hy
      have hmem : x - y ∈ closedBall x₀ r := by
        rw [mem_closedBall, dist_eq_norm, show x - y - x₀ = (x - x₀) - y by abel]
        have hx' : ‖x - x₀‖ < r - δ := by rwa [mem_ball, dist_eq_norm] at hx
        linarith [norm_sub_le (x - x₀) y]
      dsimp only [g]; rw [indicator_of_mem hmem]
  exact (hg_cont.continuousAt.congr hEq.symm).continuousWithinAt

/-- **Master $L^1$ subharmonic mollification bound**: for a $C^2$ subharmonic function $u$ on an
open set $\Omega$, measurable $S \subseteq \Omega_\delta$ and $U \subseteq \Omega$ with
$S - \overline{B_\delta(0)} \subseteq U$, and $\Delta u \in L^1(U)$, the mollification deficit
$u^\delta - u$ is automatically integrable on $S$ and satisfies
$$\int_S (u^\delta(x) - u(x))\,\mathrm{d}x
  \le c_2(\varphi)\,\delta^2 \int_U \Delta u(z)\,\mathrm{d}z.$$ -/
theorem integrableOn_radialMollification_sub_and_setIntegral_le [Nontrivial E]
    (hΩ : IsOpen Ω) (hδ : 0 < δ) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ t, 0 ≤ η t)
    (hη_supp : ∀ t, 1 ≤ t → η t = 0) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (hφ_int : ∫ z : E, φ z = 1)
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z)
    {S U : Set E} (hS_meas : MeasurableSet S) (hU_meas : MeasurableSet U)
    (hS_sub : S ⊆ shrunkDomain Ω δ) (hU_sub : U ⊆ Ω)
    (hSU : ∀ x ∈ S, ∀ y ∈ closedBall (0 : E) δ, x - y ∈ U)
    (hΔ_int : IntegrableOn (Δ u) U volume) :
    IntegrableOn (fun x ↦ radialMollification φ δ u x - u x) S volume ∧
      ∫ x in S, (radialMollification φ δ u x - u x) ≤
        mollifierSecondMomentConst φ * δ ^ 2 * ∫ z in U, Δ u z := by
  have hφ_cont := continuous_of_radial_profile hη.continuous hφ
  have hφ_nn := nonneg_of_radial_profile hη_nn hφ
  have hφ_supp := eq_zero_of_one_le_norm_of_radial_profile hη_supp hφ
  let f : E → ℝ := fun x ↦ radialMollification φ δ u x - u x
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ sub_nonneg.mpr
    (le_radialMollification_of_laplacian_nonneg hΩ hδ hη hη_nn hη_supp hφ hφ_int hu hΔ (hS_sub hx))
  have hf_meas : AEStronglyMeasurable f (volume.restrict S) :=
    (((continuousOn_radialMollification_shrunkDomain hδ hφ_cont hφ_supp hu.continuousOn).sub
      (hu.continuousOn.mono (shrunkDomain_subset Ω δ))).mono hS_sub).aestronglyMeasurable hS_meas
  let B : ℝ := mollifierSecondMomentConst φ * δ ^ 2 * ∫ z in U, Δ u z
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mollifierSecondMomentConst_nonneg hφ_nn)
    (sq_nonneg δ)) (setIntegral_nonneg hU_meas fun z hz ↦ hΔ z (hU_sub hz))
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫⁻ x in S, ENNReal.ofReal (radialMollification φ δ u x -
        radialMollification φ (ε * δ) u x) ≤ ENNReal.ofReal B := fun ε hε0 hε1 ↦ by
    let w : E → ℝ := radialMollifierPotential η ε δ
    have hw_cont : Continuous w := (contDiff_radialMollifierPotential hη ε δ).continuous
    have hw_nn : ∀ y, 0 ≤ w y := radialMollifierPotential_nonneg hε0 hε1 hδ hη.continuous hη_nn
      hη_supp
    have hw_supp : ∀ y, δ ≤ ‖y‖ → w y = 0 := fun y hy ↦
      radialMollifierPotential_eq_zero_of_le_norm hε0 hε1 hδ hη.continuous hη_supp hy
    have hw_int : Integrable w volume := hw_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun y hy ↦ by
        rw [mem_closedBall_zero_iff]; by_contra! hgt
        exact Function.mem_support.mp hy (hw_supp y hgt.le))
    have hΔU_ae : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (w p.2 * U.indicator (Δ u) (p.1 - p.2)))
        ((volume.restrict S).prod volume) := by
      have hg1 : AEStronglyMeasurable (U.indicator (Δ u)) volume :=
        (aestronglyMeasurable_indicator_iff hU_meas).mpr
          (((hu.continuousOn_laplacian hΩ).mono hU_sub).aestronglyMeasurable hU_meas)
      have hg3 : AEStronglyMeasurable (fun p : E × E ↦ U.indicator (Δ u) (p.1 - p.2))
          ((volume.restrict S).prod volume) :=
        ((hg1.comp_fst).comp_measurePreserving
          (MeasureTheory.measurePreserving_sub_prod volume volume)).mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)
      exact ((hw_cont.comp continuous_snd).aestronglyMeasurable.mul hg3).aemeasurable.ennreal_ofReal
    have hpt_eq : ∀ x ∈ S,
        ENNReal.ofReal (radialMollification φ δ u x - radialMollification φ (ε * δ) u x) =
          ∫⁻ y : E, ENNReal.ofReal (w y * U.indicator (Δ u) (x - y)) := fun x hx ↦ by
      rw [radialMollification_sub_radialMollification_eq_integral_laplacian hΩ hε0 hε1 hδ hη
        hη_supp hφ hu (hS_sub hx)]
      have hcongr : (fun y : E ↦ radialMollifierPotential η ε δ y * Δ u (x - y)) =
          fun y : E ↦ w y * U.indicator (Δ u) (x - y) := funext fun y ↦ by
        change w y * Δ u (x - y) = w y * U.indicator (Δ u) (x - y)
        by_cases hy : y ∈ closedBall (0 : E) δ
        · rw [indicator_of_mem (hSU x hx y hy)]
        · rw [mem_closedBall_zero_iff] at hy; push Not at hy
          rw [hw_supp y hy.le, zero_mul, zero_mul]
      rw [hcongr]
      have hint_y : Integrable (fun y : E ↦ w y * U.indicator (Δ u) (x - y)) volume := by
        have hind_y : (fun y : E ↦ w y * U.indicator (Δ u) (x - y)) =
            (closedBall 0 δ).indicator (fun y : E ↦ w y * Δ u (x - y)) := by
          ext y; by_cases hy : y ∈ closedBall (0 : E) δ
          · rw [indicator_of_mem hy, indicator_of_mem (hSU x hx y hy)]
          · rw [indicator_of_notMem hy]; rw [mem_closedBall_zero_iff] at hy; push Not at hy
            rw [hw_supp y hy.le, zero_mul]
        rw [hind_y, integrable_indicator_iff isClosed_closedBall.measurableSet]
        exact (hw_cont.continuousOn.mul ((hu.continuousOn_laplacian hΩ).comp
          (continuous_const.sub continuous_id).continuousOn fun y hy ↦
            hU_sub (hSU x hx y hy))).integrableOn_compact (isCompact_closedBall 0 δ)
      rw [ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun y ↦ by
        change 0 ≤ w y * U.indicator (Δ u) (x - y)
        by_cases hy : x - y ∈ U
        · rw [indicator_of_mem hy]; exact mul_nonneg (hw_nn y) (hΔ _ (hU_sub hy))
        · rw [indicator_of_notMem hy, mul_zero])]
    have hΔ_lfin : ∫⁻ z in U, ENNReal.ofReal (Δ u z) = ENNReal.ofReal (∫ z in U, Δ u z) :=
      (ofReal_integral_eq_lintegral_ofReal hΔ_int
        (ae_restrict_of_forall_mem hU_meas fun z hz ↦ hΔ z (hU_sub hz))).symm
    calc ∫⁻ x in S, ENNReal.ofReal (radialMollification φ δ u x -
            radialMollification φ (ε * δ) u x)
        = ∫⁻ x in S, ∫⁻ y : E, ENNReal.ofReal (w y * U.indicator (Δ u) (x - y)) :=
          setLIntegral_congr_fun hS_meas hpt_eq
      _ = ∫⁻ y : E, ∫⁻ x in S, ENNReal.ofReal (w y * U.indicator (Δ u) (x - y)) :=
          lintegral_lintegral_swap hΔU_ae
      _ ≤ ∫⁻ y : E, ENNReal.ofReal (w y) * ∫⁻ z in U, ENNReal.ofReal (Δ u z) := by
          refine lintegral_mono fun y ↦ ?_
          simp_rw [ENNReal.ofReal_mul (hw_nn y), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul' le_rfl ?_
          calc ∫⁻ x in S, ENNReal.ofReal (U.indicator (Δ u) (x - y))
              ≤ ∫⁻ x : E, ENNReal.ofReal (U.indicator (Δ u) (x - y)) := by
                simpa only [Measure.restrict_univ] using lintegral_mono_set (subset_univ S)
            _ = ∫⁻ z : E, ENNReal.ofReal (U.indicator (Δ u) z) :=
                lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (U.indicator (Δ u) z)) y
            _ = ∫⁻ z in U, ENNReal.ofReal (Δ u z) := by
                rw [← lintegral_indicator hU_meas]
                exact lintegral_congr fun z ↦ by by_cases hz : z ∈ U <;> simp [hz]
      _ = (∫⁻ y : E, ENNReal.ofReal (w y)) * ∫⁻ z in U, ENNReal.ofReal (Δ u z) :=
          lintegral_mul_const' _ _ (hΔ_lfin ▸ ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal ((1 - ε ^ 2) * δ ^ 2 * mollifierSecondMomentConst φ) *
            ENNReal.ofReal (∫ z in U, Δ u z) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn),
            integral_radialMollifierPotential hε0 hε1 hδ hη hη_supp hφ, hΔ_lfin]
      _ ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg δ))
            (mollifierSecondMomentConst_nonneg hφ_nn))]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
            (setIntegral_nonneg hU_meas fun z hz ↦ hΔ z (hU_sub hz)))
          have h2 : 0 ≤ δ ^ 2 * mollifierSecondMomentConst φ :=
            mul_nonneg (sq_nonneg δ) (mollifierSecondMomentConst_nonneg hφ_nn)
          nlinarith [sq_nonneg ε]
  let seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hseq_pos : ∀ k, 0 < seq k := fun k ↦ by positivity
  have hseq_lt1 : ∀ k, seq k < 1 := fun k ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  let g : ℕ → E → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (radialMollification φ δ u x - radialMollification φ (seq k * δ) u x)
  have hg_meas : ∀ k, AEMeasurable (g k) (volume.restrict S) := fun k ↦ by
    have hsub : S ⊆ shrunkDomain Ω (seq k * δ) :=
      hS_sub.trans (shrunkDomain_anti_right (mul_le_of_le_one_left hδ.le (hseq_lt1 k).le))
    have hc : ContinuousOn (fun x ↦ radialMollification φ δ u x -
        radialMollification φ (seq k * δ) u x) S :=
      ((continuousOn_radialMollification_shrunkDomain hδ hφ_cont hφ_supp hu.continuousOn).mono
        hS_sub).sub ((continuousOn_radialMollification_shrunkDomain (mul_pos (hseq_pos k) hδ)
          hφ_cont hφ_supp hu.continuousOn).mono hsub)
    exact (hc.aestronglyMeasurable hS_meas).aemeasurable.ennreal_ofReal
  have hlim_pt : ∀ x ∈ S, ENNReal.ofReal (f x) = liminf (fun k ↦ g k x) atTop := fun x hx ↦ by
    have hmul : Tendsto (fun k ↦ seq k * δ) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [Function.comp_def, zero_mul] using
          ((continuous_mul_const δ).tendsto 0).comp hseq_tend,
         Eventually.of_forall fun k ↦ mul_pos (hseq_pos k) hδ⟩
    have ht := (tendsto_radialMollification_of_continuousOn hΩ hφ_cont hφ_nn hφ_supp hφ_int
      hu.continuousOn (shrunkDomain_subset Ω δ (hS_sub hx))).comp hmul
    exact ((ENNReal.continuous_ofReal.tendsto (f x)).comp
      (tendsto_const_nhds.sub ht)).liminf_eq.symm
  have hfatou : ∫⁻ x in S, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B := calc
    ∫⁻ x in S, ENNReal.ofReal (f x)
        = ∫⁻ x in S, liminf (fun k ↦ g k x) atTop := setLIntegral_congr_fun hS_meas hlim_pt
    _ ≤ liminf (fun k ↦ ∫⁻ x in S, g k x) atTop := lintegral_liminf_le' hg_meas
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦
        hstep (seq k) (hseq_pos k) (hseq_lt1 k)).frequently
  have hf_int : IntegrableOn f S volume := ⟨hf_meas,
    ((setLIntegral_congr_fun hS_meas fun x hx ↦ Real.eNorm_eq_ofReal (hf_nn x hx)).trans_le
      hfatou).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem hS_meas hf_nn)]
  exact hfatou

/-- **Repaired $L^1$ subharmonic mollification bound on $\Omega_\delta$**: for a $C^2$ subharmonic
function $u$ on an open set $\Omega$ with $\Delta u \in L^1(\Omega)$,
$$\int_{\Omega_\delta} (u^\delta(x) - u(x))\,\mathrm{d}x
  \le c_2(\varphi)\,\delta^2 \int_\Omega \Delta u(z)\,\mathrm{d}z.$$ -/
theorem setIntegral_radialMollification_sub_le_of_laplacian_nonneg [Nontrivial E]
    (hΩ : IsOpen Ω) (hδ : 0 < δ) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ t, 0 ≤ η t)
    (hη_supp : ∀ t, 1 ≤ t → η t = 0) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (hφ_int : ∫ z : E, φ z = 1)
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z)
    (hΔ_int : IntegrableOn (Δ u) Ω volume) :
    ∫ x in shrunkDomain Ω δ, (radialMollification φ δ u x - u x) ≤
      mollifierSecondMomentConst φ * δ ^ 2 * ∫ z in Ω, Δ u z :=
  (integrableOn_radialMollification_sub_and_setIntegral_le hΩ hδ hη hη_nn hη_supp hφ hφ_int hu hΔ
    (hΩ.shrunkDomain δ).measurableSet hΩ.measurableSet subset_rfl subset_rfl
    (fun _ hx _ hy ↦ closedBall_subset_of_mem_shrunkDomain hx (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_closedBall_zero_iff.mp hy)) hΔ_int).2

/-- **Nested $L^1$ subharmonic mollification bound on $(\Omega_{2\delta}, \Omega_\delta)$**: for a
$C^2$ subharmonic function $u$ on an open set $\Omega$ with $\Delta u \in L^1(\Omega_\delta)$,
$$\int_{\Omega_{2\delta}} (u^\delta(x) - u(x))\,\mathrm{d}x
  \le c_2(\varphi)\,\delta^2 \int_{\Omega_\delta} \Delta u(z)\,\mathrm{d}z.$$ -/
theorem setIntegral_shrunkDomain_two_mul_radialMollification_sub_le [Nontrivial E]
    (hΩ : IsOpen Ω) (hδ : 0 < δ) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ t, 0 ≤ η t)
    (hη_supp : ∀ t, 1 ≤ t → η t = 0) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (hφ_int : ∫ z : E, φ z = 1)
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z)
    (hΔ_int : IntegrableOn (Δ u) (shrunkDomain Ω δ) volume) :
    ∫ x in shrunkDomain Ω (2 * δ), (radialMollification φ δ u x - u x) ≤
      mollifierSecondMomentConst φ * δ ^ 2 * ∫ z in shrunkDomain Ω δ, Δ u z :=
  (integrableOn_radialMollification_sub_and_setIntegral_le hΩ hδ hη hη_nn hη_supp hφ hφ_int hu hΔ
    (hΩ.shrunkDomain (2 * δ)).measurableSet (hΩ.shrunkDomain δ).measurableSet
    (shrunkDomain_anti_right (by linarith)) (shrunkDomain_subset Ω δ)
    (fun x hx y hy ↦ mem_shrunkDomain_of_mem_closedBall hδ.le (by rwa [← two_mul]) (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_closedBall_zero_iff.mp hy)) hΔ_int).2

private def normalizedRadialBumpProfile (t : ℝ) : ℝ :=
  (∫ y : E, radialSmoothBump y)⁻¹ * expNegInvGlue (1 - t)

private lemma contDiff_normalizedRadialBumpProfile :
    ContDiff ℝ 1 (normalizedRadialBumpProfile (E := E)) :=
  contDiff_const.mul ((expNegInvGlue.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id))

private lemma normalizedRadialBumpProfile_nonneg (t : ℝ) :
    0 ≤ normalizedRadialBumpProfile (E := E) t :=
  mul_nonneg (inv_nonneg.mpr (integral_radialSmoothBump_pos (E := E)).le) (expNegInvGlue.nonneg _)

private lemma normalizedRadialBumpProfile_eq_zero {t : ℝ} (ht : 1 ≤ t) :
    normalizedRadialBumpProfile (E := E) t = 0 := by
  rw [normalizedRadialBumpProfile, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

private lemma normalizedRadialBump_eq_profile (z : E) :
    normalizedRadialBump z = normalizedRadialBumpProfile (E := E) (‖z‖ ^ 2) := by
  rw [normalizedRadialBump_apply, radialSmoothBump_apply, normalizedRadialBumpProfile]

/-- Repaired $L^1$ subharmonic mollification bound on $\Omega_\delta$ for
`MeasureTheory.normalizedRadialBump`. -/
theorem setIntegral_radialMollification_normalizedRadialBump_sub_le [Nontrivial E]
    (hΩ : IsOpen Ω) (hδ : 0 < δ) (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z)
    (hΔ_int : IntegrableOn (Δ u) Ω volume) :
    ∫ x in shrunkDomain Ω δ, (radialMollification normalizedRadialBump δ u x - u x) ≤
      mollifierSecondMomentConst (normalizedRadialBump : E → ℝ) * δ ^ 2 * ∫ z in Ω, Δ u z :=
  setIntegral_radialMollification_sub_le_of_laplacian_nonneg hΩ hδ
    (contDiff_normalizedRadialBumpProfile (E := E))
    (normalizedRadialBumpProfile_nonneg (E := E))
    (fun _ ↦ normalizedRadialBumpProfile_eq_zero (E := E)) normalizedRadialBump_eq_profile
    integral_normalizedRadialBump hu hΔ hΔ_int

/-- Nested $L^1$ subharmonic mollification bound on $(\Omega_{2\delta}, \Omega_\delta)$ for
`MeasureTheory.normalizedRadialBump`. -/
theorem setIntegral_shrunkDomain_two_mul_radialMollification_normalizedRadialBump_sub_le
    [Nontrivial E] (hΩ : IsOpen Ω) (hδ : 0 < δ) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z) (hΔ_int : IntegrableOn (Δ u) (shrunkDomain Ω δ) volume) :
    ∫ x in shrunkDomain Ω (2 * δ), (radialMollification normalizedRadialBump δ u x - u x) ≤
      mollifierSecondMomentConst (normalizedRadialBump : E → ℝ) * δ ^ 2 *
        ∫ z in shrunkDomain Ω δ, Δ u z :=
  setIntegral_shrunkDomain_two_mul_radialMollification_sub_le hΩ hδ
    (contDiff_normalizedRadialBumpProfile (E := E))
    (normalizedRadialBumpProfile_nonneg (E := E))
    (fun _ ↦ normalizedRadialBumpProfile_eq_zero (E := E)) normalizedRadialBump_eq_profile
    integral_normalizedRadialBump hu hΔ hΔ_int
end SmoothDifferencePoissonJensen

/-! ### Section 3: Boundary-collar $O(\delta^{1 + \alpha})$ Hölder estimate -/

section FrontierHelper
private lemma exists_mem_frontier_dist_eq_infDist_compl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {x : E} (hx : x ∈ Ω) (hΩ : Ω ≠ univ) :
    ∃ ζ ∈ frontier Ω, dist x ζ = infDist x Ωᶜ := by
  have hne : (frontier Ω).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hΩ ((isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hempty)).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩))
  obtain ⟨ζ, hζ, hdist⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
  exact ⟨ζ, hζ, hdist.symm.trans (infDist_compl_eq_infDist_frontier hΩ hx).symm⟩
end FrontierHelper

section BoundaryCollar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {φ u : E → ℝ} {η : ℝ → ℝ}
  {δ δ₁ C_vol C_lap : ℝ} {κ α : ℝ≥0}

/-- Pointwise $O(\delta^\alpha)$ mollification bound on the boundary collar
$\Omega_\delta \setminus \Omega_{2\delta}$ under `Metric.HasBoundaryHolderOnWith` at scale
$3\delta < \delta_1$. -/
theorem abs_radialMollification_sub_le_of_hasBoundaryHolderOnWith (hδ : 0 < δ)
    (hφ_cont : Continuous φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y : E, φ y = 1) (hu_cont : ContinuousOn u Ω)
    (hu_bdry : HasBoundaryHolderOnWith κ α δ₁ u Ω) (h3δ : 3 * δ < δ₁)
    {x : E} (hx : x ∈ shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ)) :
    |radialMollification φ δ u x - u x| ≤
      (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * δ ^ (α : ℝ) := by
  have hΩ_ne : Ω ≠ univ := fun h ↦ by simp [h] at hx
  have hxΩ : x ∈ Ω := shrunkDomain_subset Ω δ hx.1
  have hx_inf : infDist x Ωᶜ ≤ 2 * δ := by
    by_contra! hgt; exact hx.2 (mem_shrunkDomain_iff.mpr ⟨hxΩ, Or.inr hgt⟩)
  obtain ⟨ζ, hζ, hζ_dist⟩ := exists_mem_frontier_dist_eq_infDist_compl hxΩ hΩ_ne
  have hcb : closedBall x δ ⊆ Ω := closedBall_subset_of_mem_shrunkDomain hx.1
  have huxζ : |u x - u ζ| ≤ (κ : ℝ) * (2 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ) := by
    have hd : dist x ζ ≤ 2 * δ := hζ_dist.trans_le hx_inf
    refine (hu_bdry.abs_sub_le hζ hxΩ (hd.trans_lt (by linarith))).trans ?_
    rw [mul_assoc, ← Real.mul_rpow zero_le_two hδ.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.coe_nonneg) κ.coe_nonneg
  let B : ℝ := (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * δ ^ (α : ℝ)
  have huz_bound : ∀ z ∈ closedBall x δ, |u z - u x| ≤ B := fun z hz ↦ by
    have hdzζ : dist z ζ ≤ 3 * δ := by linarith [dist_triangle z x ζ, mem_closedBall.mp hz]
    have huzζ : |u z - u ζ| ≤ (κ : ℝ) * (3 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ) := by
      refine (hu_bdry.abs_sub_le hζ (hcb hz) (hdzζ.trans_lt h3δ)).trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) hδ.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdzζ α.coe_nonneg) κ.coe_nonneg
    have htri := abs_sub_le (u z) (u ζ) (u x); rw [abs_sub_comm (u ζ) (u x)] at htri
    dsimp only [B]; linarith
  rw [radialMollification_sub_eq_integral_of_continuousOn hδ hφ_cont hφ_supp hφ_int
    (hu_cont.mono hcb), ← Real.norm_eq_abs]
  have hφ_i := integrable_rescaledMollifier hδ (hφ_cont.integrable_of_hasCompactSupport
    (rescaledMollifier_one φ ▸ hasCompactSupport_rescaledMollifier zero_lt_one hφ_supp))
  refine (norm_integral_le_of_norm_le (hφ_i.const_mul B) (Eventually.of_forall fun y ↦ ?_)).trans_eq
    (by rw [integral_const_mul, integral_rescaledMollifier hδ, hφ_int, mul_one])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rescaledMollifier_nonneg hδ.le hφ_nn y)]
  by_cases hy : δ ≤ ‖y‖
  · rw [rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hy, mul_zero, mul_zero]
  · push Not at hy
    exact mul_le_mul_of_nonneg_right (huz_bound (x - y) (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.le))
      (rescaledMollifier_nonneg hδ.le hφ_nn y)

/-- **Boundary-collar $O(\delta^{1 + \alpha})$ $L^1$ mollification bound**: if $u$ is continuous on
open $\Omega$, satisfies `Metric.HasBoundaryHolderOnWith` at scale $3\delta < \delta_1$, and the
collar $\Omega_\delta \setminus \Omega_{2\delta}$ has finite volume at most
$C_{\mathrm{vol}}\,\delta$, then
$$\int_{\Omega_\delta \setminus \Omega_{2\delta}} (u^\delta(x) - u(x))\,\mathrm{d}x
  \le C_{\mathrm{vol}}\,\kappa\,(3^\alpha + 2^\alpha)\,\delta^{1 + \alpha}.$$ -/
theorem setIntegral_collar_radialMollification_sub_le (hΩ : IsOpen Ω) (hδ : 0 < δ)
    (hφ_cont : Continuous φ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y : E, φ y = 1) (hu_cont : ContinuousOn u Ω)
    (hu_bdry : HasBoundaryHolderOnWith κ α δ₁ u Ω) (h3δ : 3 * δ < δ₁)
    (hcollar_fin : volume (shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ)) ≠ ⊤)
    (hcollar_vol : volume.real (shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ)) ≤ C_vol * δ) :
    ∫ x in shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ), (radialMollification φ δ u x - u x) ≤
      C_vol * (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * δ ^ (1 + (α : ℝ)) := by
  let K := shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ)
  let B : ℝ := (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * δ ^ (α : ℝ)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg κ.coe_nonneg
    (add_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg zero_le_two _)))
    (Real.rpow_nonneg hδ.le _)
  have hK_meas : MeasurableSet K :=
    (hΩ.shrunkDomain δ).measurableSet.diff (hΩ.shrunkDomain (2 * δ)).measurableSet
  have hpt : ∀ x ∈ K, |radialMollification φ δ u x - u x| ≤ B := fun x hx ↦
    abs_radialMollification_sub_le_of_hasBoundaryHolderOnWith hδ hφ_cont hφ_nn hφ_supp hφ_int
      hu_cont hu_bdry h3δ hx
  have hf_int : IntegrableOn (fun x ↦ radialMollification φ δ u x - u x) K volume :=
    (integrableOn_const (C := B) (hs := hcollar_fin)).mono'
      ((((continuousOn_radialMollification_shrunkDomain hδ hφ_cont hφ_supp hu_cont).sub
        (hu_cont.mono (shrunkDomain_subset Ω δ))).mono sdiff_subset).aestronglyMeasurable hK_meas)
      (ae_restrict_of_forall_mem hK_meas fun x hx ↦ (Real.norm_eq_abs _).trans_le (hpt x hx))
  calc ∫ x in K, (radialMollification φ δ u x - u x)
      ≤ ∫ _x in K, B := setIntegral_mono_on hf_int (integrableOn_const (hs := hcollar_fin))
        hK_meas fun x hx ↦ (le_abs_self _).trans (hpt x hx)
    _ = volume.real K * B := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (C_vol * δ) * B := mul_le_mul_of_nonneg_right hcollar_vol hB_nn
    _ = C_vol * (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * δ ^ (1 + (α : ℝ)) := by
        rw [Real.rpow_add hδ, Real.rpow_one]; dsimp only [B]; ring

/-- **Combined interior-plus-collar $O(\delta^{1 + \alpha})$ $L^1$ mollification bound**: for a
$C^2$ subharmonic function $u$ on open $\Omega$ satisfying `Metric.HasBoundaryHolderOnWith`,
$\int_{\Omega_\delta} \Delta u \le C_{\mathrm{lap}}\,\delta^{\alpha - 1}$, and collar volume
$\le C_{\mathrm{vol}}\,\delta$ (with $3\delta < \delta_1$),
$$\int_{\Omega_\delta} (u^\delta(x) - u(x))\,\mathrm{d}x
  \le \bigl(c_2(\varphi)\,C_{\mathrm{lap}}
    + C_{\mathrm{vol}}\,\kappa\,(3^\alpha + 2^\alpha)\bigr)\,\delta^{1 + \alpha}.$$ -/
theorem setIntegral_shrunkDomain_radialMollification_sub_le_rpow_one_add [Nontrivial E]
    (hΩ : IsOpen Ω) (hδ : 0 < δ) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ t, 0 ≤ η t)
    (hη_supp : ∀ t, 1 ≤ t → η t = 0) (hφ : ∀ z : E, φ z = η (‖z‖ ^ 2)) (hφ_int : ∫ z : E, φ z = 1)
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ z ∈ Ω, 0 ≤ Δ u z)
    (hΔ_int : IntegrableOn (Δ u) (shrunkDomain Ω δ) volume)
    (hΔ_bound : ∫ z in shrunkDomain Ω δ, Δ u z ≤ C_lap * δ ^ ((α : ℝ) - 1))
    (hu_bdry : HasBoundaryHolderOnWith κ α δ₁ u Ω) (h3δ : 3 * δ < δ₁)
    (hcollar_fin : volume (shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ)) ≠ ⊤)
    (hcollar_vol : volume.real (shrunkDomain Ω δ \ shrunkDomain Ω (2 * δ)) ≤ C_vol * δ) :
    ∫ x in shrunkDomain Ω δ, (radialMollification φ δ u x - u x) ≤
      (mollifierSecondMomentConst φ * C_lap +
        C_vol * (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ))) * δ ^ (1 + (α : ℝ)) := by
  have hφ_cont := continuous_of_radial_profile hη.continuous hφ
  have hφ_nn := nonneg_of_radial_profile hη_nn hφ
  have hφ_supp := eq_zero_of_one_le_norm_of_radial_profile hη_supp hφ
  let S₂ := shrunkDomain Ω (2 * δ); let K := shrunkDomain Ω δ \ S₂
  have hS₂_sub : S₂ ⊆ shrunkDomain Ω δ := shrunkDomain_anti_right (by linarith)
  have hK_meas : MeasurableSet K :=
    (hΩ.shrunkDomain δ).measurableSet.diff (hΩ.shrunkDomain (2 * δ)).measurableSet
  have hint_pair := integrableOn_radialMollification_sub_and_setIntegral_le hΩ hδ hη hη_nn hη_supp
    hφ hφ_int hu hΔ (hΩ.shrunkDomain (2 * δ)).measurableSet (hΩ.shrunkDomain δ).measurableSet
    hS₂_sub (shrunkDomain_subset Ω δ)
    (fun x hx y hy ↦ mem_shrunkDomain_of_mem_closedBall hδ.le (by rwa [← two_mul]) (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_closedBall_zero_iff.mp hy)) hΔ_int
  have hcollar_int : IntegrableOn (fun x ↦ radialMollification φ δ u x - u x) K volume :=
    (integrableOn_const (C := (κ : ℝ) * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ)) * δ ^ (α : ℝ))
      (hs := hcollar_fin)).mono'
      ((((continuousOn_radialMollification_shrunkDomain hδ hφ_cont hφ_supp hu.continuousOn).sub
        (hu.continuousOn.mono (shrunkDomain_subset Ω δ))).mono sdiff_subset).aestronglyMeasurable
        hK_meas) (ae_restrict_of_forall_mem hK_meas fun x hx ↦
        (Real.norm_eq_abs _).trans_le (abs_radialMollification_sub_le_of_hasBoundaryHolderOnWith
          hδ hφ_cont hφ_nn hφ_supp hφ_int hu.continuousOn hu_bdry h3δ hx))
  have hsplit : ∫ x in shrunkDomain Ω δ, (radialMollification φ δ u x - u x) =
      (∫ x in S₂, (radialMollification φ δ u x - u x)) +
        ∫ x in K, (radialMollification φ δ u x - u x) := by
    rw [← Set.union_sdiff_cancel hS₂_sub, setIntegral_union disjoint_sdiff_self_right hK_meas
      hint_pair.1 hcollar_int]
  have hint_bound : ∫ x in S₂, (radialMollification φ δ u x - u x) ≤
      mollifierSecondMomentConst φ * C_lap * δ ^ (1 + (α : ℝ)) := by
    refine (hint_pair.2.trans (mul_le_mul_of_nonneg_left hΔ_bound
      (mul_nonneg (mollifierSecondMomentConst_nonneg hφ_nn) (sq_nonneg δ)))).trans_eq ?_
    have hpow : δ ^ 2 * δ ^ ((α : ℝ) - 1) = δ ^ (1 + (α : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_add hδ]; congr 1; ring
    calc mollifierSecondMomentConst φ * δ ^ 2 * (C_lap * δ ^ ((α : ℝ) - 1))
        = mollifierSecondMomentConst φ * C_lap * (δ ^ 2 * δ ^ ((α : ℝ) - 1)) := by ring
      _ = mollifierSecondMomentConst φ * C_lap * δ ^ (1 + (α : ℝ)) := by rw [hpow]
  have hcol_bound := setIntegral_collar_radialMollification_sub_le hΩ hδ hφ_cont hφ_nn hφ_supp
    hφ_int hu.continuousOn hu_bdry h3δ hcollar_fin hcollar_vol
  rw [hsplit]; linarith
end BoundaryCollar

/-! ### Section 4: Annular $C^2$ subharmonic / plurisubharmonic sharpness witness -/

section AnnularSharpness
private def posCube (t : ℝ) : ℝ := (max t 0) ^ 3

private lemma hasDerivAt_posCube (t : ℝ) : HasDerivAt posCube (3 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posCube =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.Eventually.mono (Iio_mem_nhds ht)
      fun s hs ↦ by simp [posCube, max_eq_right (le_of_lt hs)]
    have h0 : 3 * (max t 0) ^ 2 = 0 := by simp [max_eq_right ht.le]
    rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [posCube, max_self, zero_pow (by norm_num : 3 ≠ 0), sub_zero, zero_add,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ h ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      rcases le_total h 0 with hle | hge
      · rw [max_eq_right hle, zero_pow (by norm_num : 3 ≠ 0), abs_zero, mul_zero]; positivity
      · rw [max_eq_left hge, abs_of_nonneg (pow_nonneg hge 3), abs_of_nonneg hge]
        have hne : h ≠ 0 := hh; rw [show h⁻¹ * h ^ 3 = h ^ 2 by field_simp]
    · have hsq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
        (continuous_id.pow 2).tendsto 0
      rw [zero_pow (by norm_num : 2 ≠ 0)] at hsq; exact hsq.mono_left nhdsWithin_le_nhds
  · have hev : posCube =ᶠ[𝓝 t] fun s ↦ s ^ 3 := Filter.Eventually.mono (Ioi_mem_nhds ht)
      fun s hs ↦ by simp [posCube, max_eq_left (le_of_lt hs)]
    rw [show 3 * (max t 0) ^ 2 = ((3 : ℕ) : ℝ) * t ^ (3 - 1) by rw [max_eq_left ht.le]; norm_num]
    exact (hasDerivAt_pow 3 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_posCube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3 * (max s 0) ^ 2) (6 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ 3 * (max s 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by simp [max_eq_right (le_of_lt hs)]
    have h0 : 6 * max t 0 = 0 := by simp [max_eq_right ht.le]
    rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ 3 * |h|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      rcases le_total h 0 with hle | hge
      · rw [max_eq_right hle, zero_pow (by norm_num : 2 ≠ 0), mul_zero, abs_zero, mul_zero]
        positivity
      · rw [max_eq_left hge, abs_of_nonneg hge, abs_of_nonneg (by positivity)]
        have hne : h ≠ 0 := hh; rw [show h⁻¹ * (3 * h ^ 2) = 3 * h by field_simp]
    · have habs : Tendsto (fun h : ℝ ↦ 3 * |h|) (𝓝 0) (𝓝 (3 * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at habs; exact habs.mono_left nhdsWithin_le_nhds
  · have hev : (fun s : ℝ ↦ 3 * (max s 0) ^ 2) =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by simp [max_eq_left (le_of_lt hs)]
    rw [show 6 * max t 0 = 3 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) by
      rw [max_eq_left ht.le]; norm_num; ring]
    exact ((hasDerivAt_pow 2 t).const_mul 3).congr_of_eventuallyEq hev

private lemma contDiff_posCube : ContDiff ℝ 2 posCube := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posCube t).differentiableAt, by simp, ?_⟩
  rw [show deriv posCube = fun s : ℝ ↦ 3 * (max s 0) ^ 2 from
    funext fun t ↦ (hasDerivAt_posCube t).deriv,
    show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_posCube t).differentiableAt, by simp, contDiff_zero.mpr ?_⟩
  rw [show deriv (fun s : ℝ ↦ 3 * (max s 0) ^ 2) = fun t : ℝ ↦ 6 * max t 0 from
    funext fun t ↦ (hasDerivAt_deriv_posCube t).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private lemma deriv_posCube_sub (r₀ t : ℝ) :
    deriv (fun s : ℝ ↦ posCube (s - r₀ ^ 2)) t = 3 * (max (t - r₀ ^ 2) 0) ^ 2 := by
  have h := (hasDerivAt_posCube (t - r₀ ^ 2)).comp t ((hasDerivAt_id t).sub_const (r₀ ^ 2))
  simpa only [Function.comp_def, id_eq, mul_one] using h.deriv

private lemma deriv_deriv_posCube_sub (r₀ t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ posCube (s - r₀ ^ 2))) t = 6 * max (t - r₀ ^ 2) 0 := by
  rw [show deriv (fun s : ℝ ↦ posCube (s - r₀ ^ 2)) = fun s : ℝ ↦ 3 * (max (s - r₀ ^ 2) 0) ^ 2 from
    funext (deriv_posCube_sub r₀)]
  have h := (hasDerivAt_deriv_posCube (t - r₀ ^ 2)).comp t ((hasDerivAt_id t).sub_const (r₀ ^ 2))
  simpa only [Function.comp_def, id_eq, mul_one] using h.deriv

section AnnularReal
variable {E : Type*} [NormedAddCommGroup E]
/-- Explicit $C^2$ radial annular subharmonic witness
$u_{r_0}(x) = (\max(\|x\|^2 - r_0^2, 0))^3$. -/
def radialAnnularSubharmonic (r₀ : ℝ) (x : E) : ℝ := (max (‖x‖ ^ 2 - r₀ ^ 2) 0) ^ 3

/-- Definitional formula for `MeasureTheory.radialAnnularSubharmonic`. -/
theorem radialAnnularSubharmonic_def (r₀ : ℝ) :
    (radialAnnularSubharmonic r₀ : E → ℝ) = fun x ↦ (max (‖x‖ ^ 2 - r₀ ^ 2) 0) ^ 3 := by rfl

/-- Pointwise evaluation of `MeasureTheory.radialAnnularSubharmonic`. -/
@[simp, grind =] theorem radialAnnularSubharmonic_apply (r₀ : ℝ) (x : E) :
    radialAnnularSubharmonic r₀ x = (max (‖x‖ ^ 2 - r₀ ^ 2) 0) ^ 3 := by rfl

/-- Pointwise nonnegativity $u_{r_0}(x) \ge 0$. -/
theorem radialAnnularSubharmonic_nonneg (r₀ : ℝ) (x : E) : 0 ≤ radialAnnularSubharmonic r₀ x :=
  pow_nonneg (le_max_right _ _) 3

/-- Vanishing $u_{r_0}(x) = 0$ on the closed ball $\|x\| \le r_0$ ($r_0 \ge 0$). -/
theorem radialAnnularSubharmonic_eq_zero_of_norm_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {x : E}
    (hx : ‖x‖ ≤ r₀) : radialAnnularSubharmonic r₀ x = 0 := by
  rw [radialAnnularSubharmonic_apply, max_eq_right (by nlinarith [norm_nonneg x])]; norm_num

/-- Strict positivity $u_{r_0}(x) > 0$ outside the closed ball $\|x\| > r_0$ ($r_0 \ge 0$). -/
theorem radialAnnularSubharmonic_pos_of_norm_gt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {x : E}
    (hx : r₀ < ‖x‖) : 0 < radialAnnularSubharmonic r₀ x := by
  have hpos : 0 < ‖x‖ ^ 2 - r₀ ^ 2 := by nlinarith [norm_nonneg x]
  rw [radialAnnularSubharmonic_apply, max_eq_left hpos.le]; positivity
end AnnularReal

section AnnularInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- $C^2$ regularity of `MeasureTheory.radialAnnularSubharmonic` on any real inner product space. -/
theorem contDiff_radialAnnularSubharmonic (r₀ : ℝ) :
    ContDiff ℝ 2 (radialAnnularSubharmonic r₀ : E → ℝ) :=
  contDiff_posCube.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

/-- Nonnegativity of the Laplacian $\Delta u_{r_0}(x) \ge 0$ everywhere on a finite-dimensional
real inner product space. -/
theorem laplacian_radialAnnularSubharmonic_nonneg [FiniteDimensional ℝ E] (r₀ : ℝ) (x : E) :
    0 ≤ Δ (radialAnnularSubharmonic r₀ : E → ℝ) x := by
  let ρ : ℝ → ℝ := fun t ↦ posCube (t - r₀ ^ 2)
  have hρ : ContDiff ℝ 2 ρ := contDiff_posCube.comp (contDiff_id.sub contDiff_const)
  rw [show (radialAnnularSubharmonic r₀ : E → ℝ) = fun y ↦ ρ (‖y‖ ^ 2) from rfl,
    hρ.laplacian_comp_norm_sq x, deriv_posCube_sub, deriv_deriv_posCube_sub]
  have h1 : 0 ≤ 4 * ‖x‖ ^ 2 * (6 * max (‖x‖ ^ 2 - r₀ ^ 2) 0) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (le_max_right _ _))
  have h2 : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) * (3 * (max (‖x‖ ^ 2 - r₀ ^ 2) 0) ^ 2) := by positivity
  linarith

/-- Vanishing $\Delta u_{r_0}(x) = 0$ on the open ball $\|x\| < r_0$ ($r_0 \ge 0$). -/
theorem laplacian_radialAnnularSubharmonic_eq_zero_of_norm_lt [FiniteDimensional ℝ E]
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {x : E} (hx : ‖x‖ < r₀) :
    Δ (radialAnnularSubharmonic r₀ : E → ℝ) x = 0 := by
  have hev : (radialAnnularSubharmonic r₀ : E → ℝ) =ᶠ[𝓝 x] fun _ : E ↦ (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact radialAnnularSubharmonic_eq_zero_of_norm_le hr₀ (mem_ball_zero_iff.mp hy).le
  rw [(laplacian_congr_nhds hev).self_of_nhds]; simp
end AnnularInnerProduct

section AnnularPlurisubharmonic
/-- Global plurisubharmonicity of `MeasureTheory.radialAnnularSubharmonic` on any open subset of
any complex inner product space (in particular on `EuclideanSpace ℂ (Fin n)`). -/
theorem isPlurisubharmonicOn_radialAnnularSubharmonic {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (r₀ : ℝ) {U : Set V} (hU : IsOpen U) :
    Complex.IsPlurisubharmonicOn (fun z : V ↦ (radialAnnularSubharmonic r₀ z : EReal)) U := by
  let ρ : ℝ → ℝ := fun t ↦ posCube (t - r₀ ^ 2)
  have hρ : ContDiff ℝ 2 ρ := contDiff_posCube.comp (contDiff_id.sub contDiff_const)
  have hu_c2 : ContDiff ℝ 2 (radialAnnularSubharmonic r₀ : V → ℝ) :=
    hρ.comp (contDiff_norm_sq ℂ)
  rw [Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hu_c2.contDiffOn]
  intro z _ v
  rw [show (radialAnnularSubharmonic r₀ : V → ℝ) = ρ ∘ (fun w : V ↦ ‖w‖ ^ 2) from rfl]
  have h2_nn : 0 ≤ iteratedDeriv 2 ρ (‖z‖ ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_posCube_sub]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  have hle := TauCeti.le_re_leviForm_scalar_comp_apply_self (f := fun w : V ↦ ‖w‖ ^ 2)
    hρ.contDiffAt (contDiff_norm_sq ℂ).contDiffAt h2_nn v
  have hns : (TauCeti.leviForm (fun w : V ↦ ‖w‖ ^ 2) z v v).re = ‖v‖ ^ 2 := by
    rw [TauCeti.leviForm_norm_sq]; simp [← Complex.ofReal_pow]
  rw [deriv_posCube_sub, hns] at hle; exact le_trans (by positivity) hle
end AnnularPlurisubharmonic

section ShrunkBallSharpness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- On any nontrivial real normed space, the $\delta$-shrunk subdomain of `Metric.ball 0 R` is
`Metric.ball 0 (R - δ)` whenever $0 \le \delta < R$. -/
theorem shrunkDomain_ball_eq_ball [Nontrivial E] {R δ : ℝ} (hδ : 0 ≤ δ) (hδR : δ < R) :
    shrunkDomain (ball (0 : E) R) δ = ball (0 : E) (R - δ) := by
  have hR : 0 < R := hδ.trans_lt hδR
  have hne_univ : ball (0 : E) R ≠ univ := by
    obtain ⟨e, he⟩ := exists_norm_eq (E := E) hR.le
    intro h; have hm : e ∈ ball (0 : E) R := h ▸ mem_univ e
    rw [mem_ball_zero_iff, he] at hm; exact lt_irrefl R hm
  have hinf : ∀ x ∈ ball (0 : E) R, infDist x (ball (0 : E) R)ᶜ = R - ‖x‖ := fun x hx ↦ by
    have hx_lt : ‖x‖ < R := mem_ball_zero_iff.mp hx
    refine le_antisymm ?_ ?_
    · by_cases hx0 : x = 0
      · subst hx0; obtain ⟨e, he⟩ := exists_norm_eq (E := E) hR.le
        exact (infDist_le_dist_of_mem (show e ∈ (ball (0 : E) R)ᶜ by simp [he])).trans_eq
          (by rw [dist_zero_left, he, norm_zero, sub_zero])
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : E := (R / ‖x‖) • x
        have hy_norm : ‖y‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le),
            div_mul_cancel₀ R hx_pos.ne']
        refine (infDist_le_dist_of_mem (show y ∈ (ball (0 : E) R)ᶜ by simp [hy_norm])).trans_eq ?_
        rw [dist_eq_norm, show x - y = (1 - R / ‖x‖) • x by dsimp only [y]; rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_div hx_pos).mpr hx_lt.le))]
        field_simp [hx_pos.ne']; ring
    · refine (le_infDist (nonempty_compl.mpr hne_univ)).mpr fun y hy ↦ ?_
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y - x) x
      rw [dist_comm, dist_eq_norm]; linarith
  ext x; rw [mem_shrunkDomain_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hlt := h.resolve_left hne_univ; rw [hinf x hx] at hlt; rw [mem_ball_zero_iff]; linarith
  · have hx_lt : ‖x‖ < R - δ := mem_ball_zero_iff.mp hx
    have hxR : x ∈ ball (0 : E) R := mem_ball_zero_iff.mpr (by linarith)
    exact ⟨hxR, Or.inr (by rw [hinf x hxR]; linarith)⟩
end ShrunkBallSharpness

section Counterexample
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strict positivity of the shrunk-domain mollification deficit for
`MeasureTheory.radialAnnularSubharmonic (R - δ)` on `Metric.ball 0 R` ($0 < \delta < R$). -/
theorem setIntegral_radialMollification_radialAnnularSubharmonic_pos [Nontrivial E]
    {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    0 < ∫ x in shrunkDomain (ball (0 : E) R) δ,
      (radialMollification normalizedRadialBump δ (radialAnnularSubharmonic (R - δ)) x -
        radialAnnularSubharmonic (R - δ) x) := by
  let r₀ := R - δ; have hr₀ : 0 < r₀ := sub_pos.mpr hδR
  let u : E → ℝ := radialAnnularSubharmonic r₀
  rw [shrunkDomain_ball_eq_ball hδ.le hδR]
  have hu_cont : Continuous u := (contDiff_radialAnnularSubharmonic r₀).continuous
  have hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → normalizedRadialBump w = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  let f : E → ℝ := fun x ↦ radialMollification normalizedRadialBump δ u x - u x
  have hf_cont : Continuous f :=
    ((contDiff_radialMollification (n := 0) hδ hφ_supp contDiff_normalizedRadialBump
      hu_cont.locallyIntegrable).continuous).sub hu_cont
  have hf_nn : ∀ x ∈ ball (0 : E) r₀, 0 ≤ f x := fun x hx ↦ by
    dsimp only [f, u]
    rw [radialAnnularSubharmonic_eq_zero_of_norm_le hr₀.le (mem_ball_zero_iff.mp hx).le, sub_zero]
    exact radialMollification_nonneg hδ.le normalizedRadialBump_nonneg
      (radialAnnularSubharmonic_nonneg r₀) x
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) zero_le_one
  let s : ℝ := min (r₀ / 2) (δ / 4)
  have hs_pos : 0 < s := lt_min (half_pos hr₀) (by linarith)
  have hs_r₀ : s ≤ r₀ / 2 := min_le_left _ _; have hs_δ : s ≤ δ / 4 := min_le_right _ _
  let x₀ : E := (r₀ - s) • e
  have hx₀_ball : x₀ ∈ ball (0 : E) r₀ := by
    rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have hfx₀_pos : 0 < f x₀ := by
    dsimp only [f, u]
    rw [radialAnnularSubharmonic_eq_zero_of_norm_le hr₀.le (mem_ball_zero_iff.mp hx₀_ball).le,
      sub_zero, radialMollification_apply]
    let y₀ : E := (-(δ / 2)) • e
    have hxy_norm : ‖x₀ - y₀‖ = r₀ - s + δ / 2 := by
      rw [show x₀ - y₀ = (r₀ - s + δ / 2) • e by
        dsimp only [x₀, y₀]; rw [sub_eq_add_neg, ← neg_smul, neg_neg, ← add_smul],
        norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    have huy₀_pos : 0 < radialAnnularSubharmonic r₀ (x₀ - y₀) :=
      radialAnnularSubharmonic_pos_of_norm_gt hr₀.le (by rw [hxy_norm]; linarith)
    have hφy₀_pos : 0 < rescaledMollifier normalizedRadialBump δ y₀ := by
      rw [rescaledMollifier_apply, normalizedRadialBump_apply, radialSmoothBump_apply]
      have hnorm : ‖δ⁻¹ • y₀‖ = 1 / 2 := by
        dsimp only [y₀]
        rw [smul_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (inv_pos.mpr hδ), abs_of_pos (half_pos hδ)]; field_simp [hδ.ne']
      exact mul_pos (Real.rpow_pos_of_pos hδ _)
        (mul_pos (inv_pos.mpr (integral_radialSmoothBump_pos (E := E)))
          (expNegInvGlue.pos_of_pos (by rw [hnorm]; norm_num)))
    have hint_cont : Continuous
        (fun y : E ↦ radialAnnularSubharmonic r₀ (x₀ - y) *
          rescaledMollifier normalizedRadialBump δ y) :=
      (hu_cont.comp (continuous_const.sub continuous_id)).mul
        (contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous
    exact hint_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hasCompactSupport_rescaledMollifier hδ hφ_supp).mul_left
      (fun y ↦ mul_nonneg (radialAnnularSubharmonic_nonneg r₀ _)
        (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg y))
      (mul_pos huy₀_pos hφy₀_pos).ne'
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds hx₀_ball)
      (hf_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hfx₀_pos))))
  have hf_int : IntegrableOn f (ball (0 : E) r₀) volume :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).mono_set
      ball_subset_closedBall
  have hvol_pos : 0 < volume.real (ball x₀ ρ) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨measure_ball_pos volume x₀ hρ_pos, measure_ball_lt_top⟩
  calc (0 : ℝ)
      < volume.real (ball x₀ ρ) * (f x₀ / 2) := mul_pos hvol_pos (half_pos hfx₀_pos)
    _ = ∫ _x in ball x₀ ρ, (f x₀ / 2) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in ball x₀ ρ, f x := setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hf_int.mono_set fun x hx ↦ (hρ_sub hx).1) measurableSet_ball
        fun x hx ↦ (hρ_sub hx).2.le
    _ ≤ ∫ x in ball (0 : E) r₀, f x := setIntegral_mono_set hf_int
        (ae_restrict_of_forall_mem measurableSet_ball hf_nn)
        (Eventually.of_forall fun x hx ↦ (hρ_sub hx).1)

/-- **Sharpness counterexample witness**: on any nontrivial finite-dimensional real
inner product space, for any $0 < \delta < R$, the $C^2$ radial annular subharmonic function
$u = u_{R - \delta}$ satisfies $\Delta u \ge 0$ everywhere and $\Delta u = 0$ identically on
$B_R(0)_\delta = B_{R - \delta}(0)$, yet
$$\int_{B_R(0)_\delta} (u^\delta(x) - u(x))\,\mathrm{d}x > 0
  = a\,\delta^2 \int_{B_R(0)_\delta} \Delta u(z)\,\mathrm{d}z$$
for every constant $a \in \mathbb{R}$. -/
theorem exists_contDiff_laplacian_nonneg_setIntegral_mollification_pos_laplacian_zero
    [Nontrivial E] {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (∀ z : E, 0 ≤ Δ u z) ∧
      (∀ z ∈ shrunkDomain (ball (0 : E) R) δ, Δ u z = 0) ∧
      (∫ z in shrunkDomain (ball (0 : E) R) δ, Δ u z = 0) ∧
      0 < ∫ x in shrunkDomain (ball (0 : E) R) δ,
        (radialMollification normalizedRadialBump δ u x - u x) ∧
      ∀ a : ℝ, ¬ (∫ x in shrunkDomain (ball (0 : E) R) δ,
        (radialMollification normalizedRadialBump δ u x - u x) ≤
          a * δ ^ 2 * ∫ z in shrunkDomain (ball (0 : E) R) δ, Δ u z) := by
  have hΔ_zero : ∀ z ∈ shrunkDomain (ball (0 : E) R) δ,
      Δ (radialAnnularSubharmonic (R - δ) : E → ℝ) z = 0 := fun z hz ↦ by
    rw [shrunkDomain_ball_eq_ball hδ.le hδR, mem_ball_zero_iff] at hz
    exact laplacian_radialAnnularSubharmonic_eq_zero_of_norm_lt (sub_nonneg.mpr hδR.le) hz
  have hΔ_int_zero : ∫ z in shrunkDomain (ball (0 : E) R) δ,
      Δ (radialAnnularSubharmonic (R - δ) : E → ℝ) z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hΔ_zero
  have hpos := setIntegral_radialMollification_radialAnnularSubharmonic_pos (E := E) hδ hδR
  refine ⟨radialAnnularSubharmonic (R - δ), contDiff_radialAnnularSubharmonic (R - δ),
    laplacian_radialAnnularSubharmonic_nonneg (R - δ), hΔ_zero, hΔ_int_zero, hpos,
    fun a hle ↦ ?_⟩
  rw [hΔ_int_zero, mul_zero] at hle; linarith

/-- Plurisubharmonic sharpness witness on any nontrivial finite-dimensional complex inner product
space $V$ equipped with its underlying real inner product (specializing directly to
`EuclideanSpace ℂ (Fin n)` for $n \ge 1$). -/
theorem exists_plurisubharmonic_setIntegral_mollification_pos_laplacian_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℂ V]
    [Nontrivial V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ u : V → ℝ, ContDiff ℝ 2 u ∧
      Complex.IsPlurisubharmonicOn (fun z : V ↦ (u z : EReal)) (ball (0 : V) R) ∧
      (∀ z : V, 0 ≤ Δ u z) ∧
      (∫ z in shrunkDomain (ball (0 : V) R) δ, Δ u z = 0) ∧
      ∀ a : ℝ, ¬ (∫ x in shrunkDomain (ball (0 : V) R) δ,
        (radialMollification normalizedRadialBump δ u x - u x) ≤
          a * δ ^ 2 * ∫ z in shrunkDomain (ball (0 : V) R) δ, Δ u z) := by
  have hΔ_int_zero : ∫ z in shrunkDomain (ball (0 : V) R) δ,
      Δ (radialAnnularSubharmonic (R - δ) : V → ℝ) z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [shrunkDomain_ball_eq_ball hδ.le hδR, mem_ball_zero_iff] at hz
      exact laplacian_radialAnnularSubharmonic_eq_zero_of_norm_lt (sub_nonneg.mpr hδR.le) hz
  have hpos := setIntegral_radialMollification_radialAnnularSubharmonic_pos (E := V) hδ hδR
  refine ⟨radialAnnularSubharmonic (R - δ), contDiff_radialAnnularSubharmonic (R - δ),
    isPlurisubharmonicOn_radialAnnularSubharmonic (R - δ) isOpen_ball,
    laplacian_radialAnnularSubharmonic_nonneg (R - δ), hΔ_int_zero, fun a hle ↦ ?_⟩
  rw [hΔ_int_zero, mul_zero] at hle; linarith
end Counterexample
end AnnularSharpness

end MeasureTheory
