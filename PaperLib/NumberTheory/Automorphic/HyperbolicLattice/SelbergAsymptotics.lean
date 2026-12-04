module

public import PaperLib.NumberTheory.Automorphic.HyperbolicLattice.SelbergTransform

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Asymptotics of the Selberg/Harish-Chandra Transform of Hyperbolic Ball Indicators

This module establishes, under standard Lean axioms, the Beta-contour integral evaluation,
vertical-line Gamma ratio modulus bounds, and leading spectral asymptotics of
`PaperLib.HyperbolicLattice.hypBallSelbergTransform` along both the temperate real axis and the
exceptional imaginary segment, together with explicit three-dimensional specializations.

## Main definitions

This module introduces no new definitions; it proves spectral asymptotics for
`PaperLib.HyperbolicLattice.hypBallSelbergTransform` and
`PaperLib.HyperbolicLattice.hypBallContourCoeff` from `SelbergTransform`.

## Main results

* `PaperLib.HyperbolicLattice.integral_one_sub_exp_I_cpow_mul_exp_neg`: exact Beta-contour
  evaluation on `[0, 2π]`.
* `PaperLib.HyperbolicLattice.norm_gamma_I_mul_div_gamma_add_le`: vertical-line modulus bound for
  `Γ(it) / Γ(b + it)`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_asymp_exp`: real-axis leading asymptotic
  with phase `exp(itr)`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_asymp`: real-axis leading asymptotic with
  phase `X^{it}`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_imag_asymp`: imaginary-axis leading
  asymptotic for `h_r(iτ)`.
* `PaperLib.HyperbolicLattice.hypBallSelbergTransform_asymp_exp_three_lead`,
  `PaperLib.HyperbolicLattice.hypBallSelbergTransform_imag_asymp_three_one`: explicit `n = 3`
  evaluations of the real and imaginary leading asymptotic terms, together with the exact
  discrepancy identity at `t = i`.

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.
* H. Huber, *Zur analytischen Theorie hyperbolischer Raumformen und Bewegungsgruppen*, Math. Ann.
  **138** (1959), 1–26.
* P. D. Lax and R. S. Phillips, *The asymptotic distribution of lattice points in Euclidean and
  non-Euclidean spaces*, J. Funct. Anal. **46** (1982), 280–350.
* J. Elstrodt, F. Grunewald, and J. Mennicke, *Groups Acting on Hyperbolic Space*,
  Springer-Verlag, Berlin, 1998.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Grad. Stud. Math. **53**,
  Amer. Math. Soc., Providence, RI, 2002.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, Boston, 2010.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace PaperLib.HyperbolicLattice

section Asymptotics

private lemma cpow_mul_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (s : ℂ) :
    (u * v) ^ s = u ^ s * v ^ s := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have harg_u := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hu))
  have harg_v := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hv))
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu0 hv0),
    Complex.log_mul hu0 hv0 ⟨by linarith, by linarith⟩, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hu0, ← Complex.cpow_def_of_ne_zero hv0]

private lemma ofReal_mul_cpow {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((c : ℂ) * z) ^ s = (c : ℂ) ^ s * z ^ s := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hz), Complex.log_ofReal_mul hc hz,
    Complex.ofReal_log hc.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hc0, ← Complex.cpow_def_of_ne_zero hz]

private lemma norm_one_sub_cpow_sub_one_le {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) ^ (a : ℂ) - 1‖ ≤
      (a * max ((2 : ℝ) ^ (1 - a)) ((3 / 2 : ℝ) ^ (a - 1))) * ‖w‖ := by
  let M : ℝ := a * max ((2 : ℝ) ^ (1 - a)) ((3 / 2 : ℝ) ^ (a - 1))
  have hf : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
      HasDerivWithinAt (fun x : ℂ ↦ x ^ (a : ℂ)) ((a : ℂ) * z ^ ((a : ℂ) - 1))
        (Metric.closedBall (1 : ℂ) (1 / 2)) z := by
    intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_re : 1 / 2 ≤ z.re := by
      have h := Complex.re_le_norm (1 - z); rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h
      linarith
    exact (((hasDerivAt_id z).cpow (hasDerivAt_const z (a : ℂ))
      (Complex.mem_slitPlane_iff.mpr
        (.inl (by simpa using by linarith : 0 < (id z).re)))).congr_deriv
      (by simp [mul_comm])).hasDerivWithinAt
  have hbd : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖(a : ℂ) * z ^ ((a : ℂ) - 1)‖ ≤ M := by
    intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_low : 1 / 2 ≤ ‖z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, norm_sub_rev] at h; linarith
    have hz_high : ‖z‖ ≤ 3 / 2 := by
      have h := norm_add_le (1 : ℂ) (z - 1); simpa using h.trans (by norm_num; linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (by linarith)),
      show ((a : ℂ) - 1).re = a - 1 by simp, show ((a : ℂ) - 1).im = 0 by simp, mul_zero,
      Real.exp_zero, div_one]
    have hrpow : ‖z‖ ^ (a - 1) ≤ max ((2 : ℝ) ^ (1 - a)) ((3 / 2 : ℝ) ^ (a - 1)) := by
      rcases le_total a 1 with ha1 | ha1
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hz_low (by linarith)).trans
          ((by rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring :
            (1 / 2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (1 - a)).trans_le (le_max_left _ _))
      · exact (Real.rpow_le_rpow (by linarith) hz_high (by linarith)).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left hrpow ha.le
  have hmv := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
    (Metric.mem_closedBall_self (by norm_num))
    (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hw)
  rwa [Complex.one_cpow, sub_sub_cancel_left, norm_neg] at hmv

private lemma abs_one_add_rpow_sub_one_le {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |(1 + x) ^ b - 1| ≤ (b * max ((2 : ℝ) ^ (1 - b)) ((3 / 2 : ℝ) ^ (b - 1))) * x := by
  have hw : ‖(-(x : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx
  have hmv := norm_one_sub_cpow_sub_one_le hb hw
  have h1 : (1 - (-(x : ℂ))) ^ (b : ℂ) - 1 = (((1 + x) ^ b - 1 : ℝ) : ℂ) := by
    rw [sub_neg_eq_add, show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
  rw [h1, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hx0] at hmv
  exact hmv

private lemma integral_exp_neg_mul_eq {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    ∫ u in (0 : ℝ)..r, Real.exp (-c * u) = (1 - Real.exp (-c * r)) / c := by
  have hd : ∀ u ∈ [[(0 : ℝ), r]],
      HasDerivAt (fun x : ℝ ↦ -(Real.exp (-c * x) / c)) (Real.exp (-c * u)) u := fun u _ ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    convert (hl.exp.div_const c).neg using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 r)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma gamma_not_neg_nat_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (m : ℕ) : z ≠ -(m : ℂ) :=
  fun hm ↦ hz (by
    have h := congrArg Complex.im hm
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at h; exact h)

private lemma gamma_not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) :=
  fun hm ↦ by
    have h := congrArg Complex.re hm; simp only [Complex.neg_re, Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma gamma_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero (gamma_not_neg_nat_of_im_ne_zero hz)

private lemma gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero (gamma_not_neg_nat_of_re_pos hz)

/-- Exact Beta-contour integral evaluation: for `a ≥ 0` and `t > 0`,
`(-I / (1 - exp (-2 π t))) * ∫_0^{2π} (1 - exp (i y)) ^ a * exp (-t y) dy =
Γ(a + 1) Γ(i t) / Γ(a + 1 + i t)`. -/
theorem integral_one_sub_exp_I_cpow_mul_exp_neg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (-Complex.I / (1 - Real.exp (-2 * Real.pi * t))) *
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        (1 - Complex.exp (y * Complex.I)) ^ (a : ℂ) * Real.exp (-t * y) =
      Complex.Gamma (a + 1) * Complex.Gamma (Complex.I * t) /
        Complex.Gamma (a + 1 + Complex.I * t) := by
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hden_ne : (1 : ℂ) - (Real.exp (-2 * Real.pi * t) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [Complex.ofReal_zero, Complex.cpow_zero, one_mul, zero_add]
    rw [intervalIntegral.integral_ofReal, integral_exp_neg_mul_eq ht.ne' (2 * Real.pi),
      show -t * (2 * Real.pi) = -2 * Real.pi * t by ring, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_one]
    have hit0 : I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
    have hGit0 : Complex.Gamma (I * (t : ℂ)) ≠ 0 := gamma_ne_zero_of_im_ne_zero (by simp [ht.ne'])
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.Gamma_one, one_mul, add_comm (1 : ℂ) (I * t), Complex.Gamma_add_one _ hit0,
      div_mul_cancel_right₀ hGit0, inv_eq_one_div, eq_div_iff hit0]
    calc (-I / (1 - (Real.exp (-2 * Real.pi * t) : ℂ))) *
          ((1 - (Real.exp (-2 * Real.pi * t) : ℂ)) / t) * (I * t)
        = (-I / (1 - (Real.exp (-2 * Real.pi * t) : ℂ)) *
            (1 - (Real.exp (-2 * Real.pi * t) : ℂ))) * ((t : ℂ)⁻¹ * t) * I := by ring
      _ = -I * 1 * I := by rw [div_mul_cancel₀ _ hden_ne, inv_mul_cancel₀ htC]
      _ = 1 := by rw [mul_one, neg_mul, Complex.I_mul_I, neg_neg]
  have hstep : ∀ s : ℂ, 0 < s.re →
      (1 - Complex.exp (2 * Real.pi * I * s)) *
          (Complex.Gamma s * Complex.Gamma (a + 1) / Complex.Gamma (s + (a + 1))) +
        I * ∫ y in (0 : ℝ)..(2 * Real.pi),
          (1 - Complex.exp (y * I)) ^ (a : ℂ) * Complex.exp (s * (y * I)) = 0 := by
    intro s hs
    let G : ℂ → ℂ := fun z ↦ (1 - Complex.exp z) ^ (a : ℂ) * Complex.exp (s * z)
    have hrect : ∀ {R : ℝ}, 0 < R →
        ((∫ x in (-R)..0, G x) - ∫ x in (-R)..0, G (x + (2 * Real.pi : ℝ) * I)) +
          I * (∫ y in (0 : ℝ)..(2 * Real.pi), G (y * I)) -
          I * (∫ y in (0 : ℝ)..(2 * Real.pi), G ((-R : ℂ) + y * I)) = 0 := by
      intro R hR
      have hcont : ContinuousOn G ([[-R, 0]] ×ℂ [[0, 2 * Real.pi]]) := by
        refine continuousOn_of_forall_continuousAt fun z hz ↦ ?_
        rw [Complex.mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by positivity)] at hz
        have hre_nn : 0 ≤ (1 - Complex.exp z).re := by
          have h1 := Complex.re_le_norm (Complex.exp z); rw [Complex.norm_exp] at h1
          rw [Complex.sub_re, Complex.one_re]; linarith [Real.exp_le_one_iff.mpr hz.1.2]
        exact (ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (a : ℂ)) (f := fun w ↦ 1 - Complex.exp w)
          (Complex.continuousAt_cpow_const_of_re_pos (.inl hre_nn) (by simpa using ha_pos))
          (continuousAt_const.sub (Complex.continuous_exp.continuousAt (x := z)))).mul
          (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))
      let z1 : ℂ := ((-R : ℝ) : ℂ)
      let z2 : ℂ := ((2 * Real.pi : ℝ) : ℂ) * I
      have hdiff : DifferentiableOn ℂ G
          (Ioo (min z1.re z2.re) (max z1.re z2.re) ×ℂ Ioo (min z1.im z2.im) (max z1.im z2.im)) := by
        intro z hz
        have hre_lt : z.re < 0 := by
          have hz1 := (Complex.mem_reProdIm.mp hz).1.2
          have hz1_re : z1.re = -R := Complex.ofReal_re (-R)
          have hz2_re : z2.re = 0 := by simp [z2]
          rwa [hz1_re, hz2_re, max_eq_right (by linarith : -R ≤ 0)] at hz1
        have hslit : 1 - Complex.exp z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by
          have h1 := Complex.re_le_norm (Complex.exp z); rw [Complex.norm_exp] at h1
          rw [Complex.sub_re, Complex.one_re]; linarith [Real.exp_lt_one_iff.mpr hre_lt]))
        exact ((((differentiableAt_const (1 : ℂ)).sub (Complex.differentiable_exp z)).cpow
          (differentiableAt_const (a : ℂ)) hslit).mul
          ((differentiableAt_const s).mul differentiableAt_id).cexp).differentiableWithinAt
      simpa [z1, z2, smul_eq_mul] using
        Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
          G z1 z2 (by convert hcont using 2 <;> simp [z1, z2]) hdiff
    let gbeta : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (((a : ℂ) + 1) - 1)
    have hbot_eq : ∀ {R : ℝ}, 0 < R → ∫ x in (-R)..0, G x = ∫ u in (Real.exp (-R))..1, gbeta u := by
      intro R _
      have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := -R) (b := 0)
        (g := gbeta) (f := Real.exp) (f' := Real.exp) Real.continuous_exp.continuousOn
        (fun x _ ↦ Real.hasDerivAt_exp x) (fun x _ ↦ (Real.exp_pos x).le)
      rw [Real.exp_zero] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hexp_pow : (Complex.exp x) ^ (s - 1) * Complex.exp x = Complex.exp (s * x) := by
        rw [← Complex.ofReal_exp x,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; ring
      dsimp only [G, gbeta, Function.comp_apply]
      rw [← hexp_pow, Complex.real_smul, Complex.ofReal_exp, add_sub_cancel_right]; ring
    have htop_eq : ∀ {R : ℝ}, 0 < R → ∫ x in (-R)..0, G (x + (2 * Real.pi : ℝ) * I) =
        Complex.exp (2 * Real.pi * I * s) * ∫ x in (-R)..0, G x := by
      intro R _; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hper : Complex.exp ((x : ℂ) + (2 * Real.pi : ℝ) * I) = Complex.exp x := by
        rw [Complex.exp_add, show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
      have hexp : Complex.exp (s * ((x : ℂ) + (2 * Real.pi : ℝ) * I)) =
          Complex.exp (2 * Real.pi * I * s) * Complex.exp (s * x) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [G]; rw [hper, hexp]; ring
    have ha1_re : 0 < ((a : ℂ) + 1).re := by simp; linarith
    have hbeta_int : IntervalIntegrable gbeta volume 0 1 :=
      Complex.betaIntegral_convergent hs ha1_re
    have hbot_tendsto : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..0, G x) atTop
        (𝓝 (Complex.betaIntegral s (a + 1))) := by
      have hprim : ContinuousWithinAt (fun b : ℝ ↦ ∫ u in (1 : ℝ)..b, gbeta u) (Icc 0 1) 0 :=
        intervalIntegral.continuousWithinAt_primitive (μ := volume) (a := (1 : ℝ)) (b₀ := (0 : ℝ))
          (b₁ := (0 : ℝ)) (b₂ := (1 : ℝ)) (by simp)
          (by rw [min_eq_right zero_le_one, max_self]; exact hbeta_int)
      have hneg : Tendsto (fun b : ℝ ↦ ∫ u in b..1, gbeta u) (𝓝[Icc (0 : ℝ) 1] 0)
          (𝓝 (Complex.betaIntegral s (a + 1))) := by
        have h0 : -∫ u in (1 : ℝ)..0, gbeta u = Complex.betaIntegral s (a + 1) := by
          rw [← intervalIntegral.integral_symm]; rfl
        rw [← h0]; exact (hprim.tendsto.neg).congr fun b ↦ (intervalIntegral.integral_symm 1 b).symm
      have hexp_t : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot,
          eventually_atTop.mpr ⟨0, fun _ hR ↦
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩⟩⟩
      exact (hneg.comp hexp_t).congr'
        (eventually_atTop.mpr ⟨1, fun _ hR ↦ (hbot_eq (by linarith)).symm⟩)
    have hleft_tendsto : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi),
        G ((-R : ℂ) + y * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let K : ℝ := (2 * Real.pi) * ((2 : ℝ) ^ a * Real.exp (|s.im| * (2 * Real.pi)))
      have hbd : ∀ᶠ (R : ℝ) in atTop,
          ‖∫ y in (0 : ℝ)..(2 * Real.pi), G ((-R : ℂ) + y * I)‖ ≤ K * Real.exp (-R * s.re) := by
        refine eventually_atTop.mpr ⟨(0 : ℝ), fun R hR ↦ ?_⟩
        have hpt : ∀ y ∈ Ι (0 : ℝ) (2 * Real.pi), ‖G ((-R : ℂ) + y * I)‖ ≤
            ((2 : ℝ) ^ a * Real.exp (|s.im| * (2 * Real.pi))) * Real.exp (-R * s.re) := by
          intro y hy; rw [uIoc_of_le (by positivity)] at hy
          have hn1 : ‖1 - Complex.exp ((-R : ℂ) + y * I)‖ ≤ 2 := (norm_sub_le _ _).trans (by
            rw [norm_one, Complex.norm_exp, show ((-R : ℂ) + y * I).re = -R by simp]
            linarith [Real.exp_le_one_iff.mpr (by linarith : -R ≤ 0)])
          have hpow : ‖(1 - Complex.exp ((-R : ℂ) + y * I)) ^ (a : ℂ)‖ ≤ (2 : ℝ) ^ a := by
            rw [norm_cpow_ofReal_exponent _ ha_pos]
            exact Real.rpow_le_rpow (norm_nonneg _) hn1 ha_pos.le
          have hexp : ‖Complex.exp (s * ((-R : ℂ) + y * I))‖ ≤
              Real.exp (|s.im| * (2 * Real.pi)) * Real.exp (-R * s.re) := by
            rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hre : (s * ((-R : ℂ) + y * I)).re = -R * s.re - s.im * y := by
              simp [Complex.mul_re]; ring
            have him_bd : -s.im * y ≤ |s.im| * (2 * Real.pi) :=
              (le_abs_self (-s.im * y)).trans (by
                rw [abs_mul, abs_neg, abs_of_pos hy.1]
                exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))
            linarith
          dsimp only [G]; rw [norm_mul]
          exact (mul_le_mul hpow hexp (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hint
        exact hint.trans_eq (by dsimp only [K]; ring)
      have hK0 : Tendsto (fun R : ℝ ↦ K * Real.exp (-R * s.re)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.atBot_mul_const hs))
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hK0
    have htop_t := (tendsto_const_nhds.mul hbot_tendsto).congr'
      (eventually_atTop.mpr ⟨1, fun _ hR ↦ (htop_eq (by linarith)).symm⟩)
    have hlhs_tendsto : Tendsto (fun R : ℝ ↦
        ((∫ x in (-R)..0, G x) - ∫ x in (-R)..0, G (x + (2 * Real.pi : ℝ) * I)) +
          I * (∫ y in (0 : ℝ)..(2 * Real.pi), G (y * I)) -
          I * (∫ y in (0 : ℝ)..(2 * Real.pi), G ((-R : ℂ) + y * I))) atTop
        (𝓝 ((1 - Complex.exp (2 * Real.pi * I * s)) * Complex.betaIntegral s (a + 1) +
          I * ∫ y in (0 : ℝ)..(2 * Real.pi), G (y * I))) := by
      convert ((hbot_tendsto.sub htop_t).add tendsto_const_nhds).sub
        (tendsto_const_nhds.mul hleft_tendsto) using 2
      ring
    have heq0 := tendsto_nhds_unique hlhs_tendsto
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun _ hR ↦ (hrect (by linarith)).symm⟩))
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ha1_re
    have hGne : Complex.Gamma (s + (a + 1)) ≠ 0 := gamma_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith)
    rw [← eq_div_of_mul_eq hGne (by rw [mul_comm, ← hG])]; simpa [G] using heq0
  have hL0 : Tendsto (fun σ : ℝ ↦
      (1 - Complex.exp (2 * Real.pi * I * ((σ : ℂ) + I * t))) *
          (Complex.Gamma ((σ : ℂ) + I * t) * Complex.Gamma (a + 1) /
            Complex.Gamma (((σ : ℂ) + I * t) + (a + 1))) +
        I * ∫ y in (0 : ℝ)..(2 * Real.pi), (1 - Complex.exp (y * I)) ^ (a : ℂ) *
          Complex.exp (((σ : ℂ) + I * t) * (y * I))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦
      (hstep ((σ : ℂ) + I * t) (by simpa using hσ)).symm)
  have hσ_lim : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + I * t) (𝓝[>] (0 : ℝ)) (𝓝 (I * t)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add
      tendsto_const_nhds
  have hG1 := (Complex.differentiableAt_Gamma _
    (gamma_not_neg_nat_of_im_ne_zero (by simp [ht.ne']))).continuousAt.tendsto.comp hσ_lim
  have hG2 := (Complex.differentiableAt_Gamma _
    (gamma_not_neg_nat_of_re_pos (by simp; linarith))).continuousAt.tendsto.comp
      (hσ_lim.add (tendsto_const_nhds (x := (a : ℂ) + 1)))
  have hint_lim : Tendsto (fun σ : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi),
      (1 - Complex.exp (y * I)) ^ (a : ℂ) * Complex.exp (((σ : ℂ) + I * t) * (y * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in (0 : ℝ)..(2 * Real.pi),
        (1 - Complex.exp (y * I)) ^ (a : ℂ) * Real.exp (-t * y))) := by
    have hcw : ContinuousWithinAt (fun σ : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi),
        (1 - Complex.exp (y * I)) ^ (a : ℂ) * Complex.exp (((σ : ℂ) + I * t) * (y * I)))
        (Ioi 0) 0 := by
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ ↦ (2 : ℝ) ^ a) ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
      · refine Eventually.of_forall fun σ ↦ (Continuous.continuousOn ?_).aestronglyMeasurable
          measurableSet_uIoc
        refine (continuous_iff_continuousAt.mpr fun y ↦ ContinuousAt.comp
          (g := fun w : ℂ ↦ w ^ (a : ℂ)) (Complex.continuousAt_cpow_const_of_re_pos (.inl ?_)
          (by simpa using ha_pos)) (by fun_prop)).mul (by fun_prop)
        have hre := Complex.re_le_norm (Complex.exp (y * I))
        rw [Complex.norm_exp_ofReal_mul_I] at hre; rw [Complex.sub_re, Complex.one_re]; linarith
      · refine eventually_nhdsWithin_of_forall fun σ (_ : 0 < σ) ↦
          Eventually.of_forall fun y hy ↦ ?_
        rw [uIoc_of_le (by positivity)] at hy
        have hn1 : ‖1 - Complex.exp (y * I)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)
        have hpow : ‖(1 - Complex.exp (y * I)) ^ (a : ℂ)‖ ≤ (2 : ℝ) ^ a := by
          rw [norm_cpow_ofReal_exponent _ ha_pos]
          exact Real.rpow_le_rpow (norm_nonneg _) hn1 ha_pos.le
        have hexp : ‖Complex.exp (((σ : ℂ) + I * t) * (y * I))‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff]
          have hre : (((σ : ℂ) + I * t) * (y * I)).re = -t * y := by simp [Complex.mul_re]
          rw [hre]; nlinarith [hy.1]
        rw [norm_mul]; simpa using mul_le_mul hpow hexp (norm_nonneg _) (by positivity)
      · exact Eventually.of_forall fun y _ ↦ ContinuousAt.continuousWithinAt (by fun_prop)
    convert hcw.tendsto using 2
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Complex.ofReal_zero, zero_add, show I * (t : ℂ) * (y * I) = ((-t * y : ℝ) : ℂ) by
      calc I * (t : ℂ) * (y * I) = (I * I) * ((t * y : ℝ) : ℂ) := by push_cast; ring
        _ = ((-t * y : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring, ← Complex.ofReal_exp]
  have hG2_ne : Complex.Gamma (I * t + (a + 1)) ≠ 0 := gamma_ne_zero_of_re_pos (by simp; linarith)
  have hexp_lim : Tendsto (fun σ : ℝ ↦ 1 - Complex.exp (2 * Real.pi * I * ((σ : ℂ) + I * t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - (Real.exp (-2 * Real.pi * t) : ℂ))) := by
    have hcont : ContinuousAt
        (fun σ : ℝ ↦ 1 - Complex.exp (2 * Real.pi * I * ((σ : ℂ) + I * t))) 0 := by fun_prop
    convert hcont.continuousWithinAt.tendsto using 2
    rw [Complex.ofReal_zero, zero_add, show 2 * (Real.pi : ℂ) * I * (I * t) =
      ((-2 * Real.pi * t : ℝ) : ℂ) by
      calc 2 * (Real.pi : ℂ) * I * (I * t)
          = (I * I) * ((2 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
        _ = ((-2 * Real.pi * t : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring,
      ← Complex.ofReal_exp]
  have hlimit_eq := tendsto_nhds_unique
    ((hexp_lim.mul ((hG1.mul tendsto_const_nhds).div hG2 hG2_ne)).add
      (tendsto_const_nhds.mul hint_lim)) hL0
  have hmul : I * ∫ y in (0 : ℝ)..(2 * Real.pi),
      (1 - Complex.exp (y * I)) ^ (a : ℂ) * Real.exp (-t * y) =
      -(1 - (Real.exp (-2 * Real.pi * t) : ℂ)) *
        (Complex.Gamma (I * t) * Complex.Gamma (a + 1) / Complex.Gamma (I * t + (a + 1))) := by
    linear_combination hlimit_eq
  calc (-I / (1 - Real.exp (-2 * Real.pi * t))) *
        ∫ y in (0 : ℝ)..(2 * Real.pi), (1 - Complex.exp (y * I)) ^ (a : ℂ) * Real.exp (-t * y)
      = (-1 / (1 - (Real.exp (-2 * Real.pi * t) : ℂ))) *
          (I * ∫ y in (0 : ℝ)..(2 * Real.pi),
            (1 - Complex.exp (y * I)) ^ (a : ℂ) * Real.exp (-t * y)) := by push_cast; ring
    _ = ((1 - (Real.exp (-2 * Real.pi * t) : ℂ)) / (1 - (Real.exp (-2 * Real.pi * t) : ℂ))) *
          (Complex.Gamma (a + 1) * Complex.Gamma (I * t) / Complex.Gamma (a + 1 + I * t)) := by
        rw [hmul, add_comm (I * (t : ℂ)) ((a : ℂ) + 1), mul_comm (Complex.Gamma (I * t))]
        ring
    _ = _ := by rw [div_self hden_ne, one_mul]

/-- Vertical-line modulus bound for the Gamma ratio: for every `b ≥ 1`, there exists `C > 0`
such that `‖Γ(i t) / Γ(b + i t)‖ ≤ C * t ^ (-b)` for all `t ≥ 1`. -/
theorem norm_gamma_I_mul_div_gamma_add_le {b : ℝ} (hb : 1 ≤ b) :
    ∃ C > 0, ∀ {t : ℝ}, 1 ≤ t →
      ‖Complex.Gamma (Complex.I * t) / Complex.Gamma (b + Complex.I * t)‖ ≤ C * t ^ (-b) := by
  let C : ℝ := Real.exp (Real.log (1 + b) / 2 + Real.pi / 2 + (b - 1) + 4)
  refine ⟨C, Real.exp_pos _, fun {t} ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  let s1 : ℂ := 1 + I * t
  let s2 : ℂ := (b : ℂ) + I * t
  have hs1_re : s1.re = 1 := by simp [s1]
  have hs1_im : s1.im = t := by simp [s1]
  have hs2_re : s2.re = b := by simp [s2]
  have hs2_im : s2.im = t := by simp [s2]
  have hs1_ne : s1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s1] at this
  have hs2_ne : s2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s2] at this; linarith
  have hs1_norm : t ≤ ‖s1‖ := (le_abs_self t).trans (by simpa [hs1_im] using abs_im_le_norm s1)
  have hs2_norm : t ≤ ‖s2‖ := (le_abs_self t).trans (by simpa [hs2_im] using abs_im_le_norm s2)
  have hs1_norm_le : ‖s1‖ ≤ (1 + b) * t := by
    have h := norm_add_le (1 : ℂ) (I * t)
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le] at h; nlinarith
  have hs1_arg_lt := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (by linarith : 0 < s1.re))
  have hs2_arg_lt := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (by linarith : 0 < s2.re))
  have hst1 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s1) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [hs1_arg_lt]) hs1_ne
  have hst2 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s2) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [hs2_arg_lt]) hs2_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst1 hst2
  have hst1_bd : 2 / ‖s1‖ ≤ 2 := div_le_self (by norm_num) (by linarith)
  have hst2_bd : 2 / ‖s2‖ ≤ 2 := div_le_self (by norm_num) (by linarith)
  have hs1_arg_nn : 0 ≤ s1.arg := Complex.arg_nonneg_iff.mpr (by rw [hs1_im]; exact ht0.le)
  have hs1_arg_lb : Real.pi / 2 - s1.arg ≤ Real.pi / (2 * t) := by
    have hsin := Real.mul_le_sin (by linarith [(abs_lt.mp hs1_arg_lt).2] : 0 ≤ Real.pi / 2 - s1.arg)
      (by linarith)
    rw [Real.sin_pi_div_two_sub, Complex.cos_arg hs1_ne, hs1_re] at hsin
    have hle1 : 1 / ‖s1‖ ≤ 1 / t := one_div_le_one_div_of_le ht0 hs1_norm
    calc Real.pi / 2 - s1.arg
        = (Real.pi / 2) * (2 / Real.pi * (Real.pi / 2 - s1.arg)) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * (1 / ‖s1‖) := by gcongr
      _ ≤ (Real.pi / 2) * (1 / t) := by gcongr
      _ = Real.pi / (2 * t) := by ring
  have hs2_arg_ub : s2.arg ≤ Real.pi / 2 := (abs_lt.mp hs2_arg_lt).2.le
  have harg_diff : t * (s2.arg - s1.arg) ≤ Real.pi / 2 :=
    (by gcongr : t * (s2.arg - s1.arg) ≤ t * (Real.pi / 2 - s1.arg)).trans
      ((by gcongr : t * (Real.pi / 2 - s1.arg) ≤ t * (Real.pi / (2 * t))).trans_eq
        (by field_simp [ht0.ne']))
  have hlog_s1 : Real.log ‖s1‖ ≤ Real.log (1 + b) + Real.log t := by
    rw [← Real.log_mul (by linarith) ht0.ne']; exact Real.log_le_log (by linarith) hs1_norm_le
  have hlog_s2 : Real.log t ≤ Real.log ‖s2‖ := Real.log_le_log ht0 hs2_norm
  have hlog_ratio : Real.log ‖Complex.Gamma s1‖ - Real.log ‖Complex.Gamma s2‖ ≤
      (1 - b) * Real.log t + (Real.log (1 + b) / 2 + Real.pi / 2 + (b - 1) + 4) := by
    have h1 := (abs_le.mp hst1).2; have h2 := (abs_le.mp hst2).1
    rw [hs1_re, hs1_im] at h1; rw [hs2_re, hs2_im] at h2
    have hS : (1 - 1 / 2 : ℝ) * Real.log ‖s1‖ - (b - 1 / 2) * Real.log ‖s2‖ ≤
        (1 - b) * Real.log t + Real.log (1 + b) / 2 := by nlinarith
    linarith
  have hGs1_pos : 0 < ‖Complex.Gamma s1‖ := norm_pos_iff.mpr (gamma_ne_zero_of_re_pos (by linarith))
  have hGs2_pos : 0 < ‖Complex.Gamma s2‖ := norm_pos_iff.mpr (gamma_ne_zero_of_re_pos (by linarith))
  have hratio_le : ‖Complex.Gamma s1‖ / ‖Complex.Gamma s2‖ ≤ C * t ^ (1 - b) := by
    rw [← Real.log_div hGs1_pos.ne' hGs2_pos.ne'] at hlog_ratio
    have hexp := Real.exp_le_exp.mpr hlog_ratio
    rw [Real.exp_log (div_pos hGs1_pos hGs2_pos), Real.exp_add] at hexp
    rwa [Real.rpow_def_of_pos ht0, mul_comm (Real.log t) (1 - b), mul_comm C]
  have hit0 : I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne')
  have hrel : Complex.Gamma s1 = (I * t) * Complex.Gamma (I * t) := by
    simpa [s1, add_comm] using Complex.Gamma_add_one (I * t) hit0
  have hnorm_G : ‖Complex.Gamma (I * t) / Complex.Gamma s2‖ =
      t⁻¹ * (‖Complex.Gamma s1‖ / ‖Complex.Gamma s2‖) := by
    rw [norm_div, hrel, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]; field_simp [ht0.ne']
  rw [show (b : ℂ) + I * t = s2 from rfl, hnorm_G]
  exact (by gcongr : _ ≤ t⁻¹ * (C * t ^ (1 - b))).trans_eq
    (by rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add ht0]; congr 2; ring)

private lemma integral_one_sub_exp_tail_bound {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {t : ℝ}, 1 ≤ t →
      (∫ y in (0 : ℝ)..(2 * Real.pi), ‖1 - Complex.exp (y * I)‖ ^ a * Real.exp (-t * y)) ≤
        C * t ^ (-(a + 1)) := by
  obtain ⟨Cπ, hCπ, hπ_exp⟩ := exp_neg_mul_le_rpow_neg Real.pi (a + 1) Real.pi_pos
  refine ⟨Real.Gamma (a + 1) + Real.pi * 2 ^ a * Cπ, by positivity, fun {t} ht ↦ ?_⟩
  have hg : Continuous fun y : ℝ ↦ ‖1 - Complex.exp (y * I)‖ ^ a * Real.exp (-t * y) :=
    ((continuous_const.sub (Complex.continuous_exp.comp (by fun_prop))).norm.rpow_const
      fun _ ↦ Or.inr ha.le).mul (by fun_prop)
  simpa using integral_zero_two_pi_tail_bound hg (b := a) (M₁ := 1) (M₂ := 2 ^ a)
    ha.le zero_le_one (by positivity) (by linarith) (hπ_exp t ht)
    (fun y hy ↦ by
      have hn := norm_one_sub_exp_mul_I_le y; rw [abs_of_nonneg hy.1] at hn
      simpa using mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hn ha.le) (Real.exp_pos _).le)
    (fun y hy ↦ by
      have hn : ‖1 - Complex.exp (y * I)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hn ha.le)
        (Real.exp_le_exp.mpr (by nlinarith [hy.1])) (Real.exp_pos _).le (by positivity))

private lemma exp_rpow_le_two_cosh_rpow {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    Real.exp (c * r) ≤ max 1 ((2 : ℝ) ^ (-c)) * (2 * Real.cosh r) ^ c := by
  have hexp_le : Real.exp r ≤ 2 * Real.cosh r := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)]
  have h2cosh_le : 2 * Real.cosh r ≤ 2 * Real.exp r := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -r ≤ r)]
  rw [mul_comm c r, Real.exp_mul]
  rcases le_total 0 c with hc | hc
  · exact (Real.rpow_le_rpow (Real.exp_pos r).le hexp_le hc).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · calc (Real.exp r) ^ c = (2 : ℝ) ^ (-c) * (2 * Real.exp r) ^ c := by
          rw [Real.mul_rpow zero_le_two (Real.exp_pos r).le, ← mul_assoc,
            ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ max 1 ((2 : ℝ) ^ (-c)) * (2 * Real.cosh r) ^ c := mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_nonpos (by positivity) h2cosh_le hc) (by positivity) (by positivity)

private lemma exp_neg_two_le_half : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
  have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (by norm_num : (1 / 2 : ℝ)⁻¹ ≤ 2 * 2).trans
    ((mul_le_mul hexp1 hexp1 zero_le_two (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf))

private lemma abs_exp_sub_two_cosh_rpow_le {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) :
    |Real.exp (b * r) - (2 * Real.cosh r) ^ b| ≤
      (b * max ((2 : ℝ) ^ (1 - b)) ((3 / 2 : ℝ) ^ (b - 1))) *
        max 1 ((2 : ℝ) ^ (-(b - 2))) * (2 * Real.cosh r) ^ (b - 2) := by
  have hX_eq : 2 * Real.cosh r = Real.exp r * (1 + Real.exp (-2 * r)) := by
    rw [Real.cosh_eq]
    have : Real.exp r * Real.exp (-2 * r) = Real.exp (-r) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hXb : (2 * Real.cosh r) ^ b = Real.exp (b * r) * (1 + Real.exp (-2 * r)) ^ b := by
    rw [hX_eq, Real.mul_rpow (Real.exp_pos r).le (by positivity), ← Real.exp_mul, mul_comm r b]
  have hcpow := abs_one_add_rpow_sub_one_le hb (Real.exp_pos (-2 * r)).le
    ((Real.exp_le_exp.mpr (by linarith)).trans exp_neg_two_le_half)
  have hEr := exp_rpow_le_two_cosh_rpow (by linarith : 0 ≤ r) (b - 2)
  let K : ℝ := b * max ((2 : ℝ) ^ (1 - b)) ((3 / 2 : ℝ) ^ (b - 1))
  calc |Real.exp (b * r) - (2 * Real.cosh r) ^ b|
      = Real.exp (b * r) * |(1 + Real.exp (-2 * r)) ^ b - 1| := by
        rw [hXb, show Real.exp (b * r) - Real.exp (b * r) * (1 + Real.exp (-2 * r)) ^ b =
          -(Real.exp (b * r) * ((1 + Real.exp (-2 * r)) ^ b - 1)) by ring, abs_neg, abs_mul,
          abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (b * r) * (K * Real.exp (-2 * r)) :=
        mul_le_mul_of_nonneg_left hcpow (Real.exp_pos _).le
    _ = K * Real.exp ((b - 2) * r) := by
        rw [show (b - 2) * r = b * r + (-2 * r) by ring, Real.exp_add]; ring
    _ ≤ K * (max 1 ((2 : ℝ) ^ (-(b - 2))) * (2 * Real.cosh r) ^ (b - 2)) :=
        mul_le_mul_of_nonneg_left hEr (by positivity)
    _ = _ := by ring

private lemma norm_exp_I_mul_ofReal (t r : ℝ) : ‖Complex.exp (I * t * r)‖ = 1 := by
  rw [show I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Leading asymptotic on the real spectral axis (with `exp (i t r)`): for `2 ≤ n`,
`h_r(t) = 2 π^((n-1)/2) X^((n-1)/2) Re(Γ(i t) / Γ((n+1)/2 + i t) e^{i t r}) +
O_n(X^((n-5)/2) t^(-(n+1)/2))` uniformly for `r ≥ 1`, `t ≥ 1` (`X = 2 cosh r`). -/
theorem hypBallSelbergTransform_asymp_exp {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {r t : ℝ}, 1 ≤ r → 1 ≤ t →
      ‖hypBallSelbergTransform n r (t : ℂ) -
        ((2 * Real.pi ^ (((n : ℝ) - 1) / 2) * (2 * Real.cosh r) ^ (((n : ℝ) - 1) / 2) *
          (Complex.Gamma (Complex.I * t) / Complex.Gamma (((n : ℝ) + 1) / 2 + Complex.I * t) *
            Complex.exp (Complex.I * t * r)).re : ℝ) : ℂ)‖ ≤
        C * (2 * Real.cosh r) ^ (((n : ℝ) - 5) / 2) * t ^ (-(((n : ℝ) + 1) / 2)) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha_cast : (((n : ℝ) - 1) / 2 : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; ring
  have hc_pos := hypBallTransformConst_pos (by omega : 1 ≤ n)
  have hconst_prod := hypBallTransformConst_mul_two_pow_Gamma hn
  obtain ⟨CG, hCG, hG_bd⟩ := norm_gamma_I_mul_div_gamma_add_le (b := a + 1) (by linarith)
  obtain ⟨CI, hCI, hI_bd⟩ := integral_one_sub_exp_tail_bound ha
  let c0 : ℝ := 1 - Real.exp (-2 * Real.pi)
  have hc0 : 0 < c0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  let KL : ℝ := a * max ((2 : ℝ) ^ (1 - a)) ((3 / 2 : ℝ) ^ (a - 1))
  let C_exp : ℝ := max 1 ((2 : ℝ) ^ (-(a - 2)))
  let C_main : ℝ := 2 * Real.pi ^ a * KL * CG * C_exp
  let C_err : ℝ := 2 * hypBallTransformConst n * (2 : ℝ) ^ (-a) * c0⁻¹ * KL * CI * C_exp
  refine ⟨C_main + C_err, by positivity, fun {r t} hr ht ↦ ?_⟩
  set X : ℝ := 2 * Real.cosh r
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have heq_re : hypBallSelbergTransform n r (t : ℂ) =
      ((2 * (hypBallContourCoeff n r t * Complex.exp (I * t * r)).re : ℝ) : ℂ) := by
    rw [hypBallSelbergTransform_eq_conj_sum hn hr0 ht0,
      show starRingEnd ℂ (hypBallContourCoeff n r t) * Complex.exp (-I * t * r) =
        starRingEnd ℂ (hypBallContourCoeff n r t * Complex.exp (I * t * r)) by
        rw [map_mul, ← Complex.exp_conj]; congr 2; simp [map_mul, Complex.conj_I],
      Complex.add_conj, mul_comm]
  let φ : ℂ := -I / (1 - Real.exp (-2 * Real.pi * t))
  let I0 : ℂ := ∫ y in (0 : ℝ)..(2 * Real.pi),
    (1 - Complex.exp (y * I)) ^ (a : ℂ) * Real.exp (-t * y)
  let IE : ℂ := ∫ y in (0 : ℝ)..(2 * Real.pi),
    (1 - Complex.exp (y * I)) ^ (a : ℂ) *
      ((1 - Complex.exp ((-2 * r : ℂ) - y * I)) ^ (a : ℂ) - 1) * Real.exp (-t * y)
  have h1_cont : Continuous fun y : ℝ ↦ (1 - Complex.exp (y * I)) ^ (a : ℂ) :=
    continuous_iff_continuousAt.mpr fun y ↦ ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (a : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (.inl (by
        have hre := Complex.re_le_norm (Complex.exp (y * I))
        rw [Complex.norm_exp_ofReal_mul_I] at hre; rw [Complex.sub_re, Complex.one_re]; linarith))
        (by simpa using ha)) (by fun_prop)
  have h2_cont : Continuous fun y : ℝ ↦ (1 - Complex.exp ((-2 * r : ℂ) - y * I)) ^ (a : ℂ) :=
    continuous_iff_continuousAt.mpr fun y ↦ ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (a : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (.inl (by
        have hre := Complex.re_le_norm (Complex.exp ((-2 * r : ℂ) - y * I))
        rw [Complex.norm_exp, show ((-2 * r : ℂ) - y * I).re = -2 * r by simp] at hre
        have hexp_le : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [Complex.sub_re, Complex.one_re]; linarith)) (by simpa using ha)) (by fun_prop)
  have hexp_t_cont : Continuous fun y : ℝ ↦ (Real.exp (-t * y) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hI0_int : IntervalIntegrable (fun y : ℝ ↦
      (1 - Complex.exp (y * I)) ^ (a : ℂ) * Real.exp (-t * y)) volume 0 (2 * Real.pi) :=
    (h1_cont.mul hexp_t_cont).intervalIntegrable 0 (2 * Real.pi)
  have hIE_int : IntervalIntegrable (fun y : ℝ ↦
      (1 - Complex.exp (y * I)) ^ (a : ℂ) *
        ((1 - Complex.exp ((-2 * r : ℂ) - y * I)) ^ (a : ℂ) - 1) * Real.exp (-t * y))
      volume 0 (2 * Real.pi) :=
    ((h1_cont.mul (h2_cont.sub continuous_const)).mul hexp_t_cont).intervalIntegrable 0
      (2 * Real.pi)
  have he2r_half := (Real.exp_le_exp.mpr (by linarith : -2 * r ≤ -2)).trans exp_neg_two_le_half
  have hcoeff_eq : hypBallContourCoeff n r t =
      ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) *
        (Complex.Gamma (a + 1) * Complex.Gamma (I * t) / Complex.Gamma (a + 1 + I * t)) +
      ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) * φ * IE := by
    have hint_split : ∫ y in (0 : ℝ)..(2 * Real.pi),
        (Complex.cosh r - Complex.cosh (r + y * I)) ^ (a : ℂ) * Real.exp (-t * y) =
        (((Real.exp r / 2 : ℝ) ^ a : ℝ) : ℂ) * (I0 + IE) := by
      rw [intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_add
        hI0_int hIE_int, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne_2pi : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 2 * Real.pi := by rw [ae_iff]; simp
      filter_upwards [hne_2pi] with y hy2pi hyIoc
      have hy : y ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy2pi⟩
      rw [cosh_sub_cosh_right_factor]
      have h1_re : 0 < (1 - Complex.exp (y * I)).re := by
        have hcos : Real.cos y < 1 := by
          rcases le_or_gt y Real.pi with hyπ | hyπ
          · simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
              ⟨hy.1.le, hyπ⟩ hy.1
          · rw [← Real.cos_two_pi_sub y]
            simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
              ⟨(sub_pos.mpr hy.2).le, by linarith⟩ (sub_pos.mpr hy.2)
        simp [Complex.sub_re, Complex.exp_re]; linarith
      have h2_re : 0 < (1 - Complex.exp ((-2 * r : ℂ) - y * I)).re := by
        have hre := Complex.re_le_norm (Complex.exp ((-2 * r : ℂ) - y * I))
        rw [Complex.norm_exp, show ((-2 * r : ℂ) - y * I).re = -2 * r by simp] at hre
        rw [Complex.sub_re, Complex.one_re]; linarith
      have hne12 : (1 - Complex.exp (y * I)) * (1 - Complex.exp ((-2 * r : ℂ) - y * I)) ≠ 0 :=
        mul_ne_zero (fun h ↦ h1_re.ne' (by rw [h, Complex.zero_re]))
          (fun h ↦ h2_re.ne' (by rw [h, Complex.zero_re]))
      rw [mul_assoc, ofReal_mul_cpow (by positivity) hne12,
        cpow_mul_of_re_pos h1_re h2_re, Complex.ofReal_cpow (by positivity)]; ring
    have her2 : (Real.exp r / 2 : ℝ) ^ a = (2 : ℝ) ^ (-a) * Real.exp (a * r) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos r).le (by positivity),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.exp_mul, mul_comm r a,
        mul_comm]
    have hbeta := integral_one_sub_exp_I_cpow_mul_exp_neg ha.le ht0
    rw [hypBallContourCoeff_def, ha_cast, hint_split, her2]
    dsimp only [φ, I0, IE] at hbeta ⊢
    rw [show (hypBallTransformConst n : ℂ) * (-I / (1 - ↑(Real.exp (-2 * Real.pi * t)))) *
          (↑((2 : ℝ) ^ (-a) * Real.exp (a * r)) * (I0 + IE)) =
        ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) *
            ((-I / (1 - Real.exp (-2 * Real.pi * t))) * I0) +
          ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) *
            (-I / (1 - Real.exp (-2 * Real.pi * t))) * IE by push_cast; ring, hbeta]
  have hGamma_re : Complex.Gamma ((a : ℂ) + 1) = (Real.Gamma (a + 1) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  let Z : ℂ := Complex.Gamma (I * t) / Complex.Gamma (a + 1 + I * t) * Complex.exp (I * t * r)
  have hZ_norm : ‖Z‖ ≤ CG * t ^ (-(a + 1)) := by
    dsimp only [Z]
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact hG_bd ht
  have hX_diff : |Real.exp (a * r) - X ^ a| ≤ KL * C_exp * X ^ (a - 2) :=
    abs_exp_sub_two_cosh_rpow_le ha hr
  have hIE_bd : ‖IE‖ ≤ KL * Real.exp (-2 * r) * (CI * t ^ (-(a + 1))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    have hmaj_int : IntervalIntegrable (fun y : ℝ ↦ (KL * Real.exp (-2 * r)) *
        (‖1 - Complex.exp (y * I)‖ ^ a * Real.exp (-t * y))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (((continuous_const.sub (Complex.continuous_exp.comp
        (by fun_prop))).norm.rpow_const fun _ ↦ Or.inr ha.le).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        0 (2 * Real.pi)
    refine (intervalIntegral.integral_mono_on (by positivity) hIE_int.norm hmaj_int
      fun y _ ↦ ?_).trans ?_
    · have hnorm_e : ‖Complex.exp ((-2 * r : ℂ) - y * I)‖ = Real.exp (-2 * r) := by
        rw [Complex.norm_exp, show ((-2 * r : ℂ) - y * I).re = -2 * r by simp]
      have hmv := norm_one_sub_cpow_sub_one_le ha (hnorm_e.trans_le he2r_half)
      rw [hnorm_e] at hmv
      rw [norm_mul, norm_mul, norm_cpow_ofReal_exponent _ ha, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (by gcongr : _ ≤ ‖1 - Complex.exp (y * I)‖ ^ a * (KL * Real.exp (-2 * r)) *
        Real.exp (-t * y)).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hI_bd ht) (by positivity)
  have hφ_bd : ‖φ‖ ≤ c0⁻¹ := norm_contour_prefactor_le ht
  have hdiff_eq : hypBallSelbergTransform n r (t : ℂ) - ((2 * Real.pi ^ a * X ^ a * Z.re : ℝ) : ℂ) =
      ((2 * Real.pi ^ a * (Real.exp (a * r) - X ^ a) * Z.re : ℝ) : ℂ) +
      ((2 * (((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) *
        φ * IE * Complex.exp (I * t * r)).re : ℝ) : ℂ) := by
    rw [heq_re, hcoeff_eq, add_mul, Complex.add_re, mul_assoc
      ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ)
      (Complex.Gamma (a + 1) * Complex.Gamma (I * t) / Complex.Gamma (a + 1 + I * t))
      (Complex.exp (I * t * r)),
      show Complex.Gamma (a + 1) * Complex.Gamma (I * t) / Complex.Gamma (a + 1 + I * t) *
          Complex.exp (I * t * r) = (Real.Gamma (a + 1) : ℂ) * Z by
        dsimp only [Z]; rw [hGamma_re]; ring,
      ← mul_assoc ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ),
      ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      show hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) * Real.Gamma (a + 1) =
        Real.pi ^ a * Real.exp (a * r) by
        rw [show a + 1 = ((n : ℝ) + 1) / 2 by dsimp only [a]; ring]
        dsimp only [a]; linear_combination Real.exp (((n : ℝ) - 1) / 2 * r) * hconst_prod]
    push_cast; ring
  have hterm1 : ‖((2 * Real.pi ^ a * (Real.exp (a * r) - X ^ a) * Z.re : ℝ) : ℂ)‖ ≤
      C_main * X ^ (a - 2) * t ^ (-(a + 1)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hZre := (Complex.abs_re_le_norm Z).trans hZ_norm
    exact (by gcongr : _ ≤ 2 * Real.pi ^ a * (KL * C_exp * X ^ (a - 2)) *
      (CG * t ^ (-(a + 1)))).trans_eq (by dsimp only [C_main]; ring)
  have hterm2 : ‖((2 * (((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) *
        φ * IE * Complex.exp (I * t * r)).re : ℝ) : ℂ)‖ ≤
      C_err * X ^ (a - 2) * t ^ (-(a + 1)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    have hre_le : |(((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r) : ℝ) : ℂ) *
          φ * IE * Complex.exp (I * t * r)).re| ≤
        (hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r)) * ‖φ‖ * ‖IE‖ * 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by
        rw [norm_mul, norm_mul, norm_mul, norm_exp_I_mul_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)])
    have hEr_bd : Real.exp ((a - 2) * r) ≤ C_exp * X ^ (a - 2) :=
      exp_rpow_le_two_cosh_rpow hr0.le (a - 2)
    have hprod_le : (hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r)) * ‖φ‖ * ‖IE‖ * 1 ≤
        (hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r)) * c0⁻¹ *
          (KL * Real.exp (-2 * r) * (CI * t ^ (-(a + 1)))) * 1 := by gcongr
    refine (mul_le_mul_of_nonneg_left (hre_le.trans hprod_le) zero_le_two).trans ?_
    rw [show 2 * ((hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.exp (a * r)) * c0⁻¹ *
        (KL * Real.exp (-2 * r) * (CI * t ^ (-(a + 1)))) * 1) =
      2 * hypBallTransformConst n * (2 : ℝ) ^ (-a) * c0⁻¹ * KL * CI *
        Real.exp ((a - 2) * r) * t ^ (-(a + 1)) by
      rw [show (a - 2) * r = a * r + (-2 * r) by ring, Real.exp_add]; ring]
    exact (by gcongr : _ ≤ 2 * hypBallTransformConst n * (2 : ℝ) ^ (-a) * c0⁻¹ * KL * CI *
      (C_exp * X ^ (a - 2)) * t ^ (-(a + 1))).trans_eq (by dsimp only [C_err]; ring)
  have hfinal := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  rw [← hdiff_eq] at hfinal
  dsimp only [Z, a, X] at hfinal
  simpa only [show (((n : ℝ) - 1) / 2) - 2 = ((n : ℝ) - 5) / 2 by ring,
    show -((((n : ℝ) - 1) / 2) + 1) = -(((n : ℝ) + 1) / 2) by ring,
    show ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) + 1 = ((n : ℝ) + 1) / 2 by push_cast; ring,
    ← add_mul] using hfinal

/-- Leading asymptotic on the real spectral axis (with `X^{i t} = exp (i t log X)`): for `2 ≤ n`,
`h_r(t) = 2 π^((n-1)/2) X^((n-1)/2) Re(Γ(i t) / Γ((n+1)/2 + i t) X^{i t}) +
O_n(X^((n-5)/2) t^(-(n-1)/2))` uniformly for `r ≥ 1`, `t ≥ 1` (`X = 2 cosh r`). -/
theorem hypBallSelbergTransform_asymp {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {r t : ℝ}, 1 ≤ r → 1 ≤ t →
      ‖hypBallSelbergTransform n r (t : ℂ) -
        ((2 * Real.pi ^ (((n : ℝ) - 1) / 2) * (2 * Real.cosh r) ^ (((n : ℝ) - 1) / 2) *
          (Complex.Gamma (Complex.I * t) / Complex.Gamma (((n : ℝ) + 1) / 2 + Complex.I * t) *
            Complex.exp (Complex.I * t * Real.log (2 * Real.cosh r))).re : ℝ) : ℂ)‖ ≤
        C * (2 * Real.cosh r) ^ (((n : ℝ) - 5) / 2) * t ^ (-(((n : ℝ) - 1) / 2)) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp only [a]; linarith
  obtain ⟨C1, hC1, hexp_bd⟩ := hypBallSelbergTransform_asymp_exp hn
  obtain ⟨CG, hCG, hG_bd⟩ := norm_gamma_I_mul_div_gamma_add_le (b := a + 1) (by linarith)
  refine ⟨C1 + 8 * Real.pi ^ a * CG, by positivity, fun {r t} hr ht ↦ ?_⟩
  set X : ℝ := 2 * Real.cosh r
  have ht0 : 0 < t := by linarith
  have hX_pos : 0 < X := by positivity
  have hX_eq : X = Real.exp r * (1 + Real.exp (-2 * r)) := by
    dsimp only [X]; rw [Real.cosh_eq]
    have : Real.exp r * Real.exp (-2 * r) = Real.exp (-r) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hlog_diff : |Real.log X - r| ≤ 4 * X ^ (-2 : ℝ) := by
    have hlogX : Real.log X = r + Real.log (1 + Real.exp (-2 * r)) := by
      rw [hX_eq, Real.log_mul (Real.exp_pos r).ne' (by positivity), Real.log_exp]
    have hX_le : X ≤ 2 * Real.exp r := by
      dsimp only [X]; rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -r ≤ r)]
    have he2r_le : Real.exp (-2 * r) ≤ 4 * X ^ (-2 : ℝ) := by
      have hX2 : X ^ 2 ≤ 4 * Real.exp (2 * r) :=
        (pow_le_pow_left₀ hX_pos.le hX_le 2).trans_eq (by
          rw [mul_pow, sq (Real.exp r), ← Real.exp_add, show r + r = 2 * r by ring]; norm_num)
      rw [Real.rpow_neg hX_pos.le, Real.rpow_two, show -2 * r = -(2 * r) by ring, Real.exp_neg,
        le_mul_inv_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hX2 (by positivity)).trans_eq
        (by field_simp [(Real.exp_pos (2 * r)).ne'])
    rw [hlogX, add_sub_cancel_left, abs_of_nonneg (Real.log_nonneg
      (by linarith [Real.exp_pos (-2 * r)]))]
    exact (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-2 * r))] :
      Real.log (1 + Real.exp (-2 * r)) ≤ Real.exp (-2 * r)).trans he2r_le
  have hexp_diff : ‖Complex.exp (I * t * r) - Complex.exp (I * t * Real.log X)‖ ≤
      4 * t * X ^ (-2 : ℝ) := by
    rw [show Complex.exp (I * t * r) - Complex.exp (I * t * Real.log X) =
        Complex.exp (I * t * r) * (1 - Complex.exp (((t * (Real.log X - r) : ℝ) : ℂ) * I)) by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
      norm_mul, norm_exp_I_mul_ofReal, one_mul]
    calc _ ≤ |t * (Real.log X - r)| := norm_one_sub_exp_mul_I_le _
      _ = t * |Real.log X - r| := by rw [abs_mul, abs_of_pos ht0]
      _ ≤ t * (4 * X ^ (-2 : ℝ)) := by gcongr
      _ = 4 * t * X ^ (-2 : ℝ) := by ring
  let Q : ℂ := Complex.Gamma (I * t) / Complex.Gamma (((n : ℝ) + 1) / 2 + I * t)
  have hQ_bd : ‖Q‖ ≤ CG * t ^ (-(a + 1)) := by
    dsimp only [Q]
    rw [show (((n : ℝ) + 1) / 2 : ℂ) = ((a + 1 : ℝ) : ℂ) by dsimp only [a]; push_cast; ring]
    exact hG_bd ht
  have hdiff_bd : ‖((2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * r)).re : ℝ) : ℂ) -
      ((2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * Real.log X)).re : ℝ) : ℂ)‖ ≤
      (8 * Real.pi ^ a * CG) * X ^ (a - 2) * t ^ (-a) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * r)).re -
          2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * Real.log X)).re =
        2 * Real.pi ^ a * X ^ a *
          (Q * (Complex.exp (I * t * r) - Complex.exp (I * t * Real.log X))).re by
        simp [mul_sub, Complex.sub_re], abs_mul, abs_of_nonneg (by positivity)]
    have hre_q := (Complex.abs_re_le_norm (Q * (Complex.exp (I * t * r) -
      Complex.exp (I * t * Real.log X)))).trans_eq (norm_mul _ _)
    calc _ ≤ 2 * Real.pi ^ a * X ^ a * ((CG * t ^ (-(a + 1))) * (4 * t * X ^ (-2 : ℝ))) := by
          gcongr; exact hre_q.trans (by gcongr)
      _ = (8 * Real.pi ^ a * CG) * (X ^ a * X ^ (-2 : ℝ)) * (t ^ (-(a + 1)) * t) := by ring
      _ = (8 * Real.pi ^ a * CG) * X ^ (a - 2) * t ^ (-a) := by
          rw [← Real.rpow_add hX_pos, show a + (-2 : ℝ) = a - 2 by ring,
            show t ^ (-(a + 1)) * t = t ^ (-(a + 1)) * t ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add ht0, show -(a + 1) + 1 = -a by ring]
  have ht_rpow : t ^ (-(((n : ℝ) + 1) / 2)) ≤ t ^ (-(((n : ℝ) - 1) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hX_a2 : a - 2 = ((n : ℝ) - 5) / 2 := by dsimp only [a]; ring
  calc ‖hypBallSelbergTransform n r (t : ℂ) -
        ((2 * Real.pi ^ (((n : ℝ) - 1) / 2) * X ^ (((n : ℝ) - 1) / 2) *
          (Q * Complex.exp (I * t * Real.log X)).re : ℝ) : ℂ)‖
      ≤ ‖hypBallSelbergTransform n r (t : ℂ) -
          ((2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * r)).re : ℝ) : ℂ)‖ +
        ‖((2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * r)).re : ℝ) : ℂ) -
          ((2 * Real.pi ^ a * X ^ a * (Q * Complex.exp (I * t * Real.log X)).re : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C1 * X ^ (((n : ℝ) - 5) / 2) * t ^ (-(((n : ℝ) + 1) / 2)) +
          (8 * Real.pi ^ a * CG) * X ^ (a - 2) * t ^ (-a) := add_le_add (hexp_bd hr ht) hdiff_bd
    _ ≤ C1 * X ^ (((n : ℝ) - 5) / 2) * t ^ (-(((n : ℝ) - 1) / 2)) +
          (8 * Real.pi ^ a * CG) * X ^ (((n : ℝ) - 5) / 2) * t ^ (-(((n : ℝ) - 1) / 2)) := by
        rw [hX_a2]; dsimp only [a]; gcongr
    _ = _ := by ring

/-- Leading asymptotic along the imaginary axis `t = i τ` for `2 ≤ n` and `0 < τ ≤ (n - 1) / 2`:
`h_r(i τ) = π^((n-1)/2) Γ(τ) / Γ((n+1)/2 + τ) X^((n-1)/2 + τ) +
O_{n, τ}(X^((n-5)/2 + τ) + X^((n-1)/2))` uniformly for `r ≥ 1` (`X = 2 cosh r`). -/
theorem hypBallSelbergTransform_imag_asymp {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ_le : τ ≤ ((n : ℝ) - 1) / 2) :
    ∃ C > 0, ∀ {r : ℝ}, 1 ≤ r →
      ‖hypBallSelbergTransform n r (Complex.I * τ) -
        ((Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma τ /
          Real.Gamma (((n : ℝ) + 1) / 2 + τ) *
          (2 * Real.cosh r) ^ (((n : ℝ) - 1) / 2 + τ) : ℝ) : ℂ)‖ ≤
        C * ((2 * Real.cosh r) ^ (((n : ℝ) - 5) / 2 + τ) +
          (2 * Real.cosh r) ^ (((n : ℝ) - 1) / 2)) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hc_pos := hypBallTransformConst_pos (by omega : 1 ≤ n)
  let B : ℝ := Real.Gamma τ * Real.Gamma (a + 1) / Real.Gamma (a + 1 + τ)
  have hB_eq : B = (Complex.betaIntegral (τ : ℂ) ((a + 1 : ℝ) : ℂ)).re := by
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (τ : ℂ)) (t := ((a + 1 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; exact hτ0) (by rw [Complex.ofReal_re]; linarith)
    have hGne : Complex.Gamma ((τ : ℂ) + ((a + 1 : ℝ) : ℂ)) ≠ 0 := gamma_ne_zero_of_re_pos
      (by rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; linarith)
    have hbeta_eq : Complex.betaIntegral (τ : ℂ) ((a + 1 : ℝ) : ℂ) =
        Complex.Gamma (τ : ℂ) * Complex.Gamma ((a + 1 : ℝ) : ℂ) /
          Complex.Gamma ((τ : ℂ) + ((a + 1 : ℝ) : ℂ)) :=
      eq_div_of_mul_eq hGne (by rw [mul_comm, ← hG])
    rw [hbeta_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re,
      add_comm τ (a + 1)]
  have hconst_prod := hypBallTransformConst_mul_two_pow_Gamma hn
  let KL : ℝ := a * max ((2 : ℝ) ^ (1 - a)) ((3 / 2 : ℝ) ^ (a - 1))
  let KL2 : ℝ := (a + τ) * max ((2 : ℝ) ^ (1 - (a + τ))) ((3 / 2 : ℝ) ^ ((a + τ) - 1))
  let C_exp_a : ℝ := max 1 ((2 : ℝ) ^ (-a))
  let C_exp_at2 : ℝ := max 1 ((2 : ℝ) ^ (-(a + τ - 2)))
  let C_tau : ℝ := if τ ≤ 1 then 1 else (τ - 1)⁻¹
  have hC_tau : 0 < C_tau := by
    dsimp only [C_tau]; split_ifs with h1
    · exact one_pos
    · exact inv_pos.mpr (sub_pos.mpr (not_le.mp h1))
  let C_total : ℝ := hypBallTransformConst n * τ⁻¹ +
    hypBallTransformConst n * (2 : ℝ) ^ (-a) * τ⁻¹ * C_exp_a +
    hypBallTransformConst n * (2 : ℝ) ^ (-a) * KL * C_tau * max C_exp_a C_exp_at2 +
    Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) * KL2 * C_exp_at2
  refine ⟨C_total, by positivity, fun {r} hr ↦ ?_⟩
  set X : ℝ := 2 * Real.cosh r
  have hr0 : 0 < r := by linarith
  have hX_pos : 0 < X := by positivity
  rw [hypBallSelbergTransform_imag_real, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, show ((n : ℝ) - 1) / 2 = a from rfl,
    show ((n : ℝ) + 1) / 2 + τ = a + 1 + τ by dsimp only [a]; ring,
    show ((n : ℝ) - 5) / 2 + τ = a - 2 + τ by dsimp only [a]; ring]
  have hcont_kern : Continuous fun u : ℝ ↦
      (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u)) :=
    (continuous_cosh_sub_cosh_rpow (by omega) r).mul (by fun_prop)
  have hsplit : ∫ u in (-r)..r, (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u)) =
      (∫ u in (-r)..0, (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))) +
      (∫ u in (0 : ℝ)..r, (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_kern.intervalIntegrable (-r) 0) (hcont_kern.intervalIntegrable 0 r)).symm
  have hcosh_sub_nn : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) r → 0 ≤ Real.cosh r - Real.cosh u :=
    fun {u} hu ↦ sub_nonneg.mpr (by
      rw [Real.cosh_le_cosh, abs_of_nonneg hu.1, abs_of_pos hr0]; exact hu.2)
  have hpos_bd : |∫ u in (0 : ℝ)..r, (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))| ≤
      τ⁻¹ * X ^ a := by
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hr0.le fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (hcosh_sub_nn hu) a) (Real.exp_pos (-(τ * u))).le
    rw [abs_of_nonneg hnn]
    calc _ ≤ ∫ u in (0 : ℝ)..r, X ^ a * Real.exp (-τ * u) := by
          have hmaj : IntervalIntegrable (fun u : ℝ ↦ X ^ a * Real.exp (-τ * u)) volume 0 r :=
            (continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
              0 r
          refine intervalIntegral.integral_mono_on hr0.le (hcont_kern.intervalIntegrable 0 r)
            hmaj fun u hu ↦ ?_
          have hsub_le : Real.cosh r - Real.cosh u ≤ X := by
            dsimp only [X]; linarith [Real.cosh_pos r, Real.cosh_pos u]
          rw [show -τ * u = -(τ * u) by ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hcosh_sub_nn hu) hsub_le ha.le) (Real.exp_pos _).le
      _ = X ^ a * ((1 - Real.exp (-τ * r)) / τ) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_eq hτ0.ne' r]
      _ ≤ X ^ a * τ⁻¹ := by
          gcongr; rw [div_le_iff₀ hτ0]
          linarith [Real.exp_pos (-τ * r), inv_mul_cancel₀ hτ0.ne']
      _ = τ⁻¹ * X ^ a := by ring
  have hneg_sub : ∫ u in (-r)..0, (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u)) =
      (2 : ℝ) ^ (-a) * Real.exp ((a + τ) * r) *
        ∫ v in (0 : ℝ)..r, (1 - Real.exp (-v)) ^ a * (1 - Real.exp (-2 * r + v)) ^ a *
          Real.exp (-τ * v) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))) r (a := 0) (b := r)
    simp only [zero_sub, sub_self] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hr0.le] at hv
    have hfac : Real.cosh r - Real.cosh (v - r) =
        (Real.exp r / 2) * (1 - Real.exp (-v)) * (1 - Real.exp (-2 * r + v)) := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (v - r) = Real.exp r * Real.exp (-2 * r + v) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(v - r)) = Real.exp r * Real.exp (-v) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-r) = Real.exp r * Real.exp (-2 * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (-v) * Real.exp (-2 * r + v) = Real.exp (-2 * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, h3]; linear_combination -((Real.exp r / 2) * h4)
    have h1_nn : 0 ≤ 1 - Real.exp (-v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.1]))
    have h2_nn : 0 ≤ 1 - Real.exp (-2 * r + v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.2]))
    rw [hfac, Real.mul_rpow (by positivity) h2_nn, Real.mul_rpow (by positivity) h1_nn,
      div_eq_mul_inv, Real.mul_rpow (Real.exp_pos r).le (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.exp_mul, mul_comm r a,
      show -(τ * (v - r)) = τ * r + (-τ * v) by ring, Real.exp_add (τ * r) (-τ * v),
      show (a + τ) * r = a * r + τ * r by ring, Real.exp_add (a * r) (τ * r)]
    ring
  let J0 : ℝ := ∫ v in (0 : ℝ)..r, (1 - Real.exp (-v)) ^ a * Real.exp (-τ * v)
  let JE : ℝ := ∫ v in (0 : ℝ)..r, (1 - Real.exp (-v)) ^ a *
    ((1 - Real.exp (-2 * r + v)) ^ a - 1) * Real.exp (-τ * v)
  have hJ0_int : IntervalIntegrable (fun v : ℝ ↦ (1 - Real.exp (-v)) ^ a * Real.exp (-τ * v))
      volume 0 r :=
    ((Continuous.rpow_const (by fun_prop : Continuous fun v : ℝ ↦ 1 - Real.exp (-v))
      fun _ ↦ Or.inr ha.le).mul
      (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-τ * v))).intervalIntegrable 0 r
  have hJE_int : IntervalIntegrable (fun v : ℝ ↦ (1 - Real.exp (-v)) ^ a *
      ((1 - Real.exp (-2 * r + v)) ^ a - 1) * Real.exp (-τ * v)) volume 0 r :=
    (((Continuous.rpow_const (by fun_prop : Continuous fun v : ℝ ↦ 1 - Real.exp (-v))
      fun _ ↦ Or.inr ha.le).mul
      ((Continuous.rpow_const (by fun_prop : Continuous fun v : ℝ ↦ 1 - Real.exp (-2 * r + v))
        fun _ ↦ Or.inr ha.le).sub continuous_const)).mul
      (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-τ * v))).intervalIntegrable 0 r
  have hneg_split : ∫ v in (0 : ℝ)..r, (1 - Real.exp (-v)) ^ a *
      (1 - Real.exp (-2 * r + v)) ^ a * Real.exp (-τ * v) = J0 + JE := by
    rw [← intervalIntegral.integral_add hJ0_int hJE_int]
    exact intervalIntegral.integral_congr fun v _ ↦ by ring
  have hJ0_sub : |J0 - B| ≤ τ⁻¹ * Real.exp (-τ * r) := by
    let fb : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((τ : ℂ) - 1) * (1 - (x : ℂ)) ^ (((a + 1 : ℝ) : ℂ) - 1)
    have hfb_int : IntervalIntegrable fb volume 0 1 :=
      Complex.betaIntegral_convergent (by rw [Complex.ofReal_re]; exact hτ0)
        (by rw [Complex.ofReal_re]; linarith)
    have hfb_re_val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (fb x).re = x ^ (τ - 1) * (1 - x) ^ a := by
      intro x hx0 hx1; dsimp only [fb]
      rw [show (τ : ℂ) - 1 = ((τ - 1 : ℝ) : ℂ) by push_cast; ring,
        show ((a + 1 : ℝ) : ℂ) - 1 = (a : ℂ) by push_cast; ring,
        show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow (sub_nonneg.mpr hx1),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hJ0_beta : J0 = ∫ x in (Real.exp (-r))..1, x ^ (τ - 1) * (1 - x) ^ a := by
      have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (a := 0) (b := r)
        (g := fun x : ℝ ↦ x ^ (τ - 1) * (1 - x) ^ a) (f := fun v ↦ Real.exp (-v))
        (f' := fun v ↦ -Real.exp (-v)) (by fun_prop)
        (fun v _ ↦ (hasDerivAt_neg v).exp.congr_deriv (by ring))
        (fun v _ ↦ neg_nonpos.mpr (Real.exp_pos _).le)
      rw [neg_zero, Real.exp_zero, intervalIntegral.integral_symm (Real.exp (-r)) 1
        (μ := volume) (f := fun x : ℝ ↦ x ^ (τ - 1) * (1 - x) ^ a)] at hsub
      have hsub' : ∫ v in (0 : ℝ)..r, Real.exp (-v) * ((Real.exp (-v)) ^ (τ - 1) *
          (1 - Real.exp (-v)) ^ a) = ∫ x in (Real.exp (-r))..1, x ^ (τ - 1) * (1 - x) ^ a := by
        have hneg_eq : ∫ x in (Real.exp (-r))..1, x ^ (τ - 1) * (1 - x) ^ a =
            -(∫ x in (0 : ℝ)..r, -Real.exp (-x) • ((fun x ↦ x ^ (τ - 1) * (1 - x) ^ a) ∘
              fun v ↦ Real.exp (-v)) x) := by linear_combination hsub
        rw [hneg_eq, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun v _ ↦ by simp [smul_eq_mul]
      rw [← hsub']
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hexp_pow : Real.exp (-v) * (Real.exp (-v)) ^ (τ - 1) = Real.exp (-τ * v) := by
        rw [← Real.rpow_one_add' (Real.exp_pos _).le (by linarith : 1 + (τ - 1) ≠ 0),
          show 1 + (τ - 1) = τ by ring, ← Real.exp_mul]; congr 1; ring
      rw [← hexp_pow]; ring
    have her_mem : Real.exp (-r) ∈ [[(0 : ℝ), 1]] :=
      Set.mem_uIcc.mpr (.inl ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩)
    have hfb_left := hfb_int.mono_set (uIcc_subset_uIcc left_mem_uIcc her_mem)
    have hfb_right := hfb_int.mono_set (uIcc_subset_uIcc her_mem right_mem_uIcc)
    have hB_re : B = (∫ x in (0 : ℝ)..(Real.exp (-r)), (fb x).re) +
        (∫ x in (Real.exp (-r))..1, (fb x).re) := by
      rw [hB_eq, Complex.betaIntegral,
        (intervalIntegral.integral_add_adjacent_intervals hfb_left hfb_right).symm, Complex.add_re]
      exact congrArg₂ (· + ·) (Complex.reCLM.intervalIntegral_comp_comm hfb_left).symm
        (Complex.reCLM.intervalIntegral_comp_comm hfb_right).symm
    have hfb_eq_Ioc : ∫ x in (Real.exp (-r))..1, (fb x).re =
        ∫ x in (Real.exp (-r))..1, x ^ (τ - 1) * (1 - x) ^ a := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (Real.exp_le_one_iff.mpr (by linarith))] at hx
      exact hfb_re_val x ((Real.exp_pos (-r)).le.trans hx.1) hx.2
    rw [hB_re, hfb_eq_Ioc, ← hJ0_beta,
      show J0 - ((∫ x in (0 : ℝ)..(Real.exp (-r)), (fb x).re) + J0) =
        -(∫ x in (0 : ℝ)..(Real.exp (-r)), (fb x).re) by ring, abs_neg]
    have hrem_nn : 0 ≤ ∫ x in (0 : ℝ)..(Real.exp (-r)), (fb x).re := by
      rw [intervalIntegral.integral_of_le (Real.exp_pos _).le]; refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx1 : x ≤ 1 := hx.2.trans (Real.exp_le_one_iff.mpr (by linarith))
      rw [hfb_re_val x hx.1.le hx1]
      exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx1) _)
    rw [abs_of_nonneg hrem_nn]
    calc ∫ x in (0 : ℝ)..(Real.exp (-r)), (fb x).re
        ≤ ∫ x in (0 : ℝ)..(Real.exp (-r)), x ^ (τ - 1) := by
          refine intervalIntegral.integral_mono_on (Real.exp_pos _).le
            ⟨Complex.reCLM.integrable_comp hfb_left.1, Complex.reCLM.integrable_comp hfb_left.2⟩
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun x hx ↦ ?_
          have hx1 : x ≤ 1 := hx.2.trans (Real.exp_le_one_iff.mpr (by linarith))
          rw [hfb_re_val x hx.1 hx1]
          simpa using mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (sub_nonneg.mpr hx1) (by linarith [hx.1]) ha.le)
            (Real.rpow_nonneg hx.1 _)
      _ = (Real.exp (-r)) ^ τ / τ := by
          rw [integral_rpow (Or.inl (by linarith)), show τ - 1 + 1 = τ by ring,
            Real.zero_rpow hτ0.ne', sub_zero]
      _ = τ⁻¹ * Real.exp (-τ * r) := by
          rw [← Real.exp_mul, div_eq_mul_inv, mul_comm]; congr 2; ring
  have hEa : Real.exp (a * r) ≤ C_exp_a * X ^ a := exp_rpow_le_two_cosh_rpow hr0.le a
  have hEat2 : Real.exp ((a + τ - 2) * r) ≤ C_exp_at2 * X ^ (a - 2 + τ) := by
    have h := exp_rpow_le_two_cosh_rpow hr0.le (a + τ - 2)
    have hX_pow : (2 * Real.cosh r) ^ (a + τ - 2) = X ^ (a - 2 + τ) := by
      dsimp only [X]; rw [show a + τ - 2 = a - 2 + τ by ring]
    rwa [hX_pow] at h
  have hJE_bd : Real.exp ((a + τ) * r) * |JE| ≤
      KL * C_tau * max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a) := by
    have her_half : Real.exp (-r) ≤ 1 / 2 := by
      refine (Real.exp_le_exp.mpr (by linarith : -r ≤ -1)).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hJE_abs : |JE| ≤ KL * Real.exp (-2 * r) * ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hr0.le).trans ?_
      have h_int_rhs : IntervalIntegrable
          (fun v : ℝ ↦ (KL * Real.exp (-2 * r)) * Real.exp ((1 - τ) * v)) volume 0 r :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 r
      refine (intervalIntegral.integral_mono_on hr0.le hJE_int.abs h_int_rhs fun v hv ↦ ?_).trans
        (le_of_eq (intervalIntegral.integral_const_mul _ _))
      have h1v_le : (1 - Real.exp (-v)) ^ a ≤ 1 := Real.rpow_le_one
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.1])))
        (by linarith [Real.exp_pos (-v)]) ha.le
      have h2v_nn : 0 ≤ 1 - Real.exp (-2 * r + v) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.2]))
      have hw : ‖(Real.exp (-2 * r + v) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (Real.exp_le_exp.mpr (by linarith [hv.2])).trans her_half
      have hmv := norm_one_sub_cpow_sub_one_le ha hw
      have hsub_c : ((1 - (Real.exp (-2 * r + v) : ℂ)) ^ (a : ℂ) - 1) =
          (((1 - Real.exp (-2 * r + v)) ^ a - 1 : ℝ) : ℂ) := by
        rw [show (1 : ℂ) - (Real.exp (-2 * r + v) : ℂ) = ((1 - Real.exp (-2 * r + v) : ℝ) : ℂ)
          by push_cast; ring, ← Complex.ofReal_cpow h2v_nn, Complex.ofReal_sub, Complex.ofReal_one]
      rw [hsub_c, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at hmv
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.1]))) _),
        abs_of_pos (Real.exp_pos _)]
      calc _ ≤ 1 * (KL * Real.exp (-2 * r + v)) * Real.exp (-τ * v) := by gcongr
        _ = (KL * Real.exp (-2 * r)) * Real.exp ((1 - τ) * v) := by
            rw [one_mul, Real.exp_add (-2 * r) v,
              show (1 - τ) * v = v + (-τ * v) by ring, Real.exp_add v (-τ * v)]
            ring
    have hX_sum_a : C_exp_a * X ^ a ≤ max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a) :=
      mul_le_mul (le_max_left C_exp_a C_exp_at2)
        (le_add_of_nonneg_left (Real.rpow_pos_of_pos hX_pos _).le)
        (Real.rpow_pos_of_pos hX_pos _).le (by positivity)
    have hX_sum_at2 : C_exp_at2 * X ^ (a - 2 + τ) ≤
        max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a) :=
      mul_le_mul (le_max_right C_exp_a C_exp_at2)
        (le_add_of_nonneg_right (Real.rpow_pos_of_pos hX_pos _).le)
        (Real.rpow_pos_of_pos hX_pos _).le (by positivity)
    have hmain_exp : Real.exp ((a + τ - 2) * r) * ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v) ≤
        C_tau * max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a) := by
      dsimp only [C_tau]; split_ifs with h1
      · have hint : ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v) ≤ r * Real.exp ((1 - τ) * r) := by
          have hm := intervalIntegral.integral_mono_on hr0.le
            (Continuous.intervalIntegrable (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)) 0 r)
            (intervalIntegrable_const (μ := (volume : Measure ℝ))) fun v hv ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr h1))
          simpa [smul_eq_mul] using hm
        have hr_exp : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
        calc Real.exp ((a + τ - 2) * r) * ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v)
            ≤ Real.exp ((a + τ - 2) * r) * (Real.exp r * Real.exp ((1 - τ) * r)) :=
              mul_le_mul_of_nonneg_left (hint.trans (by gcongr)) (Real.exp_pos _).le
          _ = Real.exp (a * r) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 * max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a) := by
              rw [one_mul]; exact hEa.trans hX_sum_a
      · have hgt : 0 < τ - 1 := sub_pos.mpr (not_le.mp h1)
        have hint : ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v) ≤ (τ - 1)⁻¹ := by
          rw [show (fun v : ℝ ↦ Real.exp ((1 - τ) * v)) = fun v ↦ Real.exp (-(τ - 1) * v) by
            funext v; congr 1; ring, integral_exp_neg_mul_eq hgt.ne' r, div_le_iff₀ hgt]
          linarith [Real.exp_pos (-(τ - 1) * r), inv_mul_cancel₀ hgt.ne']
        calc _ ≤ Real.exp ((a + τ - 2) * r) * (τ - 1)⁻¹ := by gcongr
          _ ≤ (C_exp_at2 * X ^ (a - 2 + τ)) * (τ - 1)⁻¹ := by gcongr
          _ = (τ - 1)⁻¹ * (C_exp_at2 * X ^ (a - 2 + τ)) := by ring
          _ ≤ (τ - 1)⁻¹ * (max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a)) :=
              mul_le_mul_of_nonneg_left hX_sum_at2 (inv_pos.mpr hgt).le
          _ = _ := by ring
    calc Real.exp ((a + τ) * r) * |JE|
        ≤ Real.exp ((a + τ) * r) * (KL * Real.exp (-2 * r) *
            ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v)) := by gcongr
      _ = KL * (Real.exp ((a + τ - 2) * r) * ∫ v in (0 : ℝ)..r, Real.exp ((1 - τ) * v)) := by
          rw [show (a + τ - 2) * r = (a + τ) * r + (-2 * r) by ring, Real.exp_add]; ring
      _ ≤ KL * (C_tau * max C_exp_a C_exp_at2 * (X ^ (a - 2 + τ) + X ^ a)) := by gcongr
      _ = _ := by ring
  have hX_at_diff : |Real.exp ((a + τ) * r) - X ^ (a + τ)| ≤
      KL2 * C_exp_at2 * X ^ (a - 2 + τ) := by
    have h := abs_exp_sub_two_cosh_rpow_le (b := a + τ) (r := r) (by linarith) hr
    rwa [show a + τ - 2 = a - 2 + τ by ring,
      show -((a - 2 + τ)) = -(a + τ - 2) by ring] at h
  have hmain_coeff : hypBallTransformConst n * (2 : ℝ) ^ (-a) * B =
      Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) := by
    dsimp only [B]
    have hc' : hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.Gamma (a + 1) = Real.pi ^ a := by
      rw [show a + 1 = ((n : ℝ) + 1) / 2 by dsimp only [a]; ring]; exact hconst_prod
    rw [show hypBallTransformConst n * (2 : ℝ) ^ (-a) *
        (Real.Gamma τ * Real.Gamma (a + 1) / Real.Gamma (a + 1 + τ)) =
        (hypBallTransformConst n * (2 : ℝ) ^ (-a) * Real.Gamma (a + 1)) * Real.Gamma τ /
          Real.Gamma (a + 1 + τ) by ring, hc']
  have hB_split : (hypBallTransformConst n * ∫ u in (-r)..r,
        (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))) -
      Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) * X ^ (a + τ) =
      (hypBallTransformConst n * ∫ u in (0 : ℝ)..r,
          (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))) +
        hypBallTransformConst n * (2 : ℝ) ^ (-a) * (Real.exp ((a + τ) * r) * (J0 - B)) +
        hypBallTransformConst n * (2 : ℝ) ^ (-a) * (Real.exp ((a + τ) * r) * JE) +
        Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) *
          (Real.exp ((a + τ) * r) - X ^ (a + τ)) := by
    rw [hsplit, hneg_sub, hneg_split, ← hmain_coeff]; ring
  rw [hB_split]
  have hGamma_nn : 0 ≤ Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le a) (Real.Gamma_pos_of_pos hτ0).le)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have h1 : |hypBallTransformConst n * ∫ u in (0 : ℝ)..r,
      (Real.cosh r - Real.cosh u) ^ a * Real.exp (-(τ * u))| ≤
      (hypBallTransformConst n * τ⁻¹) * X ^ a := by
    rw [abs_mul, abs_of_pos hc_pos]
    exact (mul_le_mul_of_nonneg_left hpos_bd hc_pos.le).trans_eq (by ring)
  have h2 : |hypBallTransformConst n * (2 : ℝ) ^ (-a) * (Real.exp ((a + τ) * r) * (J0 - B))| ≤
      (hypBallTransformConst n * (2 : ℝ) ^ (-a) * τ⁻¹ * C_exp_a) * X ^ a := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ hypBallTransformConst n * (2 : ℝ) ^ (-a)),
      abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ hypBallTransformConst n * (2 : ℝ) ^ (-a) *
            (Real.exp ((a + τ) * r) * (τ⁻¹ * Real.exp (-τ * r))) := by gcongr
      _ = hypBallTransformConst n * (2 : ℝ) ^ (-a) * τ⁻¹ * Real.exp (a * r) := by
          rw [show a * r = (a + τ) * r + (-τ * r) by ring, Real.exp_add]; ring
      _ ≤ hypBallTransformConst n * (2 : ℝ) ^ (-a) * τ⁻¹ * (C_exp_a * X ^ a) := by gcongr
      _ = _ := by ring
  have h3 : |hypBallTransformConst n * (2 : ℝ) ^ (-a) * (Real.exp ((a + τ) * r) * JE)| ≤
      (hypBallTransformConst n * (2 : ℝ) ^ (-a) * KL * C_tau * max C_exp_a C_exp_at2) *
        (X ^ (a - 2 + τ) + X ^ a) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ hypBallTransformConst n * (2 : ℝ) ^ (-a)),
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hJE_bd (by positivity)).trans_eq (by ring)
  have h4 : |Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) *
      (Real.exp ((a + τ) * r) - X ^ (a + τ))| ≤
      (Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) * KL2 * C_exp_at2) *
        X ^ (a - 2 + τ) := by
    rw [abs_mul, abs_of_nonneg hGamma_nn]
    exact (mul_le_mul_of_nonneg_left hX_at_diff hGamma_nn).trans_eq (by ring)
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
  have hXa_le : X ^ (a - 2 + τ) ≤ X ^ (a - 2 + τ) + X ^ a :=
    le_add_of_nonneg_right (Real.rpow_pos_of_pos hX_pos _).le
  have hXb_le : X ^ a ≤ X ^ (a - 2 + τ) + X ^ a :=
    le_add_of_nonneg_left (Real.rpow_pos_of_pos hX_pos _).le
  refine htri.trans ?_
  calc _ ≤ (hypBallTransformConst n * τ⁻¹) * (X ^ (a - 2 + τ) + X ^ a) +
        (hypBallTransformConst n * (2 : ℝ) ^ (-a) * τ⁻¹ * C_exp_a) *
          (X ^ (a - 2 + τ) + X ^ a) +
        (hypBallTransformConst n * (2 : ℝ) ^ (-a) * KL * C_tau * max C_exp_a C_exp_at2) *
          (X ^ (a - 2 + τ) + X ^ a) +
        (Real.pi ^ a * Real.Gamma τ / Real.Gamma (a + 1 + τ) * KL2 * C_exp_at2) *
          (X ^ (a - 2 + τ) + X ^ a) := by
        gcongr
    _ = C_total * (X ^ (a - 2 + τ) + X ^ a) := by dsimp only [C_total]; ring

end Asymptotics

section Witnesses

/-- Concrete `n = 3` evaluation of the real-axis leading asymptotic term from
`PaperLib.HyperbolicLattice.hypBallSelbergTransform_asymp_exp`: for `t ≠ 0`, the main term
evaluates to `4 π cosh r (sin (t r) - t cos (t r)) / (t (1 + t ^ 2))`, matching the `e^r` leading
part of `PaperLib.HyperbolicLattice.hypBallSelbergTransform_three`. -/
theorem hypBallSelbergTransform_asymp_exp_three_lead (r : ℝ) {t : ℝ} (ht : t ≠ 0) :
    2 * Real.pi ^ ((((3 : ℕ) : ℝ) - 1) / 2) *
        (2 * Real.cosh r) ^ ((((3 : ℕ) : ℝ) - 1) / 2) *
        (Complex.Gamma (Complex.I * t) /
          Complex.Gamma ((((3 : ℕ) : ℝ) + 1) / 2 + Complex.I * t) *
          Complex.exp (Complex.I * t * r)).re =
      4 * Real.pi * Real.cosh r * (Real.sin (t * r) - t * Real.cos (t * r)) /
        (t * (1 + t ^ 2)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hit : Complex.I * t ≠ 0 := mul_ne_zero Complex.I_ne_zero htC
  have h1it : (1 : ℂ) + Complex.I * t ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hG0 : Complex.Gamma (Complex.I * t) ≠ 0 := gamma_ne_zero_of_im_ne_zero (by simp [ht])
  have hG2 : Complex.Gamma (2 + Complex.I * t) =
      (1 + Complex.I * t) * (Complex.I * t) * Complex.Gamma (Complex.I * t) := by
    rw [show (2 : ℂ) + Complex.I * t = (1 + Complex.I * t) + 1 by ring,
      Complex.Gamma_add_one _ h1it, show (1 : ℂ) + Complex.I * t = Complex.I * t + 1 by ring,
      Complex.Gamma_add_one _ hit]; ring
  have hdenR : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hdenC : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hdenR
  have hratio : Complex.Gamma (Complex.I * t) / Complex.Gamma (2 + Complex.I * t) =
      (((-1 / (1 + t ^ 2) : ℝ) : ℂ)) + (((-1 / (t * (1 + t ^ 2)) : ℝ) : ℂ)) * Complex.I := by
    rw [hG2, div_mul_cancel_right₀ hG0, inv_eq_one_div, div_eq_iff (mul_ne_zero h1it hit)]
    push_cast; field_simp [hdenC, htC]; ring_nf
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  have hexp_eu : Complex.exp (Complex.I * t * r) =
      (Real.cos (t * r) : ℂ) + (Real.sin (t * r) : ℂ) * Complex.I := by
    rw [show Complex.I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre : (Complex.Gamma (Complex.I * t) / Complex.Gamma (2 + Complex.I * t) *
        Complex.exp (Complex.I * t * r)).re =
      (Real.sin (t * r) - t * Real.cos (t * r)) / (t * (1 + t ^ 2)) := by
    rw [hratio, hexp_eu]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    field_simp [ht, hdenR]; ring
  rw [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    show ((((3 : ℕ) : ℝ) + 1) / 2 : ℂ) = 2 by norm_num, Real.rpow_one, Real.rpow_one, hre]
  ring

/-- Concrete `n = 3`, `τ = 1` evaluation of the imaginary-axis leading asymptotic from
`PaperLib.HyperbolicLattice.hypBallSelbergTransform_imag_asymp`: the leading term evaluates to
`(π / 2) * (2 cosh r) ^ 2`, and the exact remainder `h_{3, r}(i) - (π / 2) * (2 cosh r) ^ 2`
equals `-2 π (r + e^{-r} cosh r)`, exhibiting the `O(X^0 + X^1)` secondary structure. -/
theorem hypBallSelbergTransform_imag_asymp_three_one (r : ℝ) :
    Real.pi ^ ((((3 : ℕ) : ℝ) - 1) / 2) * Real.Gamma 1 /
        Real.Gamma ((((3 : ℕ) : ℝ) + 1) / 2 + 1) *
        (2 * Real.cosh r) ^ ((((3 : ℕ) : ℝ) - 1) / 2 + 1) =
      Real.pi / 2 * (2 * Real.cosh r) ^ 2 ∧
      hypBallSelbergTransform 3 r Complex.I -
          ((Real.pi / 2 * (2 * Real.cosh r) ^ 2 : ℝ) : ℂ) =
        ((-2 * Real.pi * (r + Real.exp (-r) * Real.cosh r) : ℝ) : ℂ) := by
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [show (((3 : ℕ) : ℝ) - 1) / 2 + 1 = (2 : ℝ) by norm_num,
      show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
      show (((3 : ℕ) : ℝ) + 1) / 2 + 1 = 3 by norm_num,
      Real.rpow_one, Real.rpow_two, Real.Gamma_one, hG3]; ring
  · rw [hypBallSelbergTransform_three_I, ← Complex.ofReal_sub]; congr 1
    rw [Real.sinh_eq, Real.cosh_eq]
    have : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith

end Witnesses

end PaperLib.HyperbolicLattice
