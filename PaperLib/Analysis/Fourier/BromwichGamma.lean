module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma

/-!
# Bromwich Vertical-Line Integral for Complex Powers and the Gamma Function

This module establishes the classical Bromwich (vertical-line inverse Laplace) integral identity
for complex power functions: for $a > 0$, $x > 0$, and $s \in \mathbb{C}$ with
$\mathrm{Re}\, s > 1$,
$$
  \frac{1}{2\pi} \int_{-\infty}^{+\infty} (a + i y)^{-s} e^{(a + i y) x} \, dy
  = \frac{x^{s - 1}}{\Gamma(s)},
$$
together with the symmetric principal-value extension to all $\mathrm{Re}\, s > 0$:
$$
  \lim_{T \to +\infty} \frac{1}{2\pi} \int_{-T}^T (a + i y)^{-s} e^{(a + i y) x} \, dy
  = \frac{x^{s - 1}}{\Gamma(s)}.
$$

## Proof overview

1. By analytic continuation in $s \in \{w \in \mathbb{C} : \mathrm{Re}\, w > 0\}$ from
   `Complex.integral_exp_neg_mul_rpow_eq`, the complex Mellin–Laplace identity
   $\int_0^\infty e^{-z t} t^{s - 1} \, dt = z^{-s} \Gamma(s)$ holds for all
   $\mathrm{Re}\, z > 0$ and $\mathrm{Re}\, s > 0$.
2. For $a > 0$ and $\mathrm{Re}\, s > 1$, the truncated power-exponential kernel
   $g_s(t) = \mathbf{1}_{(0, \infty)}(t) \, t^{s - 1} e^{-a t}$ belongs to $L^1(\mathbb{R})$, is
   continuous at $1$, and has integrable Fourier transform
   $(\mathcal{F} g_s)(\xi) = (a + 2\pi i \xi)^{-s} \Gamma(s)$.
3. Fourier inversion (`MeasureTheory.Integrable.fourierInv_fourier_eq`) at $t = 1$ and the
   linear substitution $y = 2\pi \xi$ yield the $x = 1$ identity; scaling $y \mapsto x y$ gives
   all $x > 0$ for $\mathrm{Re}\, s > 1$, and integration by parts extends the symmetric
   principal-value limit to $\mathrm{Re}\, s > 0$.
-/

open MeasureTheory Set Filter Asymptotics
open scoped FourierTransform Real Topology

public section

namespace Complex

private noncomputable def bromwichKernel (a : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then Complex.exp (-(a : ℂ) * (t : ℂ)) * ((t : ℂ) ^ (s - 1)) else 0

private lemma re_add_mul_I_pos {a : ℝ} (ha : 0 < a) (y : ℝ) :
    0 < ((a : ℂ) + (y : ℂ) * I).re := by
  simp [ha]

private lemma add_mul_I_mem_slitPlane {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (a : ℂ) + (y : ℂ) * I ∈ slitPlane :=
  Or.inl (re_add_mul_I_pos ha y)

private lemma continuous_add_mul_I_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    Continuous (fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ w) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.cpow
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) y)
    continuousAt_const (Or.inl (re_add_mul_I_pos ha y))

private lemma norm_add_mul_I_cpow_neg {a : ℝ} (ha : 0 < a) (s : ℂ) (y : ℝ) :
    ‖((a : ℂ) + (y : ℂ) * I) ^ (-s)‖ ≤
      Real.exp (Real.pi * |s.im| / 2) * (a ^ 2 + y ^ 2) ^ (-s.re / 2) := by
  have hz : (a : ℂ) + (y : ℂ) * I ≠ 0 := slitPlane_ne_zero (add_mul_I_mem_slitPlane ha y)
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre_log : (Complex.log ((a : ℂ) + (y : ℂ) * I) * -s).re =
      -s.re * Real.log ‖(a : ℂ) + (y : ℂ) * I‖ +
        s.im * ((a : ℂ) + (y : ℂ) * I).arg := by
    simp [Complex.log_re, Complex.log_im]
    ring
  rw [hre_log, Real.exp_add]
  have hnorm_sq : ‖(a : ℂ) + (y : ℂ) * I‖ ^ 2 = a ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, normSq_add_mul_I]
  have hnorm_pos : 0 < ‖(a : ℂ) + (y : ℂ) * I‖ := norm_pos_iff.mpr hz
  have hpow : Real.exp (-s.re * Real.log ‖(a : ℂ) + (y : ℂ) * I‖) =
      (a ^ 2 + y ^ 2) ^ (-s.re / 2) := by
    rw [mul_comm (-s.re), ← Real.rpow_def_of_pos hnorm_pos, ← hnorm_sq,
      ← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le]
    ring_nf
  have harg : |((a : ℂ) + (y : ℂ) * I).arg| ≤ Real.pi / 2 :=
    abs_arg_le_pi_div_two_iff.mpr (re_add_mul_I_pos ha y).le
  have him : s.im * ((a : ℂ) + (y : ℂ) * I).arg ≤ Real.pi * |s.im| / 2 := by
    calc
      s.im * ((a : ℂ) + (y : ℂ) * I).arg
          ≤ |s.im * ((a : ℂ) + (y : ℂ) * I).arg| := le_abs_self _
      _ = |s.im| * |((a : ℂ) + (y : ℂ) * I).arg| := abs_mul _ _
      _ ≤ |s.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
      _ = Real.pi * |s.im| / 2 := by ring
  rw [hpow, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr him)
    (Real.rpow_nonneg (by positivity) _)

private lemma integrable_rpow_add_sq {a r : ℝ} (ha : 0 < a) (hr : 1 < r) :
    Integrable (fun y : ℝ ↦ (a ^ 2 + y ^ 2) ^ (-r / 2)) := by
  have h1 : Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-r / 2)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := r) (by simpa using hr)
    simpa [Real.norm_eq_abs, sq_abs, neg_div] using h
  have h2 : Integrable (fun y : ℝ ↦ a ^ (-r) * (1 + (y / a) ^ 2) ^ (-r / 2)) :=
    (h1.comp_div ha.ne').const_mul (a ^ (-r))
  refine h2.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hbase : a ^ 2 + y ^ 2 = a ^ 2 * (1 + (y / a) ^ 2) := by
    field_simp [ha.ne']
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  calc
    a ^ (-r) = a ^ ((2 : ℝ) * (-r / 2)) := by ring_nf
    _ = (a ^ (2 : ℝ)) ^ (-r / 2) := Real.rpow_mul ha.le 2 (-r / 2)
    _ = (a ^ 2) ^ (-r / 2) := by norm_num

/-- **Vertical-line integrability of complex powers**: for $a > 0$ and $\mathrm{Re}\, s > 1$,
$y \mapsto (a + i y)^{-s}$ is integrable on $\mathbb{R}$. -/
theorem integrable_add_mul_I_cpow_neg {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ (-s)) := by
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (Real.pi * |s.im| / 2) * (a ^ 2 + y ^ 2) ^ (-s.re / 2)) :=
    (integrable_rpow_add_sq ha hs).const_mul _
  exact hdom.mono' (continuous_add_mul_I_cpow ha (-s)).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_add_mul_I_cpow_neg ha s))

/-- **Integrability along a vertical line against an exponential**: for $a > 0$, $x \in \mathbb{R}$,
and $\mathrm{Re}\, s > 1$, $y \mapsto (a + i y)^{-s} e^{(a + i y) x}$ is integrable on
$\mathbb{R}$. -/
theorem integrable_add_mul_I_cpow_neg_mul_exp {a : ℝ} (ha : 0 < a) (x : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    Integrable (fun y : ℝ ↦
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) := by
  have hcont : Continuous (fun y : ℝ ↦
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) :=
    (continuous_add_mul_I_cpow ha (-s)).mul (by fun_prop)
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (a * x) * ‖((a : ℂ) + (y : ℂ) * I) ^ (-s)‖) :=
    (integrable_add_mul_I_cpow_neg ha hs).norm.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)).re = a * x := by simp
  rw [hre, mul_comm]

private lemma integrableOn_exp_neg_mul_cpow {z s : ℂ} (hz : 0 < z.re) (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (-(z * (u : ℂ))) * ((u : ℂ) ^ (s - 1))) (Ioi (0 : ℝ)) := by
  have hIoi : IntegrableOn (fun u : ℝ ↦
      Complex.exp (-(z * (u : ℂ))) * ((u ^ (s.re - 1) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul_rpow hs hz
  refine hIoi.norm.mono' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦
        Complex.exp (-(z * (u : ℂ))) * ((u : ℂ) ^ (s - 1))) (Ioi (0 : ℝ)) := by
      intro u (hu : 0 < u)
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop) ?_)
      exact ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simpa using hu))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp [sub_re]

private lemma integrableOn_Ioc_rpow_mul_neg_log {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (b - 1) * (-Real.log u)) (Ioc (0 : ℝ) 1) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ (b / 2)⁻¹ * u ^ ((b / 2) - 1)) (Ioc (0 : ℝ) 1) := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < (b / 2) - 1) (a := 0) (b := 1)).1
    exact h1.const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (b - 1) * (-Real.log u)) (Ioc (0 : ℝ) 1) := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
      · exact continuousAt_id.rpow_const (Or.inl hu0)
      · exact (Real.differentiableAt_log hu0).continuousAt.neg
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    have hu_le : u ≤ 1 := hu.2
    have hlog_nonneg : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu_le)
    have hlog_le : -Real.log u ≤ (b / 2)⁻¹ * u ^ (-(b / 2)) := by
      have hb2 : 0 < b / 2 := half_pos hb
      have h1 : Real.log (u ^ (-(b / 2))) ≤ u ^ (-(b / 2)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
      rw [Real.log_rpow hu_pos] at h1
      have h2 : (b / 2) * (-Real.log u) ≤ u ^ (-(b / 2)) := by linarith
      exact (le_inv_mul_iff₀ hb2).mpr h2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) hlog_nonneg)]
    calc
      u ^ (b - 1) * (-Real.log u)
          ≤ u ^ (b - 1) * ((b / 2)⁻¹ * u ^ (-(b / 2))) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hu_pos.le _)
      _ = (b / 2)⁻¹ * (u ^ (b - 1) * u ^ (-(b / 2))) := by ring
      _ = (b / 2)⁻¹ * u ^ ((b / 2) - 1) := by
            rw [← Real.rpow_add hu_pos]
            congr 2
            ring

private lemma differentiableOn_integral_exp_neg_mul_cpow {z : ℂ} (hz : 0 < z.re) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) * ((u : ℂ) ^ (s - 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  have hs_nhds : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  let a₁ : ℝ := s₀.re / 2
  let a₂ : ℝ := s₀.re + s₀.re / 2
  have ha₁ : 0 < a₁ := half_pos hs₀
  have ha₂ : 0 < a₂ := by linarith
  have hball_re : ∀ s ∈ Metric.ball s₀ r, a₁ < s.re ∧ s.re < a₂ := by
    intro s hs
    have hdist : |s.re - s₀.re| < r :=
      (Complex.abs_re_le_norm (s - s₀)).trans_lt (by simpa [dist_eq_norm] using hs)
    have h1 := (abs_lt.mp hdist).1
    have h2 := (abs_lt.mp hdist).2
    dsimp only [r, a₁, a₂] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  let F : ℂ → ℝ → ℂ := fun s u ↦ Complex.exp (-(z * (u : ℂ))) * ((u : ℂ) ^ (s - 1))
  let F' : ℂ → ℝ → ℂ := fun s u ↦
    Complex.exp (-(z * (u : ℂ))) * (((u : ℂ) ^ (s - 1)) * Complex.log (u : ℂ))
  let bound : ℝ → ℝ := fun u ↦
    (if u ≤ 1 then u ^ (a₁ - 1) * (-Real.log u) else 0) +
      Real.exp (-(z.re * u)) * u ^ ((a₂ + 1) - 1)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) :=
    eventually_of_mem hs_nhds fun s hs ↦
      (integrableOn_exp_neg_mul_cpow hz (ha₁.trans (hball_re s hs).1)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (F' s₀) (Ioi (0 : ℝ)) := by
      intro u (hu : 0 < u)
      refine ContinuousAt.continuousWithinAt
        (ContinuousAt.mul (by fun_prop) (ContinuousAt.mul ?_ ?_))
      · exact ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simpa using hu))
      · exact (Complex.differentiableAt_log (Or.inl (by simpa using hu))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have hpart1 : IntegrableOn (fun u : ℝ ↦ if u ≤ 1 then u ^ (a₁ - 1) * (-Real.log u) else 0)
        (Ioi (0 : ℝ)) := by
      have hIoc := integrableOn_Ioc_rpow_mul_neg_log ha₁
      have hIoi1 : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi (1 : ℝ)) := integrableOn_zero
      have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      refine ⟨hIoc.congr_fun (fun u hu ↦ by simp [hu.2]) measurableSet_Ioc, ?_⟩
      exact hIoi1.congr_fun (fun u (hu : 1 < u) ↦ by simp [not_le.mpr hu]) measurableSet_Ioi
    have hpart2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(z.re * u)) * u ^ ((a₂ + 1) - 1))
        (Ioi (0 : ℝ)) := by
      have h : IntegrableOn (fun u : ℝ ↦
          ‖Complex.exp (-(z * (u : ℂ))) * ((u ^ ((a₂ + 1) - 1) : ℝ) : ℂ)‖) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_neg_mul_rpow (by linarith : 0 < a₂ + 1) hz).norm
      refine h.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
      simp [mul_comm]
    exact hpart1.add hpart2
  have hbound : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ r,
      ‖F' s u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) s hs
    have hs_re := hball_re s hs
    have hexp_norm : ‖Complex.exp (-(z * (u : ℂ)))‖ = Real.exp (-(z.re * u)) := by
      rw [Complex.norm_exp]
      simp [mul_comm]
    have hcpow_norm : ‖(u : ℂ) ^ (s - 1)‖ = u ^ (s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
      simp [sub_re]
    have hlog_norm : ‖Complex.log (u : ℂ)‖ = |Real.log u| := by
      rw [← Complex.ofReal_log hu.le, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, hexp_norm, hcpow_norm, hlog_norm]
    by_cases hu1 : u ≤ 1
    · have hexp_le : Real.exp (-(z.re * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hpow_le : u ^ (s.re - 1) ≤ u ^ (a₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
      have habs_log : |Real.log u| = -Real.log u :=
        abs_of_nonpos (Real.log_nonpos hu.le hu1)
      have hterm1 : Real.exp (-(z.re * u)) * (u ^ (s.re - 1) * |Real.log u|) ≤
          u ^ (a₁ - 1) * (-Real.log u) := by
        rw [habs_log]
        calc
          Real.exp (-(z.re * u)) * (u ^ (s.re - 1) * (-Real.log u))
              ≤ 1 * (u ^ (a₁ - 1) * (-Real.log u)) := by
                refine mul_le_mul hexp_le
                  (mul_le_mul_of_nonneg_right hpow_le
                    (neg_nonneg.mpr (Real.log_nonpos hu.le hu1)))
                  (mul_nonneg (Real.rpow_nonneg hu.le _)
                    (neg_nonneg.mpr (Real.log_nonpos hu.le hu1)))
                  zero_le_one
          _ = u ^ (a₁ - 1) * (-Real.log u) := one_mul _
      dsimp only [bound]
      simp only [hu1, ↓reduceIte]
      linarith [show 0 ≤ Real.exp (-(z.re * u)) * u ^ ((a₂ + 1) - 1) by positivity]
    · have hu1' : 1 < u := lt_of_not_ge hu1
      have hpow_le : u ^ (s.re - 1) ≤ u ^ (a₂ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1'.le (by linarith)
      have habs_log : |Real.log u| ≤ u := by
        rw [abs_of_pos (Real.log_pos hu1')]
        exact (Real.log_le_sub_one_of_pos hu).trans (by linarith)
      have hpow_mul : u ^ (a₂ - 1) * u = u ^ ((a₂ + 1) - 1) := by
        have hadd := Real.rpow_add hu (a₂ - 1) 1
        rw [Real.rpow_one] at hadd
        rw [← hadd]
        congr 1
        ring
      have hterm2 : Real.exp (-(z.re * u)) * (u ^ (s.re - 1) * |Real.log u|) ≤
          Real.exp (-(z.re * u)) * u ^ ((a₂ + 1) - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        calc
          u ^ (s.re - 1) * |Real.log u| ≤ u ^ (a₂ - 1) * u :=
            mul_le_mul hpow_le habs_log (abs_nonneg _) (Real.rpow_nonneg hu.le _)
          _ = u ^ ((a₂ + 1) - 1) := hpow_mul
      dsimp only [bound]
      simp only [hu1, ↓reduceIte, zero_add]
      exact hterm2
  have hdiff : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun w : ℂ ↦ F w u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) s _
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h2 : HasDerivAt (fun w : ℂ ↦ (u : ℂ) ^ (w - 1))
        ((u : ℂ) ^ (s - 1) * Complex.log (u : ℂ)) s := by
      simpa using h1.const_cpow (Or.inl hu_ne)
    exact h2.const_mul (Complex.exp (-(z * (u : ℂ))))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    (integrableOn_exp_neg_mul_cpow hz hs₀) hF'_meas hbound hbound_int hdiff).2.differentiableAt
    |>.differentiableWithinAt

private lemma integral_exp_neg_mul_cpow_eq {z s : ℂ} (hz : 0 < z.re) (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) * ((u : ℂ) ^ (s - 1)) =
      z ^ (-s) * Complex.Gamma s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w ↦ ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) * ((u : ℂ) ^ (w - 1))
  let g : ℂ → ℂ := fun w ↦ z ^ (-w) * Complex.Gamma w
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUpreconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ f U :=
    (differentiableOn_integral_exp_neg_mul_cpow hz).analyticOnNhd hUopen
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hz; exact lt_irrefl 0 hz
  have hg : AnalyticOnNhd ℂ g U := DifferentiableOn.analyticOnNhd (fun w (hw : 0 < w.re) ↦ by
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ z ^ (-u)) w :=
      (differentiableAt_id.neg).const_cpow (Or.inl hz_ne)
    have h2 : DifferentiableAt ℂ Complex.Gamma w :=
      Complex.differentiableAt_Gamma w fun m hm ↦ by
        have hre := congr_arg re hm
        simp only [neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (h1.mul h2).differentiableWithinAt) hUopen
  have hclos : (1 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · set α : ℝ := 1 + 1 / ((n : ℝ) + 1)
      have hα : 0 < α := by positivity
      have hreal := integral_exp_neg_mul_rpow_eq hα hz
      have hlhs : f (α : ℂ) =
          ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        congr 1
        rw [Complex.ofReal_cpow hu.le]
        push_cast
        ring
      have hrhs : g (α : ℂ) = Complex.exp (-(α : ℂ) * Complex.log z) * (Real.Gamma α : ℂ) := by
        dsimp only [g]
        rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.Gamma_ofReal]
        ring_nf
      change f (α : ℂ) = g (α : ℂ)
      rw [hlhs, hrhs, hreal]
    · intro heq
      have hre := congr_arg re heq
      simp only [ofReal_re, one_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (continuous_ofReal.tendsto (1 : ℝ)).comp ht
  exact hf.eqOn_of_preconnected_of_mem_closure hg hUpreconn (by simp [U]) hclos hs

private lemma integrable_bromwichKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    Integrable (bromwichKernel a s) := by
  have hIoi' := integrableOn_exp_neg_mul_cpow (z := (a : ℂ)) (by simp [ha]) (by linarith : 0 < s.re)
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  rw [huniv, integrableOn_union]
  refine ⟨?_, hIoi'.congr_fun
    (fun t (ht : 0 < t) ↦ by simp [bromwichKernel, ht]) measurableSet_Ioi⟩
  have hzero : EqOn (bromwichKernel a s) 0 (Iic 0) := fun t (ht : t ≤ 0) ↦ by
    simp [bromwichKernel, not_lt.mpr ht]
  exact (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun hzero.symm measurableSet_Iic

private lemma continuousAt_bromwichKernel_one (a : ℝ) (s : ℂ) :
    ContinuousAt (bromwichKernel a s) 1 := by
  have hev : bromwichKernel a s =ᶠ[𝓝 (1 : ℝ)]
      (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ)) * ((t : ℂ) ^ (s - 1))) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
    simp [bromwichKernel, ht]
  refine ContinuousAt.congr ?_ hev.symm
  refine ContinuousAt.mul (by fun_prop) ?_
  exact ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
    (Or.inl zero_lt_one)

private lemma fourier_bromwichKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) (ξ : ℝ) :
    (𝓕 (bromwichKernel a s)) ξ =
      ((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I) ^ (-s) * Complex.Gamma s := by
  rw [Real.fourier_eq]
  have hchar : (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v ξ) • bromwichKernel a s v) =
      (fun v : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) *
        bromwichKernel a s v) := by
    ext v
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    simp [inner]
    ring
  rw [hchar]
  have hsplit : (∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) *
      bromwichKernel a s v) =
      (∫ v in Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) *
        bromwichKernel a s v) +
      (∫ v in Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) *
        bromwichKernel a s v) := by
    have hint : Integrable (fun v : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) * bromwichKernel a s v) := by
      refine (integrable_bromwichKernel ha hs).norm.mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun v : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ))).aestronglyMeasurable).mul
          (integrable_bromwichKernel ha hs).aestronglyMeasurable
      · filter_upwards with v
        rw [norm_mul, Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul]
    rw [← setIntegral_univ]
    have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
    rw [huniv, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hleft : (∫ v in Iic (0 : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) * bromwichKernel a s v) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun v (hv : v ≤ 0) ↦ ?_
    simp [bromwichKernel, not_lt.mpr hv]
  have hright : (∫ v in Ioi (0 : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) * bromwichKernel a s v) =
      ∫ v in Ioi (0 : ℝ), Complex.exp (-(((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I) * (v : ℂ))) *
        ((v : ℂ) ^ (s - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    simp only [bromwichKernel, hv, ↓reduceIte]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hsplit, hleft, zero_add, hright]
  have hz_re : 0 < ((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I).re := by simp [ha]
  have hs_pos : 0 < s.re := by linarith
  exact integral_exp_neg_mul_cpow_eq hz_re hs_pos

private lemma integral_add_mul_I_cpow_neg_mul_exp_one {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 1 < s.re) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ,
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((a : ℂ) + (y : ℂ) * I) =
      (Complex.Gamma s)⁻¹ := by
  have hg_int : Integrable (bromwichKernel a s) := integrable_bromwichKernel ha hs
  have hFg_eq : 𝓕 (bromwichKernel a s) = fun ξ : ℝ ↦
      ((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I) ^ (-s) * Complex.Gamma s :=
    funext (fourier_bromwichKernel ha hs)
  have hFg_int : Integrable (𝓕 (bromwichKernel a s)) := by
    rw [hFg_eq]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 := ((integrable_add_mul_I_cpow_neg ha hs).comp_mul_left' h2pi).mul_const
      (Complex.Gamma s)
    refine h1.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    push_cast
    ring
  have hinv := hg_int.fourierInv_fourier_eq hFg_int (continuousAt_bromwichKernel_one a s)
  rw [Real.fourierInv_eq, hFg_eq] at hinv
  have hchar : (∫ v : ℝ, Real.fourierChar (inner ℝ v (1 : ℝ)) •
      (((a : ℂ) + (2 * Real.pi * v : ℂ) * I) ^ (-s) * Complex.Gamma s)) =
      ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        (((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I) ^ (-s) * Complex.Gamma s) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    simp [inner]
    ring
  rw [hchar] at hinv
  have h1 : bromwichKernel a s 1 = Complex.exp (-(a : ℂ)) := by
    simp [bromwichKernel]
  rw [h1] at hinv
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ)) *
      (((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I) ^ (-s) * Complex.Gamma s)) =
      (2 * Real.pi : ℂ)⁻¹ * Complex.Gamma s *
        ∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((y : ℂ) * I) := by
    have hscale := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((y : ℂ) * I)) (2 * Real.pi)
    have hrew : (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        (((a : ℂ) + (2 * Real.pi * ξ : ℂ) * I) ^ (-s) * Complex.Gamma s)) =
        (fun ξ : ℝ ↦ Complex.Gamma s *
          (((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) ^ (-s) *
            Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * I))) := by
      ext ξ
      push_cast
      ring_nf
    rw [hrew, integral_const_mul, hscale]
    simp only [abs_inv, abs_of_pos h2pi_pos, Complex.real_smul, ofReal_inv, ofReal_mul,
      ofReal_ofNat]
    ring
  rw [hsub] at hinv
  have hΓ_ne : Complex.Gamma s ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hinv
    exact Complex.exp_ne_zero _ hinv.symm
  have hexp_a : Complex.exp (a : ℂ) * Complex.exp (-(a : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ,
        ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((a : ℂ) + (y : ℂ) * I)
        = Complex.exp (a : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
            ∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((y : ℂ) * I)) := by
          have hrew : (fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ (-s) *
              Complex.exp ((a : ℂ) + (y : ℂ) * I)) =
              (fun y : ℝ ↦ Complex.exp (a : ℂ) *
                (((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((y : ℂ) * I))) := by
            ext y
            rw [Complex.exp_add]
            ring
          rw [hrew, integral_const_mul]
          ring
    _ = Complex.exp (a : ℂ) * ((Complex.Gamma s)⁻¹ *
          ((2 * Real.pi : ℂ)⁻¹ * Complex.Gamma s *
            ∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((y : ℂ) * I))) := by
          have hc : (Complex.Gamma s)⁻¹ * ((2 * Real.pi : ℂ)⁻¹ * Complex.Gamma s) =
              (2 * Real.pi : ℂ)⁻¹ := by
            rw [mul_left_comm, inv_mul_cancel₀ hΓ_ne, mul_one]
          rw [← mul_assoc (Complex.Gamma s)⁻¹, hc]
    _ = Complex.exp (a : ℂ) * ((Complex.Gamma s)⁻¹ * Complex.exp (-(a : ℂ))) := by rw [hinv]
    _ = (Complex.Gamma s)⁻¹ * (Complex.exp (a : ℂ) * Complex.exp (-(a : ℂ))) := by ring
    _ = (Complex.Gamma s)⁻¹ := by rw [hexp_a, mul_one]

/-- **Bromwich–Gamma vertical-line identity ($\mathrm{Re}\, s > 1$)**: for $a > 0$, $x > 0$,
and $s \in \mathbb{C}$ with $\mathrm{Re}\, s > 1$,
$$
  \frac{1}{2\pi} \int_{-\infty}^{+\infty} (a + i y)^{-s} e^{(a + i y) x} \, dy
  = \frac{x^{s - 1}}{\Gamma(s)}.
$$ -/
theorem integral_add_mul_I_cpow_neg_mul_exp {a x : ℝ} (ha : 0 < a) (hx : 0 < x) {s : ℂ}
    (hs : 1 < s.re) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ,
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)) =
      (x : ℂ) ^ (s - 1) / Complex.Gamma s := by
  have hax : 0 < a * x := mul_pos ha hx
  have h1 := integral_add_mul_I_cpow_neg_mul_exp_one hax hs
  have hscale := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ ((a * x : ℝ) + (u : ℂ) * I) ^ (-s) *
      Complex.exp (((a * x : ℝ) + (u : ℂ) * I))) x
  have hrew : (fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ (-s) *
      Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) =
      (fun y : ℝ ↦ (x : ℂ) ^ s *
        (((a * x : ℝ) + ((x * y : ℝ) : ℂ) * I) ^ (-s) *
          Complex.exp (((a * x : ℝ) + ((x * y : ℝ) : ℂ) * I)))) := by
    ext y
    have hmul : ((a * x : ℝ) : ℂ) + ((x * y : ℝ) : ℂ) * I =
        (x : ℂ) * ((a : ℂ) + (y : ℂ) * I) := by push_cast; ring
    have hz : (a : ℂ) + (y : ℂ) * I ≠ 0 := slitPlane_ne_zero (add_mul_I_mem_slitPlane ha y)
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hcpow_mul : ((x : ℂ) * ((a : ℂ) + (y : ℂ) * I)) ^ (-s) =
        (x : ℂ) ^ (-s) * ((a : ℂ) + (y : ℂ) * I) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx_ne hz), Complex.cpow_def_of_ne_zero hx_ne,
        Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hx hz, Complex.ofReal_log hx.le,
        add_mul, Complex.exp_add]
    rw [hmul, hcpow_mul]
    have hpow : (x : ℂ) ^ s * (x : ℂ) ^ (-s) = 1 := by
      rw [← cpow_add _ _ hx_ne, add_neg_cancel, cpow_zero]
    have hexp : (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)) =
        (x : ℂ) * ((a : ℂ) + (y : ℂ) * I) := by ring
    rw [hexp]
    calc
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp ((x : ℂ) * ((a : ℂ) + (y : ℂ) * I))
          = ((x : ℂ) ^ s * (x : ℂ) ^ (-s)) *
              (((a : ℂ) + (y : ℂ) * I) ^ (-s) *
                Complex.exp ((x : ℂ) * ((a : ℂ) + (y : ℂ) * I))) := by
            rw [hpow, one_mul]
      _ = (x : ℂ) ^ s * ((x : ℂ) ^ (-s) * ((a : ℂ) + (y : ℂ) * I) ^ (-s) *
            Complex.exp ((x : ℂ) * ((a : ℂ) + (y : ℂ) * I))) := by ring
  rw [hrew, integral_const_mul, hscale]
  simp only [abs_inv, abs_of_pos hx, Complex.real_smul, ofReal_inv]
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow_sub : (x : ℂ) ^ s * (x : ℂ)⁻¹ = (x : ℂ) ^ (s - 1) := by
    rw [sub_eq_add_neg, cpow_add _ _ hx_ne, cpow_neg_one]
  calc
    (2 * Real.pi : ℂ)⁻¹ * ((x : ℂ) ^ s * ((x : ℂ)⁻¹ *
        ∫ u : ℝ, ((a * x : ℝ) + (u : ℂ) * I) ^ (-s) *
          Complex.exp (((a * x : ℝ) + (u : ℂ) * I))))
        = ((x : ℂ) ^ s * (x : ℂ)⁻¹) * ((2 * Real.pi : ℂ)⁻¹ *
            ∫ u : ℝ, ((a * x : ℝ) + (u : ℂ) * I) ^ (-s) *
              Complex.exp (((a * x : ℝ) + (u : ℂ) * I))) := by ring
    _ = (x : ℂ) ^ (s - 1) * (Complex.Gamma s)⁻¹ := by rw [hpow_sub, h1]
    _ = (x : ℂ) ^ (s - 1) / Complex.Gamma s := div_eq_mul_inv _ _

private lemma hasDerivAt_add_mul_I_cpow_neg {a : ℝ} (ha : 0 < a) (s : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((a : ℂ) + (t : ℂ) * I) ^ (-s))
      (-s * ((a : ℂ) + (y : ℂ) * I) ^ (-s - 1) * I) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)
  have h2 := ((HasDerivAt.comp y
    (Complex.hasDerivAt_log (Or.inl (re_add_mul_I_pos ha y))) h1).mul_const (-s)).cexp
  have hfun : (fun t : ℝ ↦ Complex.exp (Complex.log ((a : ℂ) + (t : ℂ) * I) * -s)) =
      (fun t : ℝ ↦ ((a : ℂ) + (t : ℂ) * I) ^ (-s)) := by
    ext t
    rw [Complex.cpow_def_of_ne_zero (slitPlane_ne_zero (add_mul_I_mem_slitPlane ha t))]
  dsimp only [Function.comp_def] at h2
  rw [hfun] at h2
  convert h2 using 1
  have hz : (a : ℂ) + (y : ℂ) * I ≠ 0 := slitPlane_ne_zero (add_mul_I_mem_slitPlane ha y)
  have hpow : ((a : ℂ) + (y : ℂ) * I) ^ (-s - 1) =
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * ((a : ℂ) + (y : ℂ) * I)⁻¹ := by
    rw [sub_eq_add_neg, cpow_add _ _ hz, cpow_neg_one]
  rw [hpow, Complex.cpow_def_of_ne_zero hz]
  ring_nf

private lemma hasDerivAt_exp_add_mul_I_mul (a x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (((a : ℂ) + (t : ℂ) * I) * (x : ℂ)))
      (I * (x : ℂ) * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((a : ℂ) + (t : ℂ) * I) * (x : ℂ)) (I * (x : ℂ)) y := by
    simpa using
      (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)).mul_const (x : ℂ)
  convert h1.cexp using 1
  ring

/-- **Symmetric Bromwich–Gamma vertical-line limit ($\mathrm{Re}\, s > 0$)**: for $a > 0$,
$x > 0$, and $s \in \mathbb{C}$ with $\mathrm{Re}\, s > 0$,
$$
  \lim_{T \to +\infty} \frac{1}{2\pi} \int_{-T}^T (a + i y)^{-s} e^{(a + i y) x} \, dy
  = \frac{x^{s - 1}}{\Gamma(s)}.
$$ -/
theorem tendsto_intervalIntegral_add_mul_I_cpow_neg_mul_exp {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun T : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ y in (-T)..T,
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)))
      atTop (𝓝 ((x : ℂ) ^ (s - 1) / Complex.Gamma s)) := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hIx_ne : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hx_ne
  let u : ℝ → ℂ := fun y ↦ ((a : ℂ) + (y : ℂ) * I) ^ (-s)
  let u' : ℝ → ℂ := fun y ↦ -s * ((a : ℂ) + (y : ℂ) * I) ^ (-s - 1) * I
  let v : ℝ → ℂ := fun y ↦ (I * (x : ℂ))⁻¹ * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))
  let v' : ℝ → ℂ := fun y ↦ Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))
  have hu_cont : Continuous u' :=
    (continuous_const.mul (continuous_add_mul_I_cpow ha (-s - 1))).mul continuous_const
  have hv_cont : Continuous v' := by fun_prop
  have hibp : ∀ T : ℝ,
      (∫ y in (-T)..T, u y * v' y) =
        (u T * v T - u (-T) * v (-T)) - ∫ y in (-T)..T, u' y * v y := by
    intro T
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hasDerivAt_add_mul_I_cpow_neg ha s y)
      (fun y _ ↦ ?_)
      (hu_cont.intervalIntegrable _ _)
      (hv_cont.intervalIntegrable _ _)
    have hv1 := (hasDerivAt_exp_add_mul_I_mul a x y).const_mul (I * (x : ℂ))⁻¹
    convert hv1 using 1
    simp only [v']
    rw [← mul_assoc, inv_mul_cancel₀ hIx_ne, one_mul]
  have hrew_rhs : ∀ y : ℝ, u' y * v y =
      -(s / (x : ℂ)) * (((a : ℂ) + (y : ℂ) * I) ^ (-(s + 1)) *
        Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) := by
    intro y
    simp only [u', v, neg_add_rev, add_comm (-1 : ℂ) (-s)]
    have hI2 : I * I⁻¹ = 1 := mul_inv_cancel₀ I_ne_zero
    calc
      -s * ((a : ℂ) + (y : ℂ) * I) ^ (-s + -1) * I *
          ((I * (x : ℂ))⁻¹ * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)))
          = -(s * (x : ℂ)⁻¹) * (I * I⁻¹) * (((a : ℂ) + (y : ℂ) * I) ^ (-s + -1) *
              Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) := by
            rw [mul_inv]; ring
      _ = -(s / (x : ℂ)) * (((a : ℂ) + (y : ℂ) * I) ^ (-s + -1) *
            Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) := by
            rw [hI2, mul_one, div_eq_mul_inv]
  have hbdry_tendsto : Tendsto (fun T : ℝ ↦ u T * v T - u (-T) * v (-T)) atTop (𝓝 0) := by
    have hterm : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        Tendsto (fun T : ℝ ↦ u (ε * T) * v (ε * T)) atTop (𝓝 0) := by
      intro ε _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ T : ℝ in atTop,
          ‖u (ε * T) * v (ε * T)‖ ≤
            (Real.exp (Real.pi * |s.im| / 2) * Real.exp (a * x) / x) * T ^ (-s.re) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
        rw [norm_mul]
        have hu_le := norm_add_mul_I_cpow_neg ha s (ε * T)
        have hv_norm : ‖v (ε * T)‖ = Real.exp (a * x) / x := by
          simp only [v, norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hx.le, Complex.norm_exp]
          have hre : (((a : ℂ) + ((ε * T : ℝ) : ℂ) * I) * (x : ℂ)).re = a * x := by simp
          rw [hre, div_eq_inv_mul]
        have hsq_le : (a ^ 2 + (ε * T) ^ 2) ^ (-s.re / 2) ≤ T ^ (-s.re) := by
          have h1 : T ^ 2 ≤ a ^ 2 + (ε * T) ^ 2 := by
            have : (ε * T) ^ 2 = T ^ 2 := by
              rcases ‹ε = 1 ∨ ε = -1› with rfl | rfl <;> ring
            nlinarith [sq_nonneg a]
          have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -s.re / 2 ≤ 0)
          calc
            (a ^ 2 + (ε * T) ^ 2) ^ (-s.re / 2) ≤ (T ^ 2) ^ (-s.re / 2) := h2
            _ = T ^ (-s.re) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
              ring_nf
        calc
          ‖u (ε * T)‖ * ‖v (ε * T)‖
              ≤ (Real.exp (Real.pi * |s.im| / 2) * (a ^ 2 + (ε * T) ^ 2) ^ (-s.re / 2)) *
                  (Real.exp (a * x) / x) := by
                rw [hv_norm]
                exact mul_le_mul_of_nonneg_right hu_le (by positivity)
          _ ≤ (Real.exp (Real.pi * |s.im| / 2) * T ^ (-s.re)) * (Real.exp (a * x) / x) := by
                gcongr
          _ = (Real.exp (Real.pi * |s.im| / 2) * Real.exp (a * x) / x) * T ^ (-s.re) := by ring
      have h0 : Tendsto (fun T : ℝ ↦
          (Real.exp (Real.pi * |s.im| / 2) * Real.exp (a * x) / x) * T ^ (-s.re)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hs).const_mul _
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound h0
    have hpos : Tendsto (fun T : ℝ ↦ u T * v T) atTop (𝓝 0) := by
      simpa using hterm 1 (Or.inl rfl)
    have hneg : Tendsto (fun T : ℝ ↦ u (-T) * v (-T)) atTop (𝓝 0) := by
      simpa using hterm (-1) (Or.inr rfl)
    simpa using hpos.sub hneg
  have hs1 : 1 < (s + 1).re := by simp; linarith
  have hint_s1 := integrable_add_mul_I_cpow_neg_mul_exp ha x hs1
  have hint_tendsto := intervalIntegral_tendsto_integral hint_s1 tendsto_neg_atTop_atBot tendsto_id
  have heval_s1 := integral_add_mul_I_cpow_neg_mul_exp ha hx hs1
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hs
    exact lt_irrefl 0 hs
  have hlim_eq : (2 * Real.pi : ℂ)⁻¹ *
      (0 - -(s / (x : ℂ)) * ∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ^ (-(s + 1)) *
        Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) =
      (x : ℂ) ^ (s - 1) / Complex.Gamma s := by
    have hpow_s1 : (x : ℂ) ^ (s + 1 - 1) = (x : ℂ) ^ (s - 1) * (x : ℂ) := by
      have : s + 1 - 1 = (s - 1) + 1 := by ring
      rw [this, cpow_add _ _ hx_ne, cpow_one]
    calc
      (2 * Real.pi : ℂ)⁻¹ *
          (0 - -(s / (x : ℂ)) * ∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ^ (-(s + 1)) *
            Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)))
          = (s / (x : ℂ)) * ((2 * Real.pi : ℂ)⁻¹ *
              ∫ y : ℝ, ((a : ℂ) + (y : ℂ) * I) ^ (-(s + 1)) *
                Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) := by ring
      _ = (s / (x : ℂ)) * ((x : ℂ) ^ (s + 1 - 1) / Complex.Gamma (s + 1)) := by rw [heval_s1]
      _ = (s / (x : ℂ)) * (((x : ℂ) ^ (s - 1) * (x : ℂ)) / (s * Complex.Gamma s)) := by
            rw [hpow_s1, Complex.Gamma_add_one s hs_ne]
      _ = (x : ℂ) ^ (s - 1) / Complex.Gamma s := by
            field_simp [hx_ne, hs_ne]
  rw [← hlim_eq]
  have hfun_eq : (fun T : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ y in (-T)..T,
      ((a : ℂ) + (y : ℂ) * I) ^ (-s) * Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ))) =
      (fun T : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ((u T * v T - u (-T) * v (-T)) -
        -(s / (x : ℂ)) * ∫ y in (-T)..T, ((a : ℂ) + (y : ℂ) * I) ^ (-(s + 1)) *
          Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)))) := by
    ext T
    rw [hibp T]
    have hcongr : (∫ y in (-T)..T, u' y * v y) =
        -(s / (x : ℂ)) * ∫ y in (-T)..T, ((a : ℂ) + (y : ℂ) * I) ^ (-(s + 1)) *
          Complex.exp (((a : ℂ) + (y : ℂ) * I) * (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ hrew_rhs y
    rw [hcongr]
  rw [hfun_eq]
  exact ((hbdry_tendsto.sub (hint_tendsto.const_mul _)).const_mul _)

end Complex
