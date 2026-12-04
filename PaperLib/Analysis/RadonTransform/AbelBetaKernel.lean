module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Beta–Arcsine Abel Kernels and Planar Polar Radial Integrals

This module develops the analytical and measure-theoretic foundations of the singular Abel–Beta
kernel $(r^2 - s^2)^{-1/2}$ and planar polar-coordinate radial integration underlying Radon and
Funk slice reductions:
1. **Abel–Beta kernel and weighted Beta–arcsine integrals** (`MeasureTheory.abelBetaKernel`):
   even symmetry $K_{\mathrm{AB}}(r, -s) = K_{\mathrm{AB}}(r, s)$, trigonometric cancellation
   $(r \cos\theta) K_{\mathrm{AB}}(r, r \sin\theta) = 1$, weighted trigonometric reduction
   $\int_0^r s^m K_{\mathrm{AB}}(r, s)\,ds = r^m \int_0^{\pi/2} \sin^m\theta\,d\theta$, exact
   half-interval ($\pi/2$) and symmetric ($\pi$) evaluations, and Lebesgue integrability on
   $[0, r]$, $(0, r)$, $[-r, r]$, and $(-r, r)$.
2. **Planar polar radial integration and iterated radial derivatives**: polar-coordinate reduction
   $\int_{\mathbb{R} \times \mathbb{R}} G(p_1^2 + p_2^2)\,dp = 2\pi \int_0^\infty r G(r^2)\,dr$,
   right half-ray derivative vanishing and compact-support integrability reductions, and the
   iterated radial derivative identity
   $\int_{-R}^R \int_{-R}^R F'(s^2 + \rho^2)\,d\rho\,ds = -\pi F(0)$.

## Main declarations

- `MeasureTheory.abelBetaKernel`, `MeasureTheory.even_abelBetaKernel`,
  `MeasureTheory.mul_cos_abelBetaKernel_mul_sin`: the Abel–Beta kernel $(r^2 - s^2)^{-1/2}$, its
  even parity, and its trigonometric cancellation along $s = r \sin\theta$.
- `MeasureTheory.integral_pow_mul_abelBetaKernel`,
  `MeasureTheory.integral_pow_mul_sub_sq_rpow_neg_half`, `MeasureTheory.integral_abelBetaKernel`,
  `MeasureTheory.integral_symm_abelBetaKernel`: weighted, half-interval, and symmetric Beta–arcsine
  integral evaluations.
- `MeasureTheory.integrableOn_Icc_zero_abelBetaKernel`,
  `MeasureTheory.integrableOn_Ioo_zero_abelBetaKernel`,
  `MeasureTheory.integrableOn_Icc_symm_abelBetaKernel`,
  `MeasureTheory.integrableOn_Ioo_symm_abelBetaKernel`: Lebesgue integrability of the Abel–Beta
  kernel on $[0, r]$, $(0, r)$, $[-r, r]$, and $(-r, r)$.
- `MeasureTheory.integral_prod_radial_eq_two_pi_mul_integral_Ioi`,
  `MeasureTheory.intervalIntegral_prod_radial_eq_two_pi_mul_intervalIntegral`,
  `MeasureTheory.integral_iterated_deriv_radial_eq_neg_pi_mul_zero`: planar polar radial integral
  identities and iterated radial derivative evaluation $-\pi F(0)$.
-/

@[expose] public section

namespace MeasureTheory

section BetaArcsinIntegral

open Set intervalIntegral
open scoped Real Interval

/-- The Abel–Beta kernel $(r^2 - s^2)^{-1/2}$ appearing in planar and spherical Radon slice
integrals. -/
noncomputable def abelBetaKernel (r s : ℝ) : ℝ :=
  (r ^ 2 - s ^ 2) ^ (-(1 / 2 : ℝ))

/-- Unapplied definitional unfolding of `MeasureTheory.abelBetaKernel`. -/
lemma abelBetaKernel_def (r : ℝ) :
    abelBetaKernel r = fun s : ℝ ↦ (r ^ 2 - s ^ 2) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.abelBetaKernel`:
$K_{\mathrm{AB}}(r, s) = (r^2 - s^2)^{-1/2}$. -/
@[simp, grind =]
lemma abelBetaKernel_apply (r s : ℝ) :
    abelBetaKernel r s = (r ^ 2 - s ^ 2) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Pointwise even symmetry $K_{\mathrm{AB}}(r, -s) = K_{\mathrm{AB}}(r, s)$ of
`MeasureTheory.abelBetaKernel`. -/
@[grind =]
lemma abelBetaKernel_neg (r s : ℝ) :
    abelBetaKernel r (-s) = abelBetaKernel r s := by
  simp only [abelBetaKernel_apply, neg_sq]

/-- For every $r \in \mathbb{R}$, the Abel–Beta kernel $s \mapsto K_{\mathrm{AB}}(r, s)$ is an even
function on $\mathbb{R}$. -/
lemma even_abelBetaKernel (r : ℝ) : Function.Even (abelBetaKernel r) :=
  abelBetaKernel_neg r

/-- Pointwise trigonometric cancellation for the Abel–Beta kernel along $s = r \sin\theta$: for
$r > 0$ and $\theta \in (-\pi / 2, \pi / 2)$,
$(r \cos\theta) (r^2 - (r \sin\theta)^2)^{-1/2} = 1$. -/
lemma mul_cos_abelBetaKernel_mul_sin {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (r * Real.cos θ) * abelBetaKernel r (r * Real.sin θ) = 1 := by
  rw [abelBetaKernel_apply]
  have hrcos : 0 < r * Real.cos θ := mul_pos hr (Real.cos_pos_of_mem_Ioo hθ)
  have hsq : r ^ 2 - (r * Real.sin θ) ^ 2 = (r * Real.cos θ) ^ 2 := by
    calc
      r ^ 2 - (r * Real.sin θ) ^ 2 =
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 - Real.sin θ ^ 2) := by
        rw [Real.cos_sq_add_sin_sq]; ring
      _ = (r * Real.cos θ) ^ 2 := by ring
  rw [hsq, ← Real.rpow_natCast (r * Real.cos θ) 2, ← Real.rpow_mul hrcos.le]
  have hexp : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hrcos.ne']

/-- For every $r > 0$ and $m \in \mathbb{N}$, the weighted integral of the Abel–Beta kernel
satisfies $\int_0^r s^m K_{\mathrm{AB}}(r, s)\,ds = r^m \int_0^{\pi/2} (\sin\theta)^m\,d\theta$. -/
theorem integral_pow_mul_abelBetaKernel {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (∫ s in (0 : ℝ)..r, s ^ m * abelBetaKernel r s) =
      r ^ m * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ m := by
  let f : ℝ → ℝ := fun θ ↦ r * Real.sin θ
  let f' : ℝ → ℝ := fun θ ↦ r * Real.cos θ
  let g : ℝ → ℝ := fun s ↦ s ^ m * abelBetaKernel r s
  have hf_cont : ContinuousOn f [[0, Real.pi / 2]] := by fun_prop
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hmin : min (0 : ℝ) (Real.pi / 2) = 0 := min_eq_left hpi2
  have hmax : max (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := max_eq_right hpi2
  have hff' : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt f (f' θ) θ := fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul r
  have hf'_nonneg : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ f' θ := by
    intro θ hθ
    rw [hmin, hmax] at hθ
    exact mul_nonneg hr.le (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  have hsub := integral_deriv_smul_comp_of_deriv_nonneg (g := g) hf_cont hff' hf'_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f (Real.pi / 2) = r := by simp [f]
  rw [hf0, hfpi] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, integral_of_le hpi2, integral_of_le hpi2,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  dsimp only [f, f', g, Function.comp_apply, smul_eq_mul]
  have h1 := mul_cos_abelBetaKernel_mul_sin hr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  calc
    r * Real.cos θ * ((r * Real.sin θ) ^ m * abelBetaKernel r (r * Real.sin θ)) =
        (r ^ m * Real.sin θ ^ m) *
          ((r * Real.cos θ) * abelBetaKernel r (r * Real.sin θ)) := by ring
    _ = r ^ m * Real.sin θ ^ m * 1 := by rw [h1]
    _ = r ^ m * Real.sin θ ^ m := mul_one _

/-- For every $r > 0$ and $m \in \mathbb{N}$, the weighted Beta–arcsine integral satisfies
$\int_0^r s^m (r^2 - s^2)^{-1/2}\,ds = r^m \int_0^{\pi/2} (\sin\theta)^m\,d\theta$. -/
theorem integral_pow_mul_sub_sq_rpow_neg_half {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (∫ s in (0 : ℝ)..r, s ^ m * (r ^ 2 - s ^ 2) ^ (-(1 / 2 : ℝ))) =
      r ^ m * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ m := by
  simpa only [abelBetaKernel_apply] using integral_pow_mul_abelBetaKernel hr m

/-- For every $r > 0$, the half-interval integral of $s \mapsto K_{\mathrm{AB}}(r, s)$ over $[0, r]$
evaluates to $\pi / 2$. -/
theorem integral_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    (∫ s in (0 : ℝ)..r, abelBetaKernel r s) = Real.pi / 2 := by
  simpa using integral_pow_mul_abelBetaKernel hr 0

/-- For every $r > 0$, the half-interval Beta–arcsine integral evaluates to
$\int_0^r (r^2 - s^2)^{-1/2}\,ds = \pi / 2$. -/
theorem integral_sub_sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (∫ s in (0 : ℝ)..r, (r ^ 2 - s ^ 2) ^ (-(1 / 2 : ℝ))) = Real.pi / 2 := by
  simpa only [abelBetaKernel_apply] using integral_abelBetaKernel hr

/-- For every $r > 0$, the reciprocal square-root arcsine integral evaluates to
$\int_0^r (\sqrt{r^2 - s^2})^{-1}\,ds = \pi / 2$. -/
theorem integral_inv_sqrt_sub_sq {r : ℝ} (hr : 0 < r) :
    (∫ s in (0 : ℝ)..r, (Real.sqrt (r ^ 2 - s ^ 2))⁻¹) = Real.pi / 2 := by
  rw [← integral_sub_sq_rpow_neg_half hr]
  refine integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.le] at hs
  have hnonneg : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnonneg]

/-- For every $r > 0$, the Lebesgue set integral of $s \mapsto K_{\mathrm{AB}}(r, s)$ over $[0, r]$
evaluates to $\pi / 2$. -/
theorem integral_Icc_zero_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    (∫ s in Icc 0 r, abelBetaKernel r s) = Real.pi / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
    integral_abelBetaKernel hr]

/-- For every $r > 0$, the Lebesgue set integral of $s \mapsto K_{\mathrm{AB}}(r, s)$ over $(0, r)$
evaluates to $\pi / 2$. -/
theorem integral_Ioo_zero_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioo 0 r, abelBetaKernel r s) = Real.pi / 2 := by
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_zero_abelBetaKernel hr]

/-- For every $r > 0$, $s \mapsto K_{\mathrm{AB}}(r, s)$ is Lebesgue integrable on $[0, r]$. -/
theorem integrableOn_Icc_zero_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (abelBetaKernel r) (Icc 0 r) volume := by
  by_contra hnot
  have h0 : (∫ s in Icc 0 r, abelBetaKernel r s) = 0 := integral_undef hnot
  rw [integral_Icc_zero_abelBetaKernel hr] at h0
  linarith [Real.pi_pos]

/-- For every $r > 0$, $s \mapsto K_{\mathrm{AB}}(r, s)$ is Lebesgue integrable on $(0, r)$. -/
theorem integrableOn_Ioo_zero_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (abelBetaKernel r) (Ioo 0 r) volume :=
  (integrableOn_Icc_zero_abelBetaKernel hr).mono_set Ioo_subset_Icc_self

/-- For every $r > 0$, the symmetric interval integral of $s \mapsto K_{\mathrm{AB}}(r, s)$ over
$[-r, r]$ evaluates to $\pi$. -/
theorem integral_symm_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    (∫ s in (-r)..r, abelBetaKernel r s) = Real.pi := by
  have hint_pos : IntervalIntegrable (abelBetaKernel r) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr
      (integrableOn_Icc_zero_abelBetaKernel hr)
  have hleft : (∫ s in (-r)..(0 : ℝ), abelBetaKernel r s) = Real.pi / 2 := by
    have hcomp := integral_comp_neg (abelBetaKernel r) (a := -r) (b := 0)
    simp only [neg_zero, neg_neg, funext (even_abelBetaKernel r)] at hcomp
    rw [hcomp, integral_abelBetaKernel hr]
  have hint_neg : IntervalIntegrable (abelBetaKernel r) volume (-r) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    by_contra hnot
    have h0 : (∫ s in (-r)..(0 : ℝ), abelBetaKernel r s) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact integral_undef hnot
    rw [hleft] at h0
    linarith [Real.pi_pos]
  rw [← integral_add_adjacent_intervals hint_neg hint_pos, hleft, integral_abelBetaKernel hr,
    add_halves]

/-- For every $r > 0$, the symmetric Beta–arcsine integral over $[-r, r]$ evaluates to
$\int_{-r}^r (r^2 - s^2)^{-1/2}\,ds = \pi$. -/
theorem integral_symm_sub_sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (∫ s in (-r)..r, (r ^ 2 - s ^ 2) ^ (-(1 / 2 : ℝ))) = Real.pi := by
  simpa only [abelBetaKernel_apply] using integral_symm_abelBetaKernel hr

/-- For every $r > 0$, the Lebesgue set integral of $s \mapsto K_{\mathrm{AB}}(r, s)$ over
$[-r, r]$ evaluates to $\pi$. -/
theorem integral_Icc_symm_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    (∫ s in Icc (-r) r, abelBetaKernel r s) = Real.pi := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_symm_abelBetaKernel hr]

/-- For every $r > 0$, the Lebesgue set integral of $s \mapsto K_{\mathrm{AB}}(r, s)$ over
$(-r, r)$ evaluates to $\pi$. -/
theorem integral_Ioo_symm_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioo (-r) r, abelBetaKernel r s) = Real.pi := by
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_symm_abelBetaKernel hr]

/-- For every $r > 0$, $s \mapsto K_{\mathrm{AB}}(r, s)$ is Lebesgue integrable on $[-r, r]$. -/
theorem integrableOn_Icc_symm_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (abelBetaKernel r) (Icc (-r) r) volume := by
  by_contra hnot
  have h0 : (∫ s in Icc (-r) r, abelBetaKernel r s) = 0 := integral_undef hnot
  rw [integral_Icc_symm_abelBetaKernel hr] at h0
  exact Real.pi_ne_zero h0

/-- For every $r > 0$, $s \mapsto K_{\mathrm{AB}}(r, s)$ is Lebesgue integrable on $(-r, r)$. -/
theorem integrableOn_Ioo_symm_abelBetaKernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (abelBetaKernel r) (Ioo (-r) r) volume :=
  (integrableOn_Icc_symm_abelBetaKernel hr).mono_set Ioo_subset_Icc_self

end BetaArcsinIntegral

section PolarRadialBoxIntegrals

open Filter Set intervalIntegral
open scoped Real Topology Interval

/-- For any radial profile $G : \mathbb{R} \to \mathbb{R}$, the planar integral over
$\mathbb{R} \times \mathbb{R}$ reduces via polar coordinates to
$\int_{p : \mathbb{R} \times \mathbb{R}} G(p_1^2 + p_2^2)\,dp =
  2\pi \int_{r \in (0, \infty)} r G(r^2)\,dr$. -/
theorem integral_prod_radial_eq_two_pi_mul_integral_Ioi (G : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, G (p.1 ^ 2 + p.2 ^ 2)) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * G (r ^ 2) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ G (p.1 ^ 2 + p.2 ^ 2))]
  have hcongr : (∫ p in polarCoord.target,
      p.1 • G ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (fun r : ℝ ↦ r * G (r ^ 2)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2
        ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    rw [polarCoord_target, ← Measure.volume_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc
        (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
            p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    rw [hsq]
  rw [hcongr, setIntegral_prod_mul (L := ℝ)
    (fun r : ℝ ↦ r * G (r ^ 2)) (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  have htheta : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    simp only [smul_eq_mul, mul_one]; ring
  rw [htheta, mul_comm]

/-- If $F : \mathbb{R} \to \mathbb{R}$ is $C^1$ and vanishes on $[a, \infty)$, then its derivative
`deriv F` also vanishes on $[a, \infty)$. -/
lemma deriv_eq_zero_of_ge {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {a u : ℝ}
    (hsupp : ∀ v, a ≤ v → F v = 0) (hu : a ≤ u) :
    deriv F u = 0 := by
  have hgt : ∀ v, a < v → deriv F v = 0 := by
    intro v hv
    have hev : F =ᶠ[𝓝 v] 0 := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      exact hsupp w hw.out.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact hgt u hlt
  · have hcont : Continuous (deriv F) := hF.continuous_deriv le_rfl
    have htend1 : Tendsto (deriv F) (𝓝[>] a) (𝓝 (deriv F a)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (deriv F) (𝓝[>] a) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hgt v hv).symm
    exact tendsto_nhds_unique htend1 htend0

/-- If $g : \mathbb{R} \to \mathbb{R}$ is continuous and vanishes outside $[-R, R]$, then $g$ is
Lebesgue integrable on $\mathbb{R}$. -/
lemma integrable_of_supp {g : ℝ → ℝ} (hg : Continuous g)
    {R : ℝ} (hsupp : ∀ x, R ≤ |x| → g x = 0) :
    Integrable g volume := by
  have hsub : Function.support g ⊆ Icc (-R) R := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [mem_Icc, ← abs_le]
    by_contra hle
    exact hx (hsupp x (le_of_not_ge hle))
  exact hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub)

/-- If $g : \mathbb{R} \to \mathbb{R}$ vanishes outside $[-R, R]$ for $R \ge 0$, then
$\int_{\mathbb{R}} g(x)\,dx = \int_{-R}^R g(x)\,dx$. -/
lemma integral_eq_intervalIntegral_of_supp {g : ℝ → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x, R ≤ |x| → g x = 0) :
    (∫ x : ℝ, g x) = ∫ x in (-R)..R, g x := by
  have hRle : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hRle, ← integral_Icc_eq_integral_Ioc]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [mem_Icc, ← abs_le, not_le] at hx
    exact hsupp x hx.le

/-- If $G : \mathbb{R} \to \mathbb{R}$ is continuous and vanishes on $[R^2, \infty)$ for $R \ge 0$,
then $(p_1, p_2) \mapsto G(p_1^2 + p_2^2)$ is integrable on $\mathbb{R} \times \mathbb{R}$. -/
lemma integrable_prod_radial_of_supp {G : ℝ → ℝ} (hG : Continuous G)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ u, R ^ 2 ≤ u → G u = 0) :
    Integrable (fun p : ℝ × ℝ ↦ G (p.1 ^ 2 + p.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h2d_supp : Function.support (fun p : ℝ × ℝ ↦ G (p.1 ^ 2 + p.2 ^ 2)) ⊆
      Icc (-R) R ×ˢ Icc (-R) R := by
    intro p hp
    rw [Function.mem_support] at hp
    simp only [mem_prod, mem_Icc, ← abs_le]
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    apply hp
    apply hsupp
    rcases hnot with h1 | h2
    · have : R ^ 2 ≤ p.1 ^ 2 := by rw [sq_le_sq, abs_of_nonneg hR]; exact h1.le
      linarith [sq_nonneg p.2]
    · have : R ^ 2 ≤ p.2 ^ 2 := by rw [sq_le_sq, abs_of_nonneg hR]; exact h2.le
      linarith [sq_nonneg p.1]
  rw [← Measure.volume_eq_prod]
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) h2d_supp

/-- For any continuous profile $G : \mathbb{R} \to \mathbb{R}$ vanishing on $[R^2, \infty)$ for
$R \ge 0$, the iterated integral over $[-R, R]^2$ reduces to the polar interval integral
$\int_{-R}^R \bigl(\int_{-R}^R G(s^2 + \rho^2)\,d\rho\bigr)\,ds = 2\pi \int_0^R r G(r^2)\,dr$. -/
theorem intervalIntegral_prod_radial_eq_two_pi_mul_intervalIntegral {G : ℝ → ℝ}
    (hG : Continuous G) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ u, R ^ 2 ≤ u → G u = 0) :
    (∫ s in (-R)..R, ∫ ρ in (-R)..R, G (s ^ 2 + ρ ^ 2)) =
      2 * Real.pi * ∫ r in (0 : ℝ)..R, r * G (r ^ 2) := by
  have h_inner : ∀ s : ℝ,
      (∫ ρ in (-R)..R, G (s ^ 2 + ρ ^ 2)) = ∫ ρ : ℝ, G (s ^ 2 + ρ ^ 2) := fun s ↦
    (integral_eq_intervalIntegral_of_supp hR fun ρ hρ ↦ hsupp _ (by
      have : R ^ 2 ≤ ρ ^ 2 := by rw [sq_le_sq, abs_of_nonneg hR]; exact hρ
      linarith [sq_nonneg s])).symm
  simp_rw [h_inner]
  have h_outer : (∫ s in (-R)..R, ∫ ρ : ℝ, G (s ^ 2 + ρ ^ 2)) =
      ∫ s : ℝ, ∫ ρ : ℝ, G (s ^ 2 + ρ ^ 2) := by
    refine (integral_eq_intervalIntegral_of_supp hR fun s hs ↦ ?_).symm
    have hzero : (fun ρ : ℝ ↦ G (s ^ 2 + ρ ^ 2)) = 0 := by
      ext ρ
      refine hsupp _ ?_
      have : R ^ 2 ≤ s ^ 2 := by rw [sq_le_sq, abs_of_nonneg hR]; exact hs
      linarith [sq_nonneg ρ]
    simp [hzero]
  rw [h_outer, ← integral_prod _ (integrable_prod_radial_of_supp hG hR hsupp),
    ← Measure.volume_eq_prod, integral_prod_radial_eq_two_pi_mul_integral_Ioi]
  congr 1
  rw [intervalIntegral.integral_of_le hR]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet Ioc_subset_Ioi_self ?_
  refine Eventually.of_forall fun r hr ↦ ?_
  have hRr : R ≤ r := le_of_not_ge fun hle ↦ hr.2 ⟨hr.1, hle⟩
  rw [hsupp (r ^ 2) (by nlinarith [hR, hRr]), mul_zero]

/-- For any $C^1$ profile $F : \mathbb{R} \to \mathbb{R}$ vanishing on $[R^2, \infty)$ for
$R \ge 0$, the iterated integral of $F'(s^2 + \rho^2)$ over $[-R, R]^2$ evaluates to
$\int_{-R}^R \bigl(\int_{-R}^R F'(s^2 + \rho^2)\,d\rho\bigr)\,ds = -\pi F(0)$. -/
theorem integral_iterated_deriv_radial_eq_neg_pi_mul_zero {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ u, R ^ 2 ≤ u → F u = 0) :
    (∫ s in (-R)..R, ∫ ρ in (-R)..R, deriv F (s ^ 2 + ρ ^ 2)) = -Real.pi * F 0 := by
  have hF'_cont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hF'_supp : ∀ u, R ^ 2 ≤ u → deriv F u = 0 :=
    fun u hu ↦ deriv_eq_zero_of_ge hF hsupp hu
  rw [intervalIntegral_prod_radial_eq_two_pi_mul_intervalIntegral hF'_cont hR hF'_supp]
  have h_chain : ∀ r : ℝ, r * deriv F (r ^ 2) =
      (1 / 2 : ℝ) * deriv (fun t : ℝ ↦ F (t ^ 2)) r := by
    intro r
    have hdF : DifferentiableAt ℝ F (r ^ 2) :=
      (hF.differentiable one_ne_zero).differentiableAt
    have hd : HasDerivAt (fun t : ℝ ↦ F (t ^ 2)) (deriv F (r ^ 2) * (2 * r ^ (2 - 1))) r :=
      HasDerivAt.comp r hdF.hasDerivAt (hasDerivAt_pow 2 r)
    rw [hd.deriv]; ring
  simp_rw [h_chain, intervalIntegral.integral_const_mul]
  have h_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ F (t ^ 2)) (uIcc 0 R) :=
    (hF.comp (contDiff_id.pow 2)).contDiffOn
  rw [integral_deriv_of_contDiffOn_uIcc h_cd]
  simp only [zero_pow (by norm_num : 2 ≠ 0), hsupp (R ^ 2) le_rfl]; ring

end PolarRadialBoxIntegrals

end MeasureTheory
