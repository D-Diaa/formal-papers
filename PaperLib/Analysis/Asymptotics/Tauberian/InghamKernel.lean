module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Stolz Sectors and the Fejér Kernel for Ingham's Tauberian Theorem

This module defines closed Stolz sectors $\Sigma_\Delta$ in the open right half-plane and the
continuous Fejér kernel $K(u) = (\sin(u/2)/(u/2))^2$, establishing its basic bounds, global
integrability, total integral $2\pi$, Fourier integral representation, and Riemann-sum convergence
used in the saddle-point proof of Ingham's Tauberian theorem.

## Main declarations

- **Stolz sectors (`Asymptotics`)**: `stolzSector`, `stolzSector_def`, `mem_stolzSector_iff`,
  `stolzSector_mono`, `smul_mem_stolzSector`, `one_mem_stolzSector`,
  `zero_notMem_stolzSector`, `I_notMem_stolzSector`.
- **Fejér kernel (`Asymptotics`)**: `fejerKernel`, `fejerKernel_def`, `fejerKernel_zero`,
  `fejerKernel_of_ne_zero`, `fejerKernel_nonneg`, `fejerKernel_le_one`,
  `fejerKernel_le_four_div_sq`, `continuous_fejerKernel`, `integrable_fejerKernel`,
  `integral_fejerKernel`, `fejerKernel_eq_intervalIntegral`, `fejerKernel_neg`,
  `tendsto_riemannSum_fejerKernel`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### 1. Stolz Sectors -/

/-- The closed Stolz sector of slope $\Delta \in \mathbb{R}$ in the open right half-plane:
$\Sigma_{\Delta} = \{z \in \mathbb{C} : 0 < \mathrm{Re}\,z,\;
|\mathrm{Im}\,z| \le \Delta\,\mathrm{Re}\,z\}$. -/
def stolzSector (Δ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}

/-- Definitional unfolding of `stolzSector`. -/
lemma stolzSector_def (Δ : ℝ) :
    stolzSector Δ = {z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re} :=
  rfl

/-- Membership characterization for `stolzSector`. -/
@[simp, grind =]
lemma mem_stolzSector_iff (Δ : ℝ) (z : ℂ) :
    z ∈ stolzSector Δ ↔ 0 < z.re ∧ |z.im| ≤ Δ * z.re :=
  Iff.rfl

/-- Monotonicity of `stolzSector` in the slope parameter $\Delta$. -/
lemma stolzSector_mono {Δ₁ Δ₂ : ℝ} (h : Δ₁ ≤ Δ₂) :
    stolzSector Δ₁ ⊆ stolzSector Δ₂ := fun _ hz ↦
  ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_right h hz.1.le)⟩

/-- Positive real scaling preserves `stolzSector`. -/
lemma smul_mem_stolzSector {Δ : ℝ} {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ stolzSector Δ) :
    c • z ∈ stolzSector Δ := by
  simp only [mem_stolzSector_iff, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
  refine ⟨mul_pos hc hz.1, ?_⟩
  rw [abs_mul, abs_of_pos hc]
  calc c * |z.im| ≤ c * (Δ * z.re) := mul_le_mul_of_nonneg_left hz.2 hc.le
    _ = Δ * (c * z.re) := by ring

/-- Positive non-vacuity witness: $1 \in \mathrm{stolzSector}(\Delta)$ whenever $0 \le \Delta$. -/
lemma one_mem_stolzSector {Δ : ℝ} (hΔ : 0 ≤ Δ) : (1 : ℂ) ∈ stolzSector Δ := by
  simp only [mem_stolzSector_iff, Complex.one_re, zero_lt_one, Complex.one_im, abs_zero, mul_one,
    true_and, hΔ]

/-- Negative witness: $0 \notin \mathrm{stolzSector}(\Delta)$ for every $\Delta \in \mathbb{R}$. -/
lemma zero_notMem_stolzSector (Δ : ℝ) : (0 : ℂ) ∉ stolzSector Δ := by
  simp

/-- Negative witness: $\mathrm{i} \notin \mathrm{stolzSector}(\Delta)$ for all
$\Delta \in \mathbb{R}$. -/
lemma I_notMem_stolzSector (Δ : ℝ) : Complex.I ∉ stolzSector Δ := by
  simp

/-! ### 2. The Fejér Kernel and its Fourier Representation -/

/-- The continuous Fejér kernel
$K(u) = \bigl(\frac{\sin(u / 2)}{u / 2}\bigr)^2$ for $u \ne 0$, extended by $K(0) = 1$. -/
noncomputable def fejerKernel (u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.sin (u / 2) / (u / 2)) ^ 2

/-- Definitional unfolding of `fejerKernel`. -/
lemma fejerKernel_def (u : ℝ) :
    fejerKernel u = if u = 0 then 1 else (Real.sin (u / 2) / (u / 2)) ^ 2 :=
  rfl

/-- Value of `fejerKernel` at $0$. -/
@[simp]
lemma fejerKernel_zero : fejerKernel 0 = 1 := by
  simp [fejerKernel]

/-- Evaluation of `fejerKernel` away from $0$. -/
lemma fejerKernel_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    fejerKernel u = (Real.sin (u / 2) / (u / 2)) ^ 2 := by
  simp [fejerKernel, hu]

private lemma fejerKernel_eq_sinc_sq (u : ℝ) :
    fejerKernel u = Real.sinc (u / 2) ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [fejerKernel_of_ne_zero hu, Real.sinc_of_ne_zero (div_ne_zero hu two_ne_zero)]

/-- Evenness of `fejerKernel`: $K(-u) = K(u)$. -/
lemma fejerKernel_neg (u : ℝ) : fejerKernel (-u) = fejerKernel u := by
  rw [fejerKernel_eq_sinc_sq, fejerKernel_eq_sinc_sq, neg_div, Real.sinc_neg]

/-- Nonnegativity of `fejerKernel`. -/
lemma fejerKernel_nonneg (u : ℝ) : 0 ≤ fejerKernel u := by
  rw [fejerKernel_eq_sinc_sq]; exact sq_nonneg _

/-- Global upper bound `fejerKernel u ≤ 1`. -/
lemma fejerKernel_le_one (u : ℝ) : fejerKernel u ≤ 1 := by
  rw [fejerKernel_eq_sinc_sq]
  have h := abs_le.mp (Real.abs_sinc_le_one (u / 2))
  nlinarith

/-- Inverse-square tail bound `fejerKernel u ≤ 4 / u ^ 2` for $u \ne 0$. -/
lemma fejerKernel_le_four_div_sq {u : ℝ} (hu : u ≠ 0) :
    fejerKernel u ≤ 4 / u ^ 2 := by
  rw [fejerKernel_of_ne_zero hu, div_pow]
  have hsin : Real.sin (u / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc Real.sin (u / 2) ^ 2 / (u / 2) ^ 2
      ≤ 1 / (u / 2) ^ 2 := div_le_div_of_nonneg_right hsin (sq_nonneg _)
    _ = 4 / u ^ 2 := by field_simp [hu]; norm_num

/-- Continuity of `fejerKernel` on $\mathbb{R}$. -/
@[fun_prop]
lemma continuous_fejerKernel : Continuous fejerKernel := by
  have h : fejerKernel = fun u : ℝ ↦ Real.sinc (u / 2) ^ 2 := funext fejerKernel_eq_sinc_sq
  rw [h]
  exact (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2

/-- Integrability of `fejerKernel` on $\mathbb{R}$. -/
lemma integrable_fejerKernel : Integrable fejerKernel := by
  have h1 : IntegrableOn fejerKernel (Icc (-1) 1) :=
    continuous_fejerKernel.continuousOn.integrableOn_compact isCompact_Icc
  have h2_dom : IntegrableOn (fun u : ℝ ↦ 4 / u ^ 2) (Ioi 1) := by
    rw [IntegrableOn]
    simpa [div_eq_mul_inv, Real.rpow_two] using
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 4
  have h2 : IntegrableOn fejerKernel (Ioi 1) := by
    refine h2_dom.mono' continuous_fejerKernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (fejerKernel_nonneg u)]
    exact fejerKernel_le_four_div_sq (by linarith [mem_Ioi.mp hu])
  have h3_dom : IntegrableOn (fun u : ℝ ↦ 4 / u ^ 2) (Iio (-1)) := by
    have h2' := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr h2_dom
    simp only [neg_preimage, neg_Ioi] at h2'
    refine h2'.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    dsimp only [Function.comp_apply]; rw [neg_sq]
  have h3 : IntegrableOn fejerKernel (Iio (-1)) := by
    refine h3_dom.mono' continuous_fejerKernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    rw [Real.norm_of_nonneg (fejerKernel_nonneg u)]
    exact fejerKernel_le_four_div_sq (by linarith [mem_Iio.mp hu])
  have h_univ : (univ : Set ℝ) = Icc (-1) 1 ∪ (Ioi 1 ∪ Iio (-1)) := by
    ext u; simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
    rcases le_or_gt u 1 with hle | hgt
    · rcases le_or_gt (-1) u with hge | hlt
      · exact Or.inl ⟨hge, hle⟩
      · exact Or.inr (Or.inr hlt)
    · exact Or.inr (Or.inl hgt)
  rw [← integrableOn_univ, h_univ]
  exact h1.union (h2.union h3)

/-- Total Lebesgue integral of `fejerKernel`: $\int_{-\infty}^\infty K(u)\,\mathrm{d}u = 2 \pi$. -/
lemma integral_fejerKernel : ∫ u : ℝ, fejerKernel u = 2 * Real.pi := by
  have hsinc2 : Integrable (fun x : ℝ ↦ Real.sinc x ^ 2) := by
    have h := integrable_fejerKernel.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [fejerKernel_eq_sinc_sq, mul_div_cancel_left₀ _ two_ne_zero]
  have h_ibp : ∀ R : ℝ, 0 < R →
      ∫ x in (0 : ℝ)..R, Real.sinc x ^ 2 =
        -(Real.sin R ^ 2 / R) + ∫ u in (0 : ℝ)..(2 * R), Real.sinc u := fun R hR ↦ by
    have h_lim_a : Tendsto (fun a : ℝ ↦ ∫ x in a..R, Real.sinc x ^ 2) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..R, Real.sinc x ^ 2)) := by
      have hc := (intervalIntegral.continuous_primitive (μ := volume)
        (Real.continuous_sinc.pow 2).intervalIntegrable 0).tendsto 0
      rw [intervalIntegral.integral_same] at hc
      have hc' : Tendsto (fun a : ℝ ↦ ∫ x in a..R, Real.sinc x ^ 2) (𝓝 0)
          (𝓝 (∫ x in (0 : ℝ)..R, Real.sinc x ^ 2)) := by
        have hsub : Tendsto (fun a : ℝ ↦ (∫ x in (0 : ℝ)..R, Real.sinc x ^ 2) -
            ∫ x in (0 : ℝ)..a, Real.sinc x ^ 2) (𝓝 0)
            (𝓝 ((∫ x in (0 : ℝ)..R, Real.sinc x ^ 2) - 0)) :=
          tendsto_const_nhds.sub hc
        rw [sub_zero] at hsub
        refine hsub.congr fun a ↦ sub_eq_of_eq_add'
          (intervalIntegral.integral_add_adjacent_intervals
            ((Real.continuous_sinc.pow 2).intervalIntegrable (μ := volume) 0 a)
            ((Real.continuous_sinc.pow 2).intervalIntegrable (μ := volume) a R)).symm
      exact hc'.mono_left nhdsWithin_le_nhds
    have h_lim_rhs : Tendsto (fun a : ℝ ↦
        -(Real.sin R ^ 2 / R) + Real.sin a ^ 2 / a + ∫ u in (2 * a)..(2 * R), Real.sinc u)
        (𝓝[>] 0)
        (𝓝 (-(Real.sin R ^ 2 / R) + ∫ u in (0 : ℝ)..(2 * R), Real.sinc u)) := by
      have h0 : Tendsto (fun a : ℝ ↦ Real.sin a ^ 2 / a) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun a : ℝ ↦ Real.sin a * Real.sinc a) (𝓝[>] 0)
            (𝓝 (Real.sin 0 * Real.sinc 0)) :=
          (Real.continuous_sin.mul Real.continuous_sinc).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        simp only [Real.sin_zero, Real.sinc_zero, zero_mul] at h1
        refine h1.congr' (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) ↦ ?_)
        rw [Real.sinc_of_ne_zero ha.ne']; ring
      have hc2 := (intervalIntegral.continuous_primitive (μ := volume)
        Real.continuous_sinc.intervalIntegrable 0).tendsto 0
      rw [intervalIntegral.integral_same] at hc2
      have h_int2 : Tendsto (fun a : ℝ ↦ ∫ u in (2 * a)..(2 * R), Real.sinc u) (𝓝[>] 0)
          (𝓝 (∫ u in (0 : ℝ)..(2 * R), Real.sinc u)) := by
        have hcomp : Tendsto (fun a : ℝ ↦ 2 * a) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_const_mul 2).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
        have hsub : Tendsto (fun a : ℝ ↦ (∫ u in (0 : ℝ)..(2 * R), Real.sinc u) -
            ∫ u in (0 : ℝ)..(2 * a), Real.sinc u) (𝓝[>] 0)
            (𝓝 ((∫ u in (0 : ℝ)..(2 * R), Real.sinc u) - 0)) :=
          tendsto_const_nhds.sub (hc2.comp hcomp)
        rw [sub_zero] at hsub
        refine hsub.congr fun a ↦ sub_eq_of_eq_add'
          (intervalIntegral.integral_add_adjacent_intervals
            (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (2 * a))
            (Real.continuous_sinc.intervalIntegrable (μ := volume) (2 * a) (2 * R))).symm
      have hadd := ((tendsto_const_nhds (x := -(Real.sin R ^ 2 / R))).add h0).add h_int2
      rwa [add_zero] at hadd
    refine tendsto_nhds_unique h_lim_a (h_lim_rhs.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hR] with a ⟨ha0, haR⟩
    have h_deriv : ∀ x ∈ uIcc a R,
        HasDerivAt (fun t ↦ -(Real.sin t ^ 2 / t))
          (Real.sinc x ^ 2 - 2 * Real.sinc (2 * x)) x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le ha0 (uIcc_of_le haR.le ▸ hx).1
      have hd1 := (((Real.hasDerivAt_sin x).fun_pow 2).fun_div (hasDerivAt_id' x)
        hx_pos.ne').fun_neg
      refine hd1.congr_deriv ?_
      rw [Real.sinc_of_ne_zero hx_pos.ne', Real.sinc_of_ne_zero (mul_pos two_pos hx_pos).ne',
        Real.sin_two_mul]
      field_simp [hx_pos.ne']; ring
    have h_int1 : IntervalIntegrable (fun x ↦ Real.sinc x ^ 2) volume a R :=
      (Real.continuous_sinc.pow 2).intervalIntegrable a R
    have h_int2 : IntervalIntegrable (fun x ↦ 2 * Real.sinc (2 * x)) volume a R :=
      (continuous_const.mul (Real.continuous_sinc.comp (continuous_const_mul 2))).intervalIntegrable
        a R
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_int1.sub h_int2)
    rw [intervalIntegral.integral_sub h_int1 h_int2] at h_ftc
    have h_subst : ∫ x in a..R, 2 * Real.sinc (2 * x) = ∫ u in (2 * a)..(2 * R), Real.sinc u := by
      have h1 := intervalIntegral.integral_comp_mul_left Real.sinc (two_ne_zero : (2 : ℝ) ≠ 0)
        (a := a) (b := R)
      simp only [smul_eq_mul] at h1
      rw [intervalIntegral.integral_const_mul, h1]; ring
    rw [h_subst] at h_ftc; linarith
  have h_tendsto_Ioi : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sinc x ^ 2) atTop
      (𝓝 (Real.pi / 2)) := by
    have h_sin_sq : Tendsto (fun R : ℝ ↦ -(Real.sin R ^ 2 / R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
        (tendsto_inv_atTop_zero)
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hR, div_eq_mul_inv]
      calc |Real.sin R ^ 2| * R⁻¹ ≤ 1 * R⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [abs_sq]; exact Real.sin_sq_le_one R)
              (inv_nonneg.mpr hR.le)
        _ = R⁻¹ := one_mul _
    have h_dir : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..(2 * R), Real.sinc u) atTop
        (𝓝 (Real.pi / 2)) :=
      TauCeti.Contour.tendsto_integral_sinc_atTop.comp
        (tendsto_const_nhds.pos_mul_atTop two_pos tendsto_id)
    have h_sum := h_sin_sq.add h_dir
    rw [zero_add] at h_sum
    exact h_sum.congr' (eventually_gt_atTop 0 |>.mono fun R hR ↦ (h_ibp R hR).symm)
  have h_Ioi : ∫ x in Ioi (0 : ℝ), Real.sinc x ^ 2 = Real.pi / 2 :=
    tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0 hsinc2.integrableOn tendsto_id)
      h_tendsto_Ioi
  have h_Iic : ∫ x in Iic (0 : ℝ), Real.sinc x ^ 2 = Real.pi / 2 := by
    have h_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ Real.sinc x ^ 2) (Ici (0 : ℝ))
    simp only [neg_preimage, neg_Ici, neg_zero] at h_neg
    have h_eq : ∫ x in Iic (0 : ℝ), Real.sinc x ^ 2 = ∫ x in Iic (0 : ℝ), Real.sinc (-x) ^ 2 :=
      setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp [Real.sinc_neg]
    rw [h_eq, h_neg, integral_Ici_eq_integral_Ioi, h_Ioi]
  have h_all : ∫ x : ℝ, Real.sinc x ^ 2 = Real.pi := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hsinc2.integrableOn hsinc2.integrableOn,
      h_Iic, h_Ioi]
    ring
  have h_scale : ∫ u : ℝ, fejerKernel u = 2 * ∫ x : ℝ, Real.sinc x ^ 2 := by
    have h_comp := Measure.integral_comp_div (g := fun x : ℝ ↦ Real.sinc x ^ 2) (2 : ℝ)
    simp only [abs_of_pos (two_pos : (0 : ℝ) < 2), smul_eq_mul] at h_comp
    rw [← h_comp]
    exact integral_congr_ae (ae_of_all _ fun u ↦ fejerKernel_eq_sinc_sq u)
  rw [h_scale, h_all]

/-- Fourier integral representation of `fejerKernel`:
$K(u) = \int_{-1}^{1} (1 - |v|)\,\mathrm{e}^{\mathrm{i} v u}\,\mathrm{d}v$ for every
$u \in \mathbb{R}$. -/
lemma fejerKernel_eq_intervalIntegral (u : ℝ) :
    ((fejerKernel u : ℝ) : ℂ) =
      ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) := by
  have hint_abs : Continuous fun v : ℝ ↦
      ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))
  have h_split : ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) =
      (∫ v in (-1 : ℝ)..0, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u)) +
      (∫ v in (0 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_abs.intervalIntegrable (-1) 0) (hint_abs.intervalIntegrable 0 1)).symm
  have h_neg : ∫ v in (-1 : ℝ)..0, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) =
      ∫ v in (0 : ℝ)..1, ((1 - v : ℝ) : ℂ) * Complex.exp (-Complex.I * v * u) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun v ↦ ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    rw [abs_neg, abs_of_nonneg hv.1, Complex.ofReal_neg]; ring_nf
  have h_pos : ∫ v in (0 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) =
      ∫ v in (0 : ℝ)..1, ((1 - v : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    rw [abs_of_nonneg hv.1]
  have hint_pos : Continuous fun v : ℝ ↦
      ((1 - v : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))
  have hint_neg : Continuous fun v : ℝ ↦
      ((1 - v : ℝ) : ℂ) * Complex.exp (-Complex.I * v * u) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))
  have h_comb : ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * v * u) =
      ((∫ v in (0 : ℝ)..1, 2 * (1 - v) * Real.cos (v * u) : ℝ) : ℂ) := by
    rw [h_split, h_neg, h_pos,
      ← intervalIntegral.integral_add (hint_neg.intervalIntegrable 0 1)
        (hint_pos.intervalIntegrable 0 1),
      ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hcos : Complex.exp (-Complex.I * (v : ℂ) * (u : ℂ)) +
        Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) = 2 * ((Real.cos (v * u) : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) =
          Complex.exp (((v * u : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (-Complex.I * (v : ℂ) * (u : ℂ)) =
          Complex.exp (((-(v * u) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg]
      ring
    calc ((1 - v : ℝ) : ℂ) * Complex.exp (-Complex.I * v * u) +
          ((1 - v : ℝ) : ℂ) * Complex.exp (Complex.I * v * u)
        = ((1 - v : ℝ) : ℂ) * (Complex.exp (-Complex.I * v * u) +
            Complex.exp (Complex.I * v * u)) := by ring
      _ = ((1 - v : ℝ) : ℂ) * (2 * ((Real.cos (v * u) : ℝ) : ℂ)) := by rw [hcos]
      _ = ((2 * (1 - v) * Real.cos (v * u) : ℝ) : ℂ) := by push_cast; ring
  rw [h_comb]; congr 1
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, Real.cos_zero, mul_one, fejerKernel_zero]
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ -(1 - t) ^ 2) (2 * (1 - v)) v :=
      fun v _ ↦ by
        have hd := (((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)).fun_pow 2).fun_neg
        exact hd.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)]
    norm_num
  · rw [fejerKernel_of_ne_zero hu]
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ 2 * ((1 - t) * Real.sin (t * u) / u - Real.cos (t * u) / u ^ 2))
          (2 * (1 - v) * Real.cos (v * u)) v := fun v _ ↦ by
      have hd1 := (((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)).fun_mul
        ((hasDerivAt_id' v |>.mul_const u).sin)).div_const u
      have hd2 := ((hasDerivAt_id' v |>.mul_const u).cos).div_const (u ^ 2)
      exact ((hd1.fun_sub hd2).const_mul 2).congr_deriv (by field_simp [hu]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul (continuous_const.sub continuous_id)).mul
        (Real.continuous_cos.comp (continuous_id.mul_const u))).intervalIntegrable 0 1)]
    have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.sin_sq_eq_half_sub (u / 2)
      rw [two_mul, add_halves] at this
      linarith
    simp only [sub_self, zero_mul, zero_div, one_mul, Real.cos_zero, zero_sub, sub_zero,
      Real.sin_zero]
    rw [show 2 * -(Real.cos u / u ^ 2) - 2 * -(1 / u ^ 2) = 2 * (1 - Real.cos u) / u ^ 2 by ring,
      hcos]
    field_simp [hu]

/-- Riemann-sum convergence of `fejerKernel` on $[-c, c]$ with step $H(N)^{-1} \to 0$. -/
lemma tendsto_riemannSum_fejerKernel {H : ℕ → ℝ} (hH_top : Tendsto H atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦
      (H N)⁻¹ * ∑ m ∈ Finset.range (⌊2 * c * H N⌋₊ + 1), fejerKernel ((m : ℝ) / H N - c))
      atTop (𝓝 (∫ u in (-c)..c, fejerKernel u)) := by
  let M : ℕ → ℕ := fun N ↦ ⌊2 * c * H N⌋₊
  let F : ℕ → ℝ → ℝ := fun N u ↦ fejerKernel ((⌊u * H N⌋₊ : ℝ) / H N - c)
  have h_inv_lim : Tendsto (fun N ↦ (H N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hH_top
  have h_last : Tendsto (fun N ↦ (H N)⁻¹ * fejerKernel ((M N : ℝ) / H N - c)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_inv_lim
    filter_upwards [hH_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hHN
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hHN),
      abs_of_nonneg (fejerKernel_nonneg _)]
    exact mul_le_of_le_one_right (inv_pos.mpr hHN).le (fejerKernel_le_one _)
  have h_F_int : ∀ (N : ℕ) (a b : ℝ), IntervalIntegrable (F N) volume a b := fun N a b ↦ by
    have hmeas : Measurable (F N) := continuous_fejerKernel.measurable.comp
      (((measurable_from_top.comp (Nat.measurable_floor.comp
        (continuous_id.mul_const (H N)).measurable)).div_const _).sub_const _)
    have hint : IntegrableOn (F N) (uIcc a b) volume :=
      (integrableOn_const (C := (1 : ℝ)) (μ := volume) isCompact_uIcc.measure_lt_top.ne).mono'
        hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (fejerKernel_nonneg _)]; exact fejerKernel_le_one _)
    exact hint.intervalIntegrable
  have h_sum_eq : ∀ᶠ N in atTop,
      (H N)⁻¹ * ∑ m ∈ Finset.range (M N), fejerKernel ((m : ℝ) / H N - c) =
        ∫ u in (0 : ℝ)..((M N : ℝ) / H N), F N u := by
    filter_upwards [hH_top.eventually (eventually_gt_atTop (0 : ℝ))] with N (hHN : 0 < H N)
    have h_step : ∀ m : ℕ,
        ∫ u in ((m : ℝ) / H N)..(((m + 1 : ℕ) : ℝ) / H N), F N u =
          (H N)⁻¹ * fejerKernel ((m : ℝ) / H N - c) := fun m ↦ by
      have hle : (m : ℝ) / H N ≤ ((m + 1 : ℕ) : ℝ) / H N := by
        gcongr; exact Nat.cast_le.mpr (Nat.le_succ m)
      have hcongr : ∫ u in ((m : ℝ) / H N)..(((m + 1 : ℕ) : ℝ) / H N), F N u =
          ∫ _ in ((m : ℝ) / H N)..(((m + 1 : ℕ) : ℝ) / H N),
            fejerKernel ((m : ℝ) / H N - c) := by
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_iff.mpr
            (by simp : volume {u : ℝ | ¬ u ≠ (((m + 1 : ℕ) : ℝ) / H N)} = 0)]
          with u hu_ne hu_mem
        have hu_lt : u < ((m : ℝ) + 1) / H N := by
          have := lt_of_le_of_ne hu_mem.2 hu_ne
          push_cast at this; exact this
        have hfl : ⌊u * H N⌋₊ = m := (Nat.floor_eq_iff (mul_nonneg (le_trans (by positivity)
          hu_mem.1.le) hHN.le)).mpr ⟨(div_le_iff₀ hHN).mp hu_mem.1.le,
            (lt_div_iff₀ hHN).mp hu_lt⟩
        simp only [F, hfl]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hlen : ((m + 1 : ℕ) : ℝ) / H N - (m : ℝ) / H N = (H N)⁻¹ := by
        push_cast; field_simp [hHN.ne']; ring
      rw [hlen]
    have h_adj := intervalIntegral.sum_integral_adjacent_intervals
      (f := F N) (a := fun m : ℕ ↦ (m : ℝ) / H N) (n := M N) (fun m _ ↦ h_F_int N _ _)
    simp only [Nat.cast_zero, zero_div] at h_adj
    rw [← h_adj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ (h_step m).symm
  have h_tail : Tendsto (fun N ↦ (∫ u in (0 : ℝ)..(2 * c), F N u) -
      ∫ u in (0 : ℝ)..((M N : ℝ) / H N), F N u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_inv_lim
    filter_upwards [hH_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hHN
    have hM_le : (M N : ℝ) / H N ≤ 2 * c :=
      (div_le_iff₀ hHN).mpr (Nat.floor_le (by positivity))
    have hM_gt : 2 * c - (H N)⁻¹ < (M N : ℝ) / H N := by
      have := Nat.lt_floor_add_one (2 * c * H N)
      rw [lt_div_iff₀ hHN]; linarith [mul_inv_cancel₀ hHN.ne']
    have hsub : (∫ u in (0 : ℝ)..(2 * c), F N u) -
        ∫ u in (0 : ℝ)..((M N : ℝ) / H N), F N u =
        ∫ u in ((M N : ℝ) / H N)..(2 * c), F N u :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
        (h_F_int N 0 ((M N : ℝ) / H N)) (h_F_int N ((M N : ℝ) / H N) (2 * c))).symm
    rw [hsub, Real.norm_eq_abs]
    have hbd := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := F N) (a := (M N : ℝ) / H N) (b := 2 * c)
    calc |∫ u in ((M N : ℝ) / H N)..(2 * c), F N u|
        ≤ ∫ u in ((M N : ℝ) / H N)..(2 * c), |F N u| := by
          rw [intervalIntegral.integral_of_le hM_le] at hbd ⊢; exact hbd hM_le
      _ ≤ ∫ _ in ((M N : ℝ) / H N)..(2 * c), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hM_le (h_F_int N _ _).abs
            intervalIntegrable_const fun u _ ↦ ?_
          rw [abs_of_nonneg (fejerKernel_nonneg _)]; exact fejerKernel_le_one _
      _ = 2 * c - (M N : ℝ) / H N := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      _ ≤ (H N)⁻¹ := by linarith
  have h_dom : Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(2 * c), F N u) atTop
      (𝓝 (∫ u in (0 : ℝ)..(2 * c), fejerKernel (u - c))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun N ↦ (h_F_int N 0 (2 * c)).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (by rw [uIoc_of_le (by positivity)]) le_rfl))
      (Eventually.of_forall fun N ↦ ae_of_all _ fun u _ ↦ by
        rw [Real.norm_of_nonneg (fejerKernel_nonneg _)]; exact fejerKernel_le_one _)
      intervalIntegrable_const ?_
    refine ae_of_all _ fun u hu ↦ ?_
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * c)] at hu
    have hu_lim : Tendsto (fun N ↦ (⌊u * H N⌋₊ : ℝ) / H N - c) atTop (𝓝 (u - c)) := by
      have h_diff : Tendsto (fun N ↦ (⌊u * H N⌋₊ : ℝ) / H N - u) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h_inv_lim
        filter_upwards [hH_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hHN
        have h1 : (⌊u * H N⌋₊ : ℝ) ≤ u * H N := Nat.floor_le (mul_nonneg hu.1.le hHN.le)
        have h2 : u * H N < (⌊u * H N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hHN]
          linarith [inv_mul_cancel₀ hHN.ne']
        · rw [sub_le_iff_le_add, div_le_iff₀ hHN]
          linarith [inv_mul_cancel₀ hHN.ne']
      have hadd := h_diff.add_const (u - c)
      rw [zero_add] at hadd
      exact hadd.congr fun N ↦ by ring
    exact (continuous_fejerKernel.continuousAt.tendsto.comp hu_lim).congr fun _ ↦ rfl
  have h_shift : ∫ u in (0 : ℝ)..(2 * c), fejerKernel (u - c) = ∫ v in (-c)..c, fejerKernel v := by
    have hs := intervalIntegral.integral_comp_sub_right fejerKernel c (a := (0 : ℝ)) (b := 2 * c)
    rw [zero_sub, show 2 * c - c = c by ring] at hs
    exact hs
  rw [← h_shift]
  have h_comb := ((h_dom.sub h_tail).add h_last)
  rw [sub_zero, add_zero] at h_comb
  refine h_comb.congr' (h_sum_eq.mono fun N hN ↦ ?_)
  dsimp only []
  rw [Finset.sum_range_succ, mul_add, hN]
  ring

end Asymptotics
