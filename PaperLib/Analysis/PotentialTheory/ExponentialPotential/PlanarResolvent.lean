module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.PotentialTheory.ExponentialPotential.KernelIdentities
import PaperLib.Analysis.Fourier.MaternKernel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Decay

/-!
# Planar Modified Helmholtz Resolvent and Screened Lévy Jump Density

Reusable 2D analytic infrastructure for the modified Helmholtz resolvent kernel
`G = (1 - Δ)⁻¹` and the screened Lévy jump density `n(z) = (1 + ‖z‖) exp (-‖z‖) / (2π ‖z‖³)`
on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* 2D modified Helmholtz resolvent kernel `G = (1 - Δ)⁻¹`:
  `PaperLib.ExponentialPotential.resolventKernel2D`,
  `PaperLib.ExponentialPotential.resolventKernel2D_def`,
  `PaperLib.ExponentialPotential.resolventKernel2D_zero`,
  `PaperLib.ExponentialPotential.resolventKernel2D_neg`,
  `PaperLib.ExponentialPotential.resolventKernel2D_eq_of_norm_eq`,
  `PaperLib.ExponentialPotential.resolventKernel2D_eq_besselK`,
  `PaperLib.ExponentialPotential.resolventKernel2D_pos`,
  `PaperLib.ExponentialPotential.resolventKernel2D_nonneg`,
  `PaperLib.ExponentialPotential.integrable_resolventKernel2D`,
  `PaperLib.ExponentialPotential.integral_resolventKernel2D`,
  `PaperLib.ExponentialPotential.integrable_sq_resolventKernel2D`,
  `PaperLib.ExponentialPotential.integral_cexp_neg_inner_mul_resolventKernel2D`.
* Resolvent-Yukawa convolution factorization `K = G * L` and comparison principles:
  `PaperLib.ExponentialPotential.exp_neg_norm_eq_integral_resolventKernel2D_mul`,
  `PaperLib.ExponentialPotential.lintegral_resolventKernel2D_mul_yukawa`,
  `PaperLib.ExponentialPotential.integrable_resolventKernel2D_sub_mul_of_integrable_sq`,
  `PaperLib.ExponentialPotential.integral_resolventKernel2D_mul_pos`,
  `PaperLib.ExponentialPotential.integral_resolventKernel2D_mul_lt_one`,
  `PaperLib.ExponentialPotential.integral_resolventKernel2D_mul_exp_neg_norm_lt_one`.
* Planar screened Lévy jump density `n(z)` and fractional-power subordination:
  `PaperLib.ExponentialPotential.levyDensity2D`,
  `PaperLib.ExponentialPotential.levyDensity2D_def`,
  `PaperLib.ExponentialPotential.levyDensity2D_zero`,
  `PaperLib.ExponentialPotential.levyDensity2D_neg`,
  `PaperLib.ExponentialPotential.levyDensity2D_eq_of_norm_eq`,
  `PaperLib.ExponentialPotential.levyDensity2D_pos`,
  `PaperLib.ExponentialPotential.levyDensity2D_nonneg`,
  `PaperLib.ExponentialPotential.integrableOn_levyDensity2D_compl_ball`,
  `PaperLib.ExponentialPotential.levyDensity2D_eq_integral_exp`,
  `PaperLib.ExponentialPotential.levyDensity2D_eq_integral_heatKernel`,
  `PaperLib.ExponentialPotential.sqrt_eq_integral_one_sub_exp`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972
  (DOI: `10.1007/978-3-642-65183-0`).
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995
  (DOI: `10.1017/cbo9780511623776`).
* W. Feller, *On Müntz' Theorem and Completely Monotone Functions*, Amer. Math. Monthly 75
  (1968), 342–350 (DOI: `10.1080/00029890.1968.11970991`).
* A. Alfonsi and A. Schied, *Capacitary Measures for Completely Monotone Kernels via Singular
  Control*, SIAM J. Control Optim. 51 (2013), 1758–1780 (DOI: `10.1137/120862223`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace

namespace PaperLib.ExponentialPotential

/-! ### 1. Private subordination and Tonelli helpers -/

section Helpers

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private lemma integral_rpow_sub_one_mul_exp_sub {ν α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * exp (-α * t - ζ / t) =
      2 * (ζ / α) ^ (ν / 2) * besselK ν (2 * sqrt (α * ζ)) := by
  set r : ℝ := 2 * sqrt (α * ζ); set c : ℝ := sqrt (ζ / α)
  have hc : 0 < c := by positivity
  have hsub := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ s ^ (ν - 1) * exp (-α * s - ζ / s)) 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  have hαc : α * c = r / 2 := by
    dsimp [c, r]; rw [sqrt_div hζ.le, sqrt_mul hα.le]
    field_simp [(sqrt_pos.mpr hα).ne']; rw [sq_sqrt hα.le]
  have hζc : ζ / c = r / 2 := by
    dsimp [c, r]; rw [sqrt_div hζ.le, sqrt_mul hα.le]
    field_simp [(sqrt_pos.mpr hζ).ne', (sqrt_pos.mpr hα).ne']; rw [sq_sqrt hζ.le]
  have hcongr : ∫ u in Ioi (0 : ℝ), (c * u) ^ (ν - 1) * exp (-α * (c * u) - ζ / (c * u)) =
      c ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(r / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [mul_rpow hc.le hu.le, mul_assoc]; congr 3
    rw [show -α * (c * u) - ζ / (c * u) = -(α * c) * u - (ζ / c) * u⁻¹ by
      field_simp [hc.ne', hu.ne'], hαc, hζc]; ring
  have hint : ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(r / 2) * (u + u⁻¹)) =
      2 * besselK ν r := by linarith [besselK_eq_basset_integral ν (by positivity : 0 < r)]
  have hc_pow : c * c ^ (ν - 1) = (ζ / α) ^ (ν / 2) := by
    rw [mul_comm, ← rpow_add_one hc.ne', sub_add_cancel]
    dsimp [c]; rw [sqrt_eq_rpow, ← rpow_mul (by positivity)]; congr 1; ring
  rw [show ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * exp (-α * t - ζ / t) =
      c * (c ^ (ν - 1) * (2 * besselK ν r)) by
    rw [← hint, ← hcongr, hsub, mul_inv_cancel_left₀ hc.ne']]
  linear_combination 2 * besselK ν r * hc_pow

private lemma heatKernel2D_apply (t : ℝ) (x : Plane2) :
    TauCeti.heatKernel t x = (4 * π * t)⁻¹ * exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]

private lemma measurable_heatKernel2D_uncurry :
    Measurable (Function.uncurry fun (u : ℝ) (x : Plane2) ↦ TauCeti.heatKernel u x) := by
  rw [show (Function.uncurry fun (u : ℝ) (x : Plane2) ↦ TauCeti.heatKernel u x) =
      fun p ↦ (4 * π * p.1)⁻¹ * exp (-‖p.2‖ ^ 2 / (4 * p.1)) by
    ext ⟨u, x⟩; exact heatKernel2D_apply u x]
  exact (measurable_const.mul measurable_fst).inv.mul (continuous_exp.measurable.comp
    (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
      (measurable_const.mul measurable_fst)))

private lemma integrable_exp_neg_mul_heatKernel2D_prod :
    Integrable (Function.uncurry fun (t : ℝ) (x : Plane2) ↦ exp (-t) * TauCeti.heatKernel t x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ) (x : Plane2) ↦
      exp (-t) * TauCeti.heatKernel t x) :=
    ((continuous_exp.comp continuous_neg).measurable.comp measurable_fst).mul
      measurable_heatKernel2D_uncurry
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : Plane2, ‖exp (-t) * TauCeti.heatKernel t x‖ₑ = ENNReal.ofReal (exp (-t)) :=
    fun t (ht : 0 < t) ↦ by
      have hK := fun x ↦ TauCeti.heatKernel_pos (E := Plane2) ht x
      rw [show (fun x : Plane2 ↦ ‖exp (-t) * TauCeti.heatKernel t x‖ₑ) =
          fun x ↦ ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (TauCeti.heatKernel t x) from
        funext fun x ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (exp_pos _).le (hK x).le),
            ENNReal.ofReal_mul (exp_pos _).le],
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel ht)
          (.of_forall fun x ↦ (hK x).le),
        TauCeti.integral_heatKernel ht, ENNReal.ofReal_one, mul_one]
  have hexp_int : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi 0) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ ↦ (exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

private lemma setLIntegral_mul_setLIntegral {f g : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t)) *
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f t) * ENNReal.ofReal (g s) := by
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) := ENNReal.measurable_ofReal.comp hf
  rw [← lintegral_mul_const (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s)) hm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

private lemma lintegral_ofReal_heatKernel2D_mul {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : Plane2) :
    ∫⁻ y : Plane2, ENNReal.ofReal (TauCeti.heatKernel t (x - y) * TauCeti.heatKernel s y) =
      ENNReal.ofReal (TauCeti.heatKernel (t + s) x) := by
  have hint : Integrable (fun y : Plane2 ↦
      TauCeti.heatKernel t (x - y) * TauCeti.heatKernel s y) := by
    refine ((TauCeti.integrable_heatKernel (E := Plane2) hs).const_mul
      ((4 * π * t) ^ (-(Module.finrank ℝ Plane2 : ℝ) / 2))).mono'
      ((((TauCeti.contDiff_heatKernel (E := Plane2) (k := 0) t).continuous.comp
        (continuous_const.sub continuous_id)).mul
        (TauCeti.contDiff_heatKernel (E := Plane2) (k := 0) s).continuous).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos ht _).le
      (TauCeti.heatKernel_pos hs _).le)]
    exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le ht _) (TauCeti.heatKernel_pos hs _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦
    mul_nonneg (TauCeti.heatKernel_pos ht _).le (TauCeti.heatKernel_pos hs _).le)]
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := Plane2) hs ht) x
  rw [MeasureTheory.convolution_def] at hconv
  congr 1; rw [add_comm t s, ← hconv]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm])

private lemma lintegral_subordinated_heatKernel2D_conv {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hann : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ a t) (hbnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ b s) (x : Plane2) :
    ∫⁻ y : Plane2, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (a t * TauCeti.heatKernel t (x - y)) *
          ENNReal.ofReal (b s * TauCeti.heatKernel s y) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (a t * b s * TauCeti.heatKernel (t + s) x) := by
  have hm_ys (t : ℝ) : Measurable (Function.uncurry fun (y : Plane2) (s : ℝ) ↦
      ENNReal.ofReal (a t * TauCeti.heatKernel t (x - y)) *
        ENNReal.ofReal (b s * TauCeti.heatKernel s y)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_heatKernel2D_uncurry.comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))))).mul
    (ENNReal.measurable_ofReal.comp ((hb.comp measurable_snd).mul
      (measurable_heatKernel2D_uncurry.comp (measurable_snd.prodMk measurable_fst))))
  have hm_yt : Measurable (Function.uncurry fun (y : Plane2) (t : ℝ) ↦
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (a t * TauCeti.heatKernel t (x - y)) *
        ENNReal.ofReal (b s * TauCeti.heatKernel s y)) :=
    ((ENNReal.measurable_ofReal.comp ((ha.comp (measurable_snd.comp measurable_fst)).mul
      (measurable_heatKernel2D_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_const.sub (measurable_fst.comp measurable_fst)))))).mul
      (ENNReal.measurable_ofReal.comp ((hb.comp measurable_snd).mul
        (measurable_heatKernel2D_uncurry.comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_yt.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [lintegral_lintegral_swap (hm_ys t).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  simp_rw [show ∀ y : Plane2,
      ENNReal.ofReal (a t * TauCeti.heatKernel t (x - y)) *
          ENNReal.ofReal (b s * TauCeti.heatKernel s y) =
        ENNReal.ofReal (a t * b s) *
          ENNReal.ofReal (TauCeti.heatKernel t (x - y) * TauCeti.heatKernel s y) from fun y ↦ by
    rw [← ENNReal.ofReal_mul (mul_nonneg (hann t ht) (TauCeti.heatKernel_pos ht _).le),
      ← ENNReal.ofReal_mul (mul_nonneg (hann t ht) (hbnn s hs))]
    congr 1; ring]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_heatKernel2D_mul ht hs x,
    ← ENNReal.ofReal_mul (mul_nonneg (hann t ht) (hbnn s hs))]

private lemma lintegral_Ioi_rpow_neg_half_add {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) * f (t + s) =
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (2 * sqrt w) * f w := by
  have hm1 : Measurable (Function.uncurry fun t s : ℝ ↦
      ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) * f (t + s)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (hf.comp (measurable_fst.add measurable_snd))
  rw [lintegral_lintegral_swap hm1.aemeasurable]
  have hshift : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) * f (t + s) =
        ∫⁻ w in Ioi (0 : ℝ), (Ioo (0 : ℝ) w).indicator
          (fun u ↦ ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) * f w) s := fun s (hs : 0 < s) ↦ by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_right_eq_self _ s,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun w ↦ ?_
    by_cases hsw : s < w
    · simp only [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hsw)),
        indicator_of_mem (mem_Ioi.mpr (hs.trans hsw)),
        indicator_of_mem (show s ∈ Ioo (0 : ℝ) w from ⟨hs, hsw⟩), sub_add_cancel]
    · have hnsub : w - s ∉ Ioi (0 : ℝ) := by simp [mem_Ioi]; linarith
      have hnmem : s ∉ Ioo (0 : ℝ) w := fun h ↦ hsw h.2
      by_cases hw0 : w ∈ Ioi (0 : ℝ)
      · simp [indicator_of_notMem hnsub, indicator_of_mem hw0, indicator_of_notMem hnmem]
      · simp [indicator_of_notMem hnsub, indicator_of_notMem hw0]
  rw [setLIntegral_congr_fun measurableSet_Ioi hshift]
  have hm2 : Measurable (Function.uncurry fun s w : ℝ ↦
      (Ioo (0 : ℝ) w).indicator (fun u ↦ ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) * f w) s) := by
    rw [show (Function.uncurry fun s w : ℝ ↦
        (Ioo (0 : ℝ) w).indicator (fun u ↦ ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) * f w) s) =
        {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (-(1 : ℝ) / 2)) * f p.2) by
      ext ⟨s, w⟩; by_cases h : 0 < s ∧ s < w <;> simp [indicator, mem_Ioo, h]]
    exact ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      (hf.comp measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  have hInt : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2)) (Ioo 0 w) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := w) (r := -(1 : ℝ) / 2)
      (by norm_num)).1).mono_set Ioo_subset_Ioc_self
  have hm_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-(1 : ℝ) / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self, lintegral_mul_const (f w) hm_u,
    ← ofReal_integral_eq_lintegral_ofReal hInt
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ rpow_nonneg hs.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)),
    show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, zero_rpow (by norm_num), sub_zero, ← sqrt_eq_rpow]
  congr 2; ring

end Helpers

/-! ### 2. 2D Modified Helmholtz Resolvent Kernel `G = (1 - Δ)⁻¹` -/

section ResolventKernel2D

/-- The 2D modified Helmholtz resolvent kernel `G = (1 - Δ)⁻¹` on `EuclideanSpace ℝ (Fin 2)`,
defined via heat-kernel subordination `G(x) = ∫_{(0, ∞)} e^{-t} K_t(x) dt`. At `x = 0`, the
integrand `e^{-t} / (4 π t)` is not integrable near `t = 0`, so the Bochner integral diverges and
evaluates to the junk value `0` (`resolventKernel2D_zero`); strict positivity
(`resolventKernel2D_pos`) and the Bessel formula `G(x) = (2π)⁻¹ K₀(‖x‖)`
(`resolventKernel2D_eq_besselK`) are therefore gated by `x ≠ 0`. -/
def resolventKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-t) * TauCeti.heatKernel t x

/-- Definitional formula for `PaperLib.ExponentialPotential.resolventKernel2D`. -/
theorem resolventKernel2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    resolventKernel2D x = ∫ t in Ioi (0 : ℝ), exp (-t) * TauCeti.heatKernel t x := by
  rfl

/-- Totalized value of `resolventKernel2D` at the origin (the subordination integral diverges near
`t = 0`, so the Bochner integral evaluates to `0`). -/
@[simp, grind =]
theorem resolventKernel2D_zero : resolventKernel2D 0 = 0 := by
  rw [resolventKernel2D_def]
  refine integral_undef fun hInt ↦ ?_
  have hIoc : IntegrableOn (fun t : ℝ ↦ exp (-t) * TauCeti.heatKernel t (0 : Plane2))
      (Ioc 0 1) volume :=
    IntegrableOn.mono_set hInt Ioc_subset_Ioi_self
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) volume := by
    refine (hIoc.const_mul (4 * π * exp 1)).mono'
      (measurable_id.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), heatKernel2D_apply, norm_zero, sq, mul_zero,
      neg_zero, zero_div, exp_zero, mul_one, mul_inv]
    have hexp : exp (-1 : ℝ) ≤ exp (-t) := exp_le_exp.mpr (neg_le_neg ht1)
    calc t⁻¹ = (4 * π * exp 1) * (exp (-1 : ℝ) * ((4 * π)⁻¹ * t⁻¹)) := by
          rw [exp_neg]; field_simp [pi_ne_zero, ht0.ne', (exp_pos 1).ne']
      _ ≤ (4 * π * exp 1) * (exp (-t) * ((4 * π)⁻¹ * t⁻¹)) := by gcongr
  have hnot := (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int)
  rcases hnot with h0 | hmem
  · norm_num at h0
  · exact hmem (by simp)

/-- Evenness of the 2D modified Helmholtz resolvent kernel. -/
@[simp, grind =]
theorem resolventKernel2D_neg (x : EuclideanSpace ℝ (Fin 2)) :
    resolventKernel2D (-x) = resolventKernel2D x := by
  simp [resolventKernel2D_def]

/-- Radiality (isotropy) of the 2D modified Helmholtz resolvent kernel. -/
theorem resolventKernel2D_eq_of_norm_eq {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ = ‖y‖) :
    resolventKernel2D x = resolventKernel2D y := by
  simp only [resolventKernel2D_def, TauCeti.heatKernel_apply, h]

/-- Pointwise nonnegativity of the 2D modified Helmholtz resolvent kernel. -/
theorem resolventKernel2D_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ resolventKernel2D x := by
  rw [resolventKernel2D_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
    mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht x).le

/-- Exact modified Bessel representation of the 2D resolvent kernel away from the origin:
for `x ≠ 0`, `G(x) = (2π)⁻¹ K_0(‖x‖)`. -/
theorem resolventKernel2D_eq_besselK {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    resolventKernel2D x = (2 * π)⁻¹ * besselK 0 ‖x‖ := by
  rw [resolventKernel2D_def]
  have hcongr : ∫ t in Ioi (0 : ℝ), exp (-t) * TauCeti.heatKernel t x =
      (4 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ ((0 : ℝ) - 1) * exp (-1 * t - (‖x‖ ^ 2 / 4) / t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [heatKernel2D_apply, mul_inv, zero_sub, rpow_neg_one,
      show exp (-t) * ((4 * π)⁻¹ * t⁻¹ * exp (-‖x‖ ^ 2 / (4 * t))) =
        (4 * π)⁻¹ * (t⁻¹ * (exp (-t) * exp (-‖x‖ ^ 2 / (4 * t)))) by ring, ← exp_add]
    congr 3; field_simp [ht.ne']; ring
  have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hK := integral_rpow_sub_one_mul_exp_sub (ν := 0) (α := 1) (ζ := ‖x‖ ^ 2 / 4) one_pos
    (by positivity)
  rw [zero_div, rpow_zero, mul_one, one_mul, sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg x),
    hsr4, show 2 * (‖x‖ / 2) = ‖x‖ by ring] at hK
  rw [hcongr, hK]; field_simp [pi_ne_zero]; ring

/-- Strict positivity of the 2D modified Helmholtz resolvent kernel away from the origin. -/
theorem resolventKernel2D_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < resolventKernel2D x := by
  rw [resolventKernel2D_eq_besselK hx]
  have hK : 0 < besselK 0 ‖x‖ := besselK_pos 0 (norm_pos_iff.mpr hx)
  positivity

private lemma measurable_resolventKernel2D : Measurable resolventKernel2D := by
  rw [show resolventKernel2D = fun x : Plane2 ↦ ∫ t in Ioi (0 : ℝ),
      Function.uncurry (fun (t : ℝ) (x : Plane2) ↦ exp (-t) * TauCeti.heatKernel t x) (t, x) by
    ext x; exact resolventKernel2D_def x]
  exact (((continuous_exp.comp continuous_neg).measurable.comp measurable_fst).mul
    measurable_heatKernel2D_uncurry).stronglyMeasurable.integral_prod_left.measurable

/-- `L¹` integrability of the 2D modified Helmholtz resolvent kernel on `ℝ²`. -/
theorem integrable_resolventKernel2D : Integrable resolventKernel2D := by
  rw [show resolventKernel2D = fun x : Plane2 ↦ ∫ t in Ioi (0 : ℝ),
      Function.uncurry (fun (t : ℝ) (x : Plane2) ↦ exp (-t) * TauCeti.heatKernel t x) (t, x) by
    ext x; exact resolventKernel2D_def x]
  exact integrable_exp_neg_mul_heatKernel2D_prod.integral_prod_right

/-- The 2D modified Helmholtz resolvent kernel has unit total mass: `∫ G = 1`. -/
@[simp]
theorem integral_resolventKernel2D : ∫ x : EuclideanSpace ℝ (Fin 2), resolventKernel2D x = 1 := by
  simp_rw [resolventKernel2D_def]
  rw [← integral_integral_swap integrable_exp_neg_mul_heatKernel2D_prod,
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [integral_const_mul, TauCeti.integral_heatKernel ht, mul_one]]
  simpa [neg_one_mul] using integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)

/-- `L²` integrability of the 2D modified Helmholtz resolvent kernel on `ℝ²`. -/
theorem integrable_sq_resolventKernel2D :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ resolventKernel2D x ^ 2) := by
  refine ⟨(measurable_resolventKernel2D.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt (x : Plane2) : ‖resolventKernel2D x ^ 2‖ₑ ≤
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-t) * TauCeti.heatKernel t ((0 : Plane2) - x)) *
          ENNReal.ofReal (exp (-s) * TauCeti.heatKernel s x) := by
    have hle : ENNReal.ofReal (resolventKernel2D x) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-t) * TauCeti.heatKernel t x) := by
      rw [resolventKernel2D_def]
      by_cases hInt : IntegrableOn (fun t : ℝ ↦ exp (-t) * TauCeti.heatKernel t x) (Ioi 0) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hInt ((ae_restrict_mem measurableSet_Ioi).mono
          fun t (ht : 0 < t) ↦ mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht x).le)]
      · rw [integral_undef hInt, ENNReal.ofReal_zero]; exact bot_le
    simp only [zero_sub, TauCeti.heatKernel_neg]
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), sq, ENNReal.ofReal_mul (resolventKernel2D_nonneg x),
      ← setLIntegral_mul_setLIntegral (f := fun t ↦ exp (-t) * TauCeti.heatKernel t x)
        (g := fun s ↦ exp (-s) * TauCeti.heatKernel s x)
        (((continuous_exp.comp continuous_neg).measurable).mul
          (measurable_heatKernel2D_uncurry.comp (measurable_id.prodMk measurable_const)))]
    exact mul_le_mul' hle hle
  have hexp_m : Measurable (fun t : ℝ ↦ exp (-t)) := (continuous_exp.comp continuous_neg).measurable
  have hswap := lintegral_subordinated_heatKernel2D_conv (a := fun t ↦ exp (-t))
    (b := fun s ↦ exp (-s)) hexp_m hexp_m (fun _ _ ↦ (exp_pos _).le) (fun _ _ ↦ (exp_pos _).le)
    (0 : Plane2)
  have hbound : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-t) * exp (-s) * TauCeti.heatKernel (t + s) (0 : Plane2)) ≤
      ENNReal.ofReal (8 * π)⁻¹ *
        ((∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 : ℝ) / 2) * exp (-t))) *
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * exp (-s)))) := by
    rw [setLIntegral_mul_setLIntegral (f := fun t ↦ t ^ (-(1 : ℝ) / 2) * exp (-t))
      (g := fun s ↦ s ^ (-(1 : ℝ) / 2) * exp (-s)) ((measurable_id.pow_const _).mul hexp_m),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [heatKernel2D_apply (t + s) (0 : Plane2), norm_zero, sq, mul_zero, neg_zero, zero_div,
      exp_zero, mul_one]
    have hamgm : 2 * sqrt t * sqrt s ≤ t + s := by
      nlinarith [sq_nonneg (sqrt t - sqrt s), sq_sqrt ht.le, sq_sqrt hs.le]
    have hrp : (8 * π * sqrt t * sqrt s)⁻¹ =
        (8 * π)⁻¹ * t ^ (-(1 : ℝ) / 2) * s ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg ht.le, rpow_neg hs.le,
        ← sqrt_eq_rpow, ← sqrt_eq_rpow]
      field_simp [pi_ne_zero, (sqrt_pos.mpr ht).ne', (sqrt_pos.mpr hs).ne']
    have hinv : (4 * π * (t + s))⁻¹ ≤ (8 * π * sqrt t * sqrt s)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [pi_pos])
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by rw [hrp]; ring)
  have hgam : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 : ℝ) / 2) * exp (-t)) < ⊤ := by
    have hInt : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) * exp (-t)) (Ioi 0) volume := by
      simpa [show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring, mul_comm] using
        GammaIntegral_convergent (s := 1 / 2) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  exact (lintegral_mono hpt).trans_lt (hswap.trans_lt (hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hgam hgam))))

/-- **Angular-frequency Fourier transform of the 2D modified Helmholtz resolvent kernel**:
`∫ x, exp (-i ⟪x, ξ⟫) * G(x) = (1 + ‖ξ‖²)⁻¹`. -/
theorem integral_cexp_neg_inner_mul_resolventKernel2D (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (resolventKernel2D x : ℂ) =
      (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hprod := integrable_exp_neg_mul_heatKernel2D_prod
  let F : ℝ → Plane2 → ℂ := fun t x ↦
    Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * ((exp (-t) * TauCeti.heatKernel t x : ℝ) : ℂ)
  have hchar : Continuous (fun p : ℝ × Plane2 ↦ Complex.exp (-(⟪p.2, ξ⟫_ℝ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_snd.inner continuous_const)).neg.mul continuous_const)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine hprod.norm.mono'
      (hchar.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable))
      (.of_forall fun ⟨t, x⟩ ↦ ?_)
    simp only [F, Function.uncurry_apply_pair, norm_mul, Complex.norm_real]
    rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [show ∀ x : Plane2,
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (resolventKernel2D x : ℂ) =
        ∫ t in Ioi (0 : ℝ), F t x from fun x ↦ by
    rw [resolventKernel2D_def, ← integral_complex_ofReal, ← integral_const_mul]]
  rw [← integral_integral_swap hF_int]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫ x : Plane2, F t x = ((exp (-(1 + ‖ξ‖ ^ 2) * t) : ℝ) : ℂ) := fun t (ht : 0 < t) ↦ by
    simp_rw [show ∀ x : Plane2, F t x = ((exp (-t) : ℝ) : ℂ) *
        (Complex.exp (-(⟪x, ξ⟫_ℝ * Complex.I)) • (TauCeti.heatKernel t x : ℂ)) from fun x ↦ by
      simp only [F, Complex.ofReal_mul, smul_eq_mul]
      rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = -(⟪x, ξ⟫_ℝ * Complex.I) by ring]; ring,
      integral_const_mul]
    rw [TauCeti.integral_exp_smul_eq_fourier, TauCeti.fourier_heatKernel ht, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)), mul_pow,
      inv_pow, ← Complex.ofReal_mul, ← exp_add]
    congr 2; field_simp [pi_ne_zero]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]
  congr 1
  have hexp := integral_exp_mul_Ioi (a := -(1 + ‖ξ‖ ^ 2)) (by linarith [sq_nonneg ‖ξ‖]) (0 : ℝ)
  rw [mul_zero, exp_zero, div_neg, neg_div, neg_neg, one_div] at hexp
  exact hexp

end ResolventKernel2D

/-! ### 3. Convolution factorization `K = G * L` and potential comparison -/

section ResolventConvolution

private lemma yukawa2D_eq_subordinated {y : Plane2} (hy : y ≠ 0) :
    exp (-‖y‖) / ‖y‖ = 2 * sqrt π *
      ∫ s in Ioi (0 : ℝ), s ^ (-(1 : ℝ) / 2) * exp (-s) * TauCeti.heatKernel s y := by
  have h3 := integral_rpow_neg_three_halves_exp (α := (1 : ℝ)) (ζ := ‖y‖ ^ 2 / 4) one_pos
    (by positivity)
  have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [div_div_eq_mul_div, mul_comm π 4, sqrt_div (by positivity), sqrt_mul (by norm_num), hsr4,
    sqrt_sq (norm_nonneg y), one_mul, sqrt_div (sq_nonneg _), hsr4, sqrt_sq (norm_nonneg y),
    show -2 * (‖y‖ / 2) = -‖y‖ by ring] at h3
  have hcongr : ∫ s in Ioi (0 : ℝ), s ^ (-(1 : ℝ) / 2) * exp (-s) * TauCeti.heatKernel s y =
      (4 * π)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * exp (-1 * s - ‖y‖ ^ 2 / 4 / s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [heatKernel2D_apply, mul_inv]
    have hsp : s ^ (-(1 : ℝ) / 2) * s⁻¹ = s ^ (-(3 : ℝ) / 2) := by
      rw [← rpow_neg_one, ← rpow_add hs]; congr 1; ring
    rw [show s ^ (-(1 : ℝ) / 2) * exp (-s) * ((4 * π)⁻¹ * s⁻¹ * exp (-‖y‖ ^ 2 / (4 * s))) =
      (4 * π)⁻¹ * ((s ^ (-(1 : ℝ) / 2) * s⁻¹) * (exp (-s) * exp (-‖y‖ ^ 2 / (4 * s)))) by ring,
      hsp, ← exp_add]
    congr 3; field_simp [hs.ne']; ring
  rw [hcongr, h3]
  field_simp [pi_ne_zero, (sqrt_pos.mpr pi_pos).ne', norm_ne_zero_iff.mpr hy]
  rw [sq_sqrt pi_pos.le]; ring

private lemma lintegral_resolventKernel2D_mul_yukawa_pointwise (x : Plane2) :
    ∫⁻ y : Plane2, ENNReal.ofReal (resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)) =
      ENNReal.ofReal (exp (-‖x‖)) := by
  have hae : ∀ᵐ y : Plane2,
      ENNReal.ofReal (resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)) =
        ENNReal.ofReal (2 * sqrt π) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (exp (-t) * TauCeti.heatKernel t (x - y)) *
              ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * exp (-s) * TauCeti.heatKernel s y) := by
    filter_upwards [(volume : Measure Plane2).ae_ne x, (volume : Measure Plane2).ae_ne 0]
      with y hyx hy0
    have hG_int : IntegrableOn (fun t : ℝ ↦ exp (-t) * TauCeti.heatKernel t (x - y))
        (Ioi 0) volume :=
      Integrable.of_integral_ne_zero (resolventKernel2D_pos (sub_ne_zero.mpr hyx.symm)).ne'
    have hL_pos : 0 < exp (-‖y‖) / ‖y‖ := div_pos (exp_pos _) (norm_pos_iff.mpr hy0)
    have hL_sub := yukawa2D_eq_subordinated hy0
    have hL_int : IntegrableOn (fun s : ℝ ↦
        s ^ (-(1 : ℝ) / 2) * exp (-s) * TauCeti.heatKernel s y) (Ioi 0) volume :=
      Integrable.of_integral_ne_zero fun h0 ↦
        hL_pos.ne' (by rw [h0, mul_zero] at hL_sub; exact hL_sub)
    rw [ENNReal.ofReal_mul (resolventKernel2D_nonneg _), resolventKernel2D_def,
      ofReal_integral_eq_lintegral_ofReal hG_int ((ae_restrict_mem measurableSet_Ioi).mono
        fun t (ht : 0 < t) ↦ mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht _).le),
      hL_sub, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hL_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
          mul_nonneg (mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le)
            (TauCeti.heatKernel_pos hs _).le),
      ← mul_assoc, mul_comm _ (ENNReal.ofReal (2 * sqrt π)), mul_assoc,
      ← setLIntegral_mul_setLIntegral (f := fun t ↦ exp (-t) * TauCeti.heatKernel t (x - y))
        (g := fun s ↦ s ^ (-(1 : ℝ) / 2) * exp (-s) * TauCeti.heatKernel s y)
        (((continuous_exp.comp continuous_neg).measurable).mul
          (measurable_heatKernel2D_uncurry.comp (measurable_id.prodMk measurable_const)))]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_subordinated_heatKernel2D_conv (a := fun t ↦ exp (-t))
      (b := fun s ↦ s ^ (-(1 : ℝ) / 2) * exp (-s))
      (continuous_exp.comp continuous_neg).measurable
      ((measurable_id.pow_const _).mul (continuous_exp.comp continuous_neg).measurable)
      (fun _ _ ↦ (exp_pos _).le) (fun s (hs : 0 < s) ↦ by positivity) x]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
        show ENNReal.ofReal (exp (-t) * (s ^ (-(1 : ℝ) / 2) * exp (-s)) *
            TauCeti.heatKernel (t + s) x) =
          ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
            ENNReal.ofReal (exp (-(t + s)) * TauCeti.heatKernel (t + s) x) by
          rw [← ENNReal.ofReal_mul (rpow_nonneg hs.le _)]; congr 1; rw [neg_add, exp_add]; ring,
    lintegral_Ioi_rpow_neg_half_add
      (f := fun w ↦ ENNReal.ofReal (exp (-w) * TauCeti.heatKernel w x))
      (ENNReal.measurable_ofReal.comp (((continuous_exp.comp continuous_neg).measurable).mul
        (measurable_heatKernel2D_uncurry.comp (measurable_id.prodMk measurable_const))))]
  have hstep2 : ∀ w ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (2 * sqrt w) * ENNReal.ofReal (exp (-w) * TauCeti.heatKernel w x) =
        ENNReal.ofReal ((2 * π)⁻¹) *
          ENNReal.ofReal (w ^ (-(1 : ℝ) / 2) * exp (-w - ‖x‖ ^ 2 / (4 * w))) :=
    fun w (hw : 0 < w) ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [heatKernel2D_apply, mul_inv]
      have hwp : sqrt w * w⁻¹ = w ^ (-(1 : ℝ) / 2) := by
        rw [sqrt_eq_rpow, ← rpow_neg_one, ← rpow_add hw]; congr 1; ring
      calc 2 * sqrt w * (exp (-w) * ((4 * π)⁻¹ * w⁻¹ * exp (-‖x‖ ^ 2 / (4 * w))))
          = 2 * (4 * π)⁻¹ * (sqrt w * w⁻¹) * (exp (-w) * exp (-‖x‖ ^ 2 / (4 * w))) := by ring
        _ = (2 * π)⁻¹ * (w ^ (-(1 : ℝ) / 2) * exp (-w - ‖x‖ ^ 2 / (4 * w))) := by
            rw [hwp, ← exp_add, show -w + -‖x‖ ^ 2 / (4 * w) = -w - ‖x‖ ^ 2 / (4 * w) by ring]
            field_simp [pi_ne_zero]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    show 2 * sqrt π * (2 * π)⁻¹ = (sqrt π)⁻¹ by
      field_simp [pi_ne_zero, (sqrt_pos.mpr pi_pos).ne']; rw [sq_sqrt pi_pos.le]]
  have hmW : Measurable (fun w : ℝ ↦ w ^ (-(1 : ℝ) / 2) * exp (-w - ‖x‖ ^ 2 / (4 * w))) :=
    (measurable_id.pow_const _).mul (continuous_exp.measurable.comp
      (measurable_id.neg.sub (measurable_const.div (measurable_const.mul measurable_id))))
  have hIntW : IntegrableOn (fun w : ℝ ↦ w ^ (-(1 : ℝ) / 2) * exp (-w - ‖x‖ ^ 2 / (4 * w)))
      (Ioi 0) volume := by
    refine ((GammaIntegral_convergent (s := 1 / 2) (by norm_num)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mono' hmW.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    rw [Real.norm_of_nonneg (by positivity), show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring,
      show -w - ‖x‖ ^ 2 / (4 * w) = -w + -(‖x‖ ^ 2 / (4 * w)) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (rpow_nonneg hw.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hIntW
    ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  by_cases hx : x = 0
  · subst hx
    rw [show ∫ w in Ioi (0 : ℝ),
          w ^ (-(1 : ℝ) / 2) * exp (-w - ‖(0 : Plane2)‖ ^ 2 / (4 * w)) = Gamma (1 / 2) by
        rw [Gamma_eq_integral (by norm_num)]
        exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
          simp [show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring, mul_comm],
      Gamma_one_half_eq, inv_mul_cancel₀ (sqrt_pos.mpr pi_pos).ne', norm_zero, neg_zero, exp_zero]
  · have h1 := integral_rpow_neg_half_exp (α := (1 : ℝ)) (ζ := ‖x‖ ^ 2 / 4) one_pos (by positivity)
    have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    rw [div_one, one_mul, sqrt_div (sq_nonneg _), hsr4, sqrt_sq (norm_nonneg x),
      show -2 * (‖x‖ / 2) = -‖x‖ by ring] at h1
    rw [setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦
      show w ^ (-(1 : ℝ) / 2) * exp (-w - ‖x‖ ^ 2 / (4 * w)) =
          w ^ (-(1 : ℝ) / 2) * exp (-1 * w - ‖x‖ ^ 2 / 4 / w) by congr 2; field_simp [hw.ne'],
      h1, ← mul_assoc, inv_mul_cancel₀ (sqrt_pos.mpr pi_pos).ne', one_mul]

/-- **2D resolvent-Yukawa convolution identity `K = G * L`**: for every `x ∈ ℝ²`
(including `x = 0`), `exp (-‖x‖) = ∫ y, resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)`. -/
theorem exp_neg_norm_eq_integral_resolventKernel2D_mul (x : EuclideanSpace ℝ (Fin 2)) :
    exp (-‖x‖) =
      ∫ y : EuclideanSpace ℝ (Fin 2), resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖) := by
  have hm : Measurable (fun y : Plane2 ↦ resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)) :=
    (measurable_resolventKernel2D.comp (measurable_const.sub measurable_id)).mul
      ((continuous_exp.comp continuous_norm.neg).measurable.div continuous_norm.measurable)
  have hnn : ∀ y : Plane2, 0 ≤ resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖) :=
    fun y ↦ mul_nonneg (resolventKernel2D_nonneg _) (div_nonneg (exp_pos _).le (norm_nonneg _))
  have hInt : Integrable (fun y : Plane2 ↦ resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ y : Plane2,
        ‖resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)‖ₑ) =
        ∫⁻ y : Plane2, ENNReal.ofReal (resolventKernel2D (x - y) * (exp (-‖y‖) / ‖y‖)) from
      lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hnn y),
      lintegral_resolventKernel2D_mul_yukawa_pointwise x]
    exact ENNReal.ofReal_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hnn)
  rw [lintegral_resolventKernel2D_mul_yukawa_pointwise x] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (exp_pos _).le (integral_nonneg hnn)).mp hof.symm

/-- **`ℝ≥0∞` Tonelli potential factorization `G * (L * μ) = K * μ`** for any `SFinite` measure `μ`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lintegral_resolventKernel2D_mul_yukawa
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ] (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (resolventKernel2D (x - y)) *
          (∫⁻ z : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal (exp (-‖y - z‖)) * (ENNReal.ofReal ‖y - z‖)⁻¹ ∂μ) =
      ∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (exp (-‖x - z‖)) ∂μ := by
  have hm_prod : Measurable (Function.uncurry fun y z : Plane2 ↦
      ENNReal.ofReal (resolventKernel2D (x - y)) *
        (ENNReal.ofReal (exp (-‖y - z‖)) * (ENNReal.ofReal ‖y - z‖)⁻¹)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_resolventKernel2D.comp (measurable_const.sub measurable_fst))).mul
    ((ENNReal.measurable_ofReal.comp (continuous_exp.measurable.comp
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).neg.measurable))).mul
      ((ENNReal.measurable_ofReal.comp
        (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable).inv))
  simp_rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := resolventKernel2D _))]
  rw [lintegral_lintegral_swap hm_prod.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [← lintegral_add_right_eq_self _ z]
  have hae : ∀ᵐ y : Plane2,
      ENNReal.ofReal (resolventKernel2D (x - (y + z))) *
          (ENNReal.ofReal (exp (-‖y + z - z‖)) * (ENNReal.ofReal ‖y + z - z‖)⁻¹) =
        ENNReal.ofReal (resolventKernel2D ((x - z) - y) * (exp (-‖y‖) / ‖y‖)) := by
    filter_upwards [(volume : Measure Plane2).ae_ne 0] with y hy
    rw [add_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm,
      ENNReal.ofReal_mul (resolventKernel2D_nonneg _),
      ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hy), div_eq_mul_inv]
  rw [lintegral_congr_ae hae, lintegral_resolventKernel2D_mul_yukawa_pointwise (x - z)]

/-- For any `W ∈ L²(ℝ²)`, the pointwise convolution integrand `y ↦ G(x - y) * W y` is integrable
at every `x ∈ ℝ²` by Cauchy–Schwarz (`|G W| ≤ (G² + W²) / 2`) and `G ∈ L²(ℝ²)`. -/
theorem integrable_resolventKernel2D_sub_mul_of_integrable_sq
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hWm : AEStronglyMeasurable W volume)
    (hW2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ W y ^ 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ resolventKernel2D (x - y) * W y) := by
  have hG2 : Integrable (fun y : Plane2 ↦ resolventKernel2D (x - y) ^ 2) :=
    integrable_sq_resolventKernel2D.comp_sub_left x
  have hGm : AEStronglyMeasurable (fun y : Plane2 ↦ resolventKernel2D (x - y)) volume :=
    (measurable_resolventKernel2D.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine ((hG2.add hW2).const_mul (1 / 2 : ℝ)).mono' (hGm.mul hWm) (.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (resolventKernel2D_nonneg _)]
  nlinarith [sq_nonneg (resolventKernel2D (x - y) - |W y|), sq_abs (W y)]

/-- Strict positivity of the 2D resolvent potential `G * W` at every point `x` whenever `W ≥ 0`
almost everywhere, `y ↦ G(x - y) * W y` is integrable, and `{y | 0 < W y}` has positive Lebesgue
measure. -/
theorem integral_resolventKernel2D_mul_pos {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hInt : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ resolventKernel2D (x - y) * W y))
    (hnn : ∀ᵐ y : EuclideanSpace ℝ (Fin 2), 0 ≤ W y)
    (hpos : 0 < volume {y : EuclideanSpace ℝ (Fin 2) | 0 < W y}) :
    0 < ∫ y : EuclideanSpace ℝ (Fin 2), resolventKernel2D (x - y) * W y := by
  have hfnn : 0 ≤ᵐ[volume] fun y : Plane2 ↦ resolventKernel2D (x - y) * W y :=
    hnn.mono fun y hy ↦ mul_nonneg (resolventKernel2D_nonneg _) hy
  refine lt_of_le_of_ne (integral_nonneg_of_ae hfnn) fun heq ↦ hpos.ne' ?_
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hfnn hInt).mp heq.symm
  have hWzero : ∀ᵐ y : Plane2, ¬ 0 < W y := by
    filter_upwards [(volume : Measure Plane2).ae_ne x, hzero] with y hyx hy0
    have hWy : W y = 0 :=
      (mul_eq_zero.mp hy0).resolve_left (resolventKernel2D_pos (sub_ne_zero.mpr hyx.symm)).ne'
    linarith
  rwa [ae_iff, show {a : Plane2 | ¬ ¬ 0 < W a} = {y : Plane2 | 0 < W y} by ext y; simp] at hWzero

/-- Strict upper comparison for the 2D resolvent potential: if `J` is bounded, measurable,
satisfies `J ≤ 1` everywhere, and `∃ r₀ ≥ 0, ∀ y, r₀ < ‖y‖ → J y < 1`, then
`∫ y, G(x - y) * J y < 1` for every `x ∈ ℝ²`. -/
theorem integral_resolventKernel2D_mul_lt_one {J : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hJm : AEStronglyMeasurable J volume) (hJbdd : ∀ y, |J y| ≤ M) (hJle : ∀ y, J y ≤ 1)
    (hJlt : ∃ r₀ ≥ 0, ∀ y, r₀ < ‖y‖ → J y < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y : EuclideanSpace ℝ (Fin 2), resolventKernel2D (x - y) * J y < 1 := by
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hJlt
  have hGint : Integrable (fun y : Plane2 ↦ resolventKernel2D (x - y)) :=
    integrable_resolventKernel2D.comp_sub_left x
  have hGJint : Integrable (fun y : Plane2 ↦ resolventKernel2D (x - y) * J y) := by
    refine (hGint.const_mul M).mono' (hGint.aestronglyMeasurable.mul hJm) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (resolventKernel2D_nonneg _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hJbdd y) (resolventKernel2D_nonneg _)
  have heq : (fun y : Plane2 ↦ resolventKernel2D (x - y) * (1 - J y)) =
      fun y ↦ resolventKernel2D (x - y) - resolventKernel2D (x - y) * J y := funext fun y ↦ by ring
  have hWint : Integrable (fun y : Plane2 ↦ resolventKernel2D (x - y) * (1 - J y)) := by
    rw [heq]; exact hGint.sub hGJint
  have hpos_meas : 0 < volume {y : Plane2 | 0 < 1 - J y} := by
    set y₀ : Plane2 := (r₀ + 2) • EuclideanSpace.single 0 1
    have hy₀ : ‖y₀‖ = r₀ + 2 := by
      dsimp [y₀]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), PiLp.norm_single, norm_one, mul_one]
    have hsub : ball y₀ 1 ⊆ {y : Plane2 | 0 < 1 - J y} := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have htri : ‖y₀‖ - ‖y‖ ≤ ‖y - y₀‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y₀ y
      exact sub_pos.mpr (hr₀_lt y (by linarith))
    exact (measure_ball_pos volume y₀ zero_lt_one).trans_le (measure_mono hsub)
  have hdiff_pos := integral_resolventKernel2D_mul_pos hWint
    (.of_forall fun y ↦ sub_nonneg.mpr (hJle y)) hpos_meas
  rw [heq, integral_sub hGint hGJint, integral_sub_left_eq_self resolventKernel2D volume x,
    integral_resolventKernel2D] at hdiff_pos
  linarith

end ResolventConvolution

/-! ### 4. Planar Screened Lévy Jump Density `n(z)` and Fractional-Power Identity -/

section LevyDensity2D

/-- The planar screened Lévy jump density `n(z) = (1 + ‖z‖) exp (-‖z‖) / (2π ‖z‖³)` on
`EuclideanSpace ℝ (Fin 2)`, representing the off-diagonal kernel of `(1 - Δ)^{1/2}`. -/
def levyDensity2D (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + ‖z‖) * exp (-‖z‖) / (2 * π * ‖z‖ ^ 3)

/-- Definitional formula for `PaperLib.ExponentialPotential.levyDensity2D`. -/
theorem levyDensity2D_def (z : EuclideanSpace ℝ (Fin 2)) :
    levyDensity2D z = (1 + ‖z‖) * exp (-‖z‖) / (2 * π * ‖z‖ ^ 3) := by
  rfl

/-- Totalized value of `levyDensity2D` at the origin. -/
@[simp, grind =]
theorem levyDensity2D_zero : levyDensity2D 0 = 0 := by
  simp [levyDensity2D_def]

/-- Evenness of the planar screened Lévy jump density. -/
@[simp, grind =]
theorem levyDensity2D_neg (z : EuclideanSpace ℝ (Fin 2)) :
    levyDensity2D (-z) = levyDensity2D z := by
  simp [levyDensity2D_def]

/-- Radiality (isotropy) of the planar screened Lévy jump density. -/
theorem levyDensity2D_eq_of_norm_eq {z w : EuclideanSpace ℝ (Fin 2)} (h : ‖z‖ = ‖w‖) :
    levyDensity2D z = levyDensity2D w := by
  simp [levyDensity2D_def, h]

/-- Pointwise nonnegativity of the planar screened Lévy jump density. -/
theorem levyDensity2D_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ levyDensity2D z := by
  rw [levyDensity2D_def]; positivity

/-- Strict positivity of the planar screened Lévy jump density away from the origin. -/
theorem levyDensity2D_pos {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    0 < levyDensity2D z := by
  rw [levyDensity2D_def]
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz
  positivity

/-- The planar screened Lévy jump density `n(z)` is integrable on the complement of every ball
`Metric.ball 0 δ` (`δ > 0`) around the origin. -/
theorem integrableOn_levyDensity2D_compl_ball {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn levyDensity2D (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)ᶜ volume := by
  have hexp_int : Integrable (fun z : Plane2 ↦ exp (-‖z‖)) :=
    (Real.integrable_maternCorrelation (E := Plane2) (ν := 1 / 2) (a := 1) (by norm_num)
      one_pos).congr (.of_forall fun z ↦ by rw [maternCorrelation_one_half one_pos z, neg_one_mul])
  have hmeas : Measurable levyDensity2D := by
    rw [show levyDensity2D = fun z : Plane2 ↦ (1 + ‖z‖) * exp (-‖z‖) / (2 * π * ‖z‖ ^ 3) from
      funext levyDensity2D_def]
    exact ((measurable_const.add continuous_norm.measurable).mul
      (continuous_exp.comp continuous_norm.neg).measurable).div
      (measurable_const.mul (continuous_norm.measurable.pow_const 3))
  refine ((hexp_int.integrableOn (s := (ball 0 δ)ᶜ)).const_mul
    ((1 + δ) / (2 * π * δ ^ 3))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.isClosed_compl.measurableSet] with z hz
  have hle : δ ≤ ‖z‖ := by simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hz
  have hnorm : 0 < ‖z‖ := hδ.trans_le hle
  rw [Real.norm_of_nonneg (levyDensity2D_nonneg z), levyDensity2D_def,
    show (1 + ‖z‖) * exp (-‖z‖) / (2 * π * ‖z‖ ^ 3) =
      ((1 + ‖z‖) / (2 * π * ‖z‖ ^ 3)) * exp (-‖z‖) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [show (1 + ‖z‖) / (2 * π * ‖z‖ ^ 3) = (2 * π)⁻¹ * (1 / ‖z‖ ^ 3 + 1 / ‖z‖ ^ 2) by
      field_simp [pi_ne_zero, hnorm.ne'],
    show (1 + δ) / (2 * π * δ ^ 3) = (2 * π)⁻¹ * (1 / δ ^ 3 + 1 / δ ^ 2) by
      field_simp [pi_ne_zero, hδ.ne']]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (one_div_le_one_div_of_le (pow_pos hδ 3) (pow_le_pow_left₀ hδ.le hle 3))
      (one_div_le_one_div_of_le (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le hle 2))) (by positivity)

/-- Exponential subordination representation of the planar screened Lévy jump density: for `z ≠ 0`,
`levyDensity2D z = (8π√π)⁻¹ ∫_{(0, ∞)} exp (-t - ‖z‖² / (4t)) t^(-5/2) dt`. -/
theorem levyDensity2D_eq_integral_exp {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    levyDensity2D z = (8 * π * sqrt π)⁻¹ *
      ∫ t in Ioi (0 : ℝ), exp (-t - ‖z‖ ^ 2 / (4 * t)) * t ^ (-(5 : ℝ) / 2) := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hK := integral_rpow_sub_one_mul_exp_sub (ν := -(3 / 2 : ℝ)) (α := 1) (ζ := ‖z‖ ^ 2 / 4)
    one_pos (by positivity)
  rw [show -(3 / 2 : ℝ) - 1 = -(5 : ℝ) / 2 by ring, div_one, one_mul, sqrt_div (sq_nonneg _),
    sqrt_sq hnorm.le, hsr4, show 2 * (‖z‖ / 2) = ‖z‖ by ring, besselK_neg_left,
    besselK_three_halves hnorm] at hK
  rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
    show exp (-t - ‖z‖ ^ 2 / (4 * t)) * t ^ (-(5 : ℝ) / 2) =
      t ^ (-(5 : ℝ) / 2) * exp (-1 * t - ‖z‖ ^ 2 / 4 / t) by
      rw [mul_comm]; congr 2; field_simp [ht.ne'],
    hK, levyDensity2D_def]
  have hpow : (‖z‖ ^ 2 / 4) ^ (-(3 / 2 : ℝ) / 2) = 2 * sqrt 2 * (‖z‖ * sqrt ‖z‖)⁻¹ := by
    rw [show (‖z‖ ^ 2 / 4) = (‖z‖ / 2) ^ (2 : ℝ) by rw [rpow_two]; ring,
      ← rpow_mul (by positivity), show (2 : ℝ) * (-(3 / 2 : ℝ) / 2) = -(3 / 2 : ℝ) by ring,
      rpow_neg (by positivity), div_rpow hnorm.le zero_le_two, inv_div,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add two_pos, rpow_one, ← sqrt_eq_rpow,
      rpow_add hnorm, rpow_one, ← sqrt_eq_rpow, div_eq_mul_inv]
  rw [hpow, sqrt_div pi_pos.le, sqrt_mul zero_le_two]
  field_simp [pi_ne_zero, hnorm.ne', (sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne',
    (sqrt_pos.mpr hnorm).ne']
  rw [sq_sqrt hnorm.le]; ring

/-- Heat-kernel subordination representation of the planar screened Lévy jump density: for `z ≠ 0`,
`levyDensity2D z = (2√π)⁻¹ ∫_{(0, ∞)} t^(-3/2) e^{-t} K_t(z) dt`. -/
theorem levyDensity2D_eq_integral_heatKernel {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    levyDensity2D z = (2 * sqrt π)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * exp (-t) * TauCeti.heatKernel t z := by
  rw [levyDensity2D_eq_integral_exp hz]
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * exp (-t) * TauCeti.heatKernel t z =
      (4 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), exp (-t - ‖z‖ ^ 2 / (4 * t)) * t ^ (-(5 : ℝ) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [heatKernel2D_apply, mul_inv]
    have htp : t ^ (-(3 : ℝ) / 2) * t⁻¹ = t ^ (-(5 : ℝ) / 2) := by
      rw [← rpow_neg_one, ← rpow_add ht]; congr 1; ring
    calc t ^ (-(3 : ℝ) / 2) * exp (-t) * ((4 * π)⁻¹ * t⁻¹ * exp (-‖z‖ ^ 2 / (4 * t)))
        = (4 * π)⁻¹ * ((exp (-t) * exp (-‖z‖ ^ 2 / (4 * t))) * (t ^ (-(3 : ℝ) / 2) * t⁻¹)) := by
            ring
      _ = (4 * π)⁻¹ * (exp (-t - ‖z‖ ^ 2 / (4 * t)) * t ^ (-(5 : ℝ) / 2)) := by
            rw [htp, ← exp_add, show -t + -‖z‖ ^ 2 / (4 * t) = -t - ‖z‖ ^ 2 / (4 * t) by ring]
  rw [hcongr, ← mul_assoc]; congr 1
  field_simp [pi_ne_zero, (sqrt_pos.mpr pi_pos).ne']; ring

/-- **Scalar fractional-power subordination identity**: for every `0 ≤ τ`,
`√τ = (2√π)⁻¹ ∫_{(0, ∞)} (1 - e^{-τ t}) t^(-3/2) dt`. -/
theorem sqrt_eq_integral_one_sub_exp {τ : ℝ} (hτ : 0 ≤ τ) :
    sqrt τ = (2 * sqrt π)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (1 - exp (-τ * t)) * t ^ (-(3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · simp
  · let g1 : ℝ → ℝ := fun t ↦ (1 - exp (-τ * t)) * t ^ (-(3 : ℝ) / 2)
    let g2 : ℝ → ℝ := fun t ↦ 2 * τ * (t ^ (-(1 : ℝ) / 2) * exp (-τ * t))
    let F : ℝ → ℝ := fun t ↦ if t = 0 then 0 else -2 * (1 - exp (-τ * t)) * t ^ (-(1 : ℝ) / 2)
    have hF_eq : ∀ t > 0, F t = -2 * (1 - exp (-τ * t)) * t ^ (-(1 : ℝ) / 2) :=
      fun t ht ↦ by simp [F, ht.ne']
    have hF_norm : ∀ {t : ℝ}, 0 < t → ‖F t‖ = 2 * (1 - exp (-τ * t)) * t ^ (-(1 : ℝ) / 2) :=
      fun {t} ht ↦ by
        rw [hF_eq t ht, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
          abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))),
          abs_of_nonneg (rpow_nonneg ht.le _)]
    have hg1_int : IntegrableOn g1 (Ioi 0) volume := by
      rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
      have hm1 : Measurable g1 :=
        (measurable_const.sub (continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).mul (measurable_id.pow_const _)
      refine IntegrableOn.union
        ((((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 : ℝ) / 2)
          (by norm_num)).1).const_mul τ).mono' hm1.aestronglyMeasurable ?_)
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one).mono'
          hm1.aestronglyMeasurable ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htpos : 0 < t := ht.1
        dsimp only [g1]
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
          (rpow_nonneg htpos.le _))]
        calc (1 - exp (-τ * t)) * t ^ (-(3 : ℝ) / 2)
            ≤ (τ * t) * t ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_right
              (by linarith [add_one_le_exp (-τ * t)]) (rpow_nonneg htpos.le _)
          _ = τ * t ^ (-(1 : ℝ) / 2) := by
              rw [mul_assoc, mul_comm t, ← rpow_add_one htpos.ne']; congr 2; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have htpos : 0 < t := zero_lt_one.trans ht
        dsimp only [g1]
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
          (rpow_nonneg htpos.le _))]
        exact mul_le_of_le_one_left (rpow_nonneg htpos.le _) (by linarith [exp_pos (-τ * t)])
    have hg2_val : ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * exp (-τ * t) = sqrt π / sqrt τ := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        show t ^ (-(1 : ℝ) / 2) * exp (-τ * t) = t ^ ((1 / 2 : ℝ) - 1) * exp (-(τ * t)) by
          rw [show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring, neg_mul],
        integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := τ) (by norm_num) hτpos,
        Gamma_one_half_eq, ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one, div_eq_mul_inv, one_mul,
        mul_comm, ← div_eq_mul_inv]
    have hg2_int : IntegrableOn g2 (Ioi 0) volume :=
      (Integrable.of_integral_ne_zero (by rw [hg2_val]; positivity)).const_mul (2 * τ)
    have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (g1 t - g2 t) t := fun t (ht : 0 < t) ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -τ * s) (-τ) t := by
        simpa using (hasDerivAt_id t).const_mul (-τ)
      have hexp := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).congr_deriv
        (show 0 - exp (-τ * t) * -τ = τ * exp (-τ * t) by ring)
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2))
          (-(1 : ℝ) / 2 * t ^ (-(3 : ℝ) / 2)) t :=
        (hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')).congr_deriv (by congr 2; ring)
      exact (((hexp.const_mul (-2)).mul hpow).congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun s hs ↦ hF_eq s hs)).congr_deriv (by dsimp [g1, g2]; ring)
    have htop : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * t ^ (-(1 : ℝ) / 2)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hF_norm ht]
        have h1 : 1 - exp (-τ * t) ≤ 1 := by linarith [exp_pos (-τ * t)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (rpow_nonneg ht.le _)).trans_eq (by ring)
      · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
        |>.congr fun t ↦ by rw [neg_div]
    have hbot : ContinuousWithinAt F (Ici 0) 0 := by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto F (𝓝[>] 0) (𝓝 (F 0)); rw [show F 0 = 0 by simp [F]]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * τ * t ^ (1 / 2 : ℝ))
        (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_) ?_
      · rw [hF_norm ht]
        calc 2 * (1 - exp (-τ * t)) * t ^ (-(1 : ℝ) / 2)
            ≤ 2 * (τ * t) * t ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-τ * t)]) zero_le_two)
              (rpow_nonneg ht.le _)
          _ = 2 * τ * t ^ (1 / 2 : ℝ) := by
              rw [show 2 * (τ * t) * t ^ (-(1 : ℝ) / 2) = 2 * τ * (t ^ (-(1 : ℝ) / 2) * t) by ring,
                ← rpow_add_one ht.ne']; congr 2; ring
      · have hrp : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).mono_left
            nhdsWithin_le_nhds |>.trans (by rw [zero_rpow (by norm_num)])
        simpa using hrp.const_mul (2 * τ)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hbot hF_deriv (hg1_int.sub hg2_int) htop
    rw [integral_sub hg1_int hg2_int] at hftc
    simp only [F, ↓reduceIte, sub_self] at hftc
    have h12 : ∫ t in Ioi (0 : ℝ), g1 t = ∫ t in Ioi (0 : ℝ), g2 t := by linarith
    have hg2_eq : ∫ t in Ioi (0 : ℝ), g2 t = 2 * sqrt π * sqrt τ := by
      dsimp only [g2]; rw [integral_const_mul, hg2_val]
      field_simp [(sqrt_pos.mpr hτpos).ne']; rw [sq_sqrt hτpos.le]
    change sqrt τ = (2 * sqrt π)⁻¹ * ∫ t in Ioi (0 : ℝ), g1 t
    rw [h12, hg2_eq, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end LevyDensity2D

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness: the 2D resolvent kernel is strictly positive at the first
standard basis vector `e₀ ∈ ℝ²`. -/
private theorem resolventKernel2D_pos_witness :
    0 < resolventKernel2D (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  resolventKernel2D_pos fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0

/-- Concrete non-vacuity witness: the planar screened Lévy jump density is strictly positive at
the first standard basis vector `e₀ ∈ ℝ²`. -/
private theorem levyDensity2D_pos_witness :
    0 < levyDensity2D (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  levyDensity2D_pos fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0

/-- Concrete non-vacuity witness for `integral_resolventKernel2D_mul_lt_one`: convolving `G` with
`y ↦ exp (-‖y‖)` is strictly less than `1` everywhere on `ℝ²`. -/
theorem integral_resolventKernel2D_mul_exp_neg_norm_lt_one (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y : EuclideanSpace ℝ (Fin 2), resolventKernel2D (x - y) * exp (-‖y‖) < 1 :=
  integral_resolventKernel2D_mul_lt_one (M := 1)
    (continuous_exp.comp continuous_norm.neg).aestronglyMeasurable
    (fun y ↦ by
      dsimp only [Function.comp_apply, Pi.neg_apply]
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg y)))
    (fun y ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg y)))
    ⟨0, le_rfl, fun _ hy ↦ exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)⟩ x

end Witnesses

end PaperLib.ExponentialPotential

end
