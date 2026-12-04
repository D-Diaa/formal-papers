module

public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P3.BLineSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.Duality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional `b`-Line Paley–Wiener Splitting, Decay Bounds, and Derivative Evaluations

This module builds on `BLineSpace` to establish the holomorphic Paley–Wiener splitting and
continuous derivative point-evaluation calculus on the one-dimensional `b`-line Hardy–Sobolev
Hilbert space `W_b^{2N, 2}(ℝ_{>0})`:

- For `a > 1`, `b : ℝ`, `N : ℕ`, and `φ ∈ W_b^{2N, 2}(ℝ_{>0})`, the upper-cutoff Mellin integral
  `M_a(φ)(s) = ∫_{(1/a, ∞)} φ(t) t^s dt/t` is holomorphic on `ℂ_{<b} = {s ∈ ℂ | Re s < b}` and
  splits canonically as `M_a(φ)(s) = u₁(s) + u₂(s)`, where:
  * `u₁(s) = ∫_{(1, ∞)} φ(t) t^s dt/t` is holomorphic on `ℂ_{<b}`, with all derivatives
    `0 ≤ m ≤ N` belonging to the shifted half-plane Hardy space `H²(ℂ_{<b})` via
    `Complex.halfPlaneLaplaceExt` (giving vertical-line `L²` integrability with uniform bound
    `≤ ‖φ‖²`).
  * `u₂(s) = ∫_{[1/a, 1]} φ(t) t^s dt/t` is entire on `ℂ`, belongs to `H²(ℂ_{>b})` with all its
    derivatives, and obeys both the exact shifted decay bound on `{s | b < s.re}` and the
    unshifted bound `‖u₂(s)‖ ≤ C · ((1 - a^{-2 Re s}) / (2 Re s))^{1/2}` on `{s | 0 < s.re}`.
- For every `z ∈ ℂ_{<b}` and `0 ≤ m ≤ N`, the derivative evaluation functional
  `δ_z^{(m)} : W_b^{2N, 2}(ℝ_{>0}) →L[ℂ] ℂ` is continuous and satisfies
  `δ_z^{(m)}(φ) = iteratedDeriv m (bLineMellinUpper a φ) z = ∫_{(1/a, ∞)} φ(t) (log t)^m t^z dt/t`.

## Main declarations

- `MeasureTheory.bLineMellinSplitLeft`, `MeasureTheory.bLineMellinSplitRight`,
  `MeasureTheory.bLineMellinUpper`, `MeasureTheory.bLineMellinUpper_eq_splitLeft_add_splitRight`:
  canonical decomposition `M_a(φ) = u₁ + u₂` on `ℂ_{<b}`.
- `MeasureTheory.differentiableOn_bLineMellinSplitLeft`,
  `MeasureTheory.iteratedDeriv_bLineMellinSplitLeft`,
  `MeasureTheory.isInHalfPlaneHardy_bLineMellinSplitLeft_deriv`,
  `MeasureTheory.integrable_sq_norm_iteratedDeriv_bLineMellinSplitLeft_vertical`: holomorphicity,
  derivatives, and shifted half-plane Hardy-space membership of `u₁`.
- `MeasureTheory.differentiable_bLineMellinSplitRight`,
  `MeasureTheory.iteratedDeriv_bLineMellinSplitRight`,
  `MeasureTheory.isInHalfPlaneHardy_bLineMellinSplitRight_deriv`,
  `MeasureTheory.norm_bLineMellinSplitRight_le_shifted`,
  `MeasureTheory.norm_bLineMellinSplitRight_le`: entirety, right half-plane Hardy membership, and
  explicit `((1 - a^{-2 Re s}) / (2 Re s))^{1/2}` decay bounds for `u₂`.
- `MeasureTheory.differentiableOn_bLineMellinUpper`, `MeasureTheory.iteratedDeriv_bLineMellinUpper`,
  `MeasureTheory.bLineMellinEvalCLM`, `MeasureTheory.bLineMellinEvalCLM_apply`,
  `MeasureTheory.bLineMellinEvalCLM_eq_iteratedDeriv`: holomorphicity and continuous derivative
  evaluation functionals on `W_b^{2N, 2}(ℝ_{>0})`.

## Source correspondence

One-dimensional Paley–Wiener splitting, decay estimates, and point-evaluation derivative calculus
for Corollary 9.2.1.6 and Corollary 9.2.1.7.
-/

public section

open Filter MeasureTheory Set Real Complex Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Private measurability and change-of-variables helpers -/

section Helpers

private lemma measurableEmbedding_real_exp : MeasurableEmbedding Real.exp :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
    Real.expOrderIso.toHomeomorph.measurableEmbedding

private lemma aestronglyMeasurable_comp_exp_of_bLine {b : ℝ} {N : ℕ} (φ : BLineSobolevL2 b N) :
    AEStronglyMeasurable (fun x : ℝ ↦ φ (Real.exp x)) volume := by
  have h1 : AEStronglyMeasurable (φ : ℝ → ℂ) (Measure.map Real.exp volume) := by
    rw [TauCeti.map_volume_exp]
    exact (Lp.aestronglyMeasurable φ).mono_ac (multHaar_ac_bLineSobolevMeasure b N)
  exact h1.comp_quasiMeasurePreserving
    ⟨Real.continuous_exp.measurable.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩

private lemma integral_mul_le_rpow_half {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ t : ℝ, f t * g t ∂μ‖ ≤
      (∫ t : ℝ, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ t : ℝ, ‖g t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h1 : ‖∫ t : ℝ, f t * g t ∂μ‖ ≤ ∫ t : ℝ, ‖f t‖ * ‖g t‖ ∂μ :=
    (norm_integral_le_integral_norm (f := fun t ↦ f t * g t)).trans_eq
      (integral_congr_ae (ae_of_all μ fun t ↦ norm_mul (f t) (g t)))
  have hfnorm : MemLp (fun t ↦ ‖f t‖) 2 μ := hf.norm
  have hgnorm : MemLp (fun t ↦ ‖g t‖) 2 μ := hg.norm
  have hinner : ∫ t : ℝ, ‖f t‖ * ‖g t‖ ∂μ = ⟪hfnorm.toLp _, hgnorm.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfnorm.coeFn_toLp, hgnorm.coeFn_toLp] with t ht1 ht2
    simp [ht1, ht2, RCLike.inner_apply, mul_comm]
  have hnorm_eq : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 μ),
      ‖hu.toLp u‖ ^ 2 = ∫ t : ℝ, u t ^ 2 ∂μ := fun hu ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun t ht ↦ by simp [ht, sq])
  refine h1.trans <| (le_of_eq_of_le hinner (real_inner_le_norm _ _)).trans_eq ?_
  rw [← Real.sqrt_sq (norm_nonneg (hfnorm.toLp _)), ← Real.sqrt_sq (norm_nonneg (hgnorm.toLp _)),
    hnorm_eq hfnorm, hnorm_eq hgnorm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private lemma preimage_exp_Icc_inv_one {a : ℝ} (ha : 1 < a) :
    Real.exp ⁻¹' Icc a⁻¹ (1 : ℝ) = Icc (-Real.log a) 0 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  ext u
  simp only [mem_preimage, mem_Icc, Real.exp_le_one_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := Real.log_le_log (inv_pos.mpr ha0) h1
    rwa [Real.log_inv, Real.log_exp] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_neg, Real.exp_log ha0] at this

private lemma rpow_sq_eq_rpow_two_mul {t x : ℝ} (ht : 0 < t) :
    (t ^ x) ^ (2 : ℕ) = t ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Nat.cast_ofNat, mul_comm]

private lemma hasDerivAt_halfPlaneLaplace_of_memLp {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (Complex.halfPlaneLaplace σ)
      (∫ x in Ioi (0 : ℝ), -(x : ℂ) * σ x * Complex.exp (-z₀ * (x : ℂ))) z₀ := by
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.exp (-((z₀.re / 2 : ℝ) : ℂ) * (t : ℂ))
  have hw_norm : ∀ {t : ℝ}, 0 < t → ‖w t‖ = t * Real.exp (-(z₀.re / 2) * t) := fun ht ↦ by
    simp [w, Real.norm_of_nonneg ht.le, Complex.norm_exp]
  have hw_mem : MemLp w 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))]
    refine ((integrableOn_exp_mul_Ioi (a := -(z₀.re / 2)) (by linarith) 0).const_mul
      ((4 / z₀.re) ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht_le : t ≤ (4 / z₀.re) * Real.exp ((z₀.re / 4) * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hz₀]; linarith [Real.add_one_le_exp ((z₀.re / 4) * t)]
    have ht2 : t ^ 2 ≤ (4 / z₀.re) ^ 2 * Real.exp ((z₀.re / 2) * t) :=
      (pow_le_pow_left₀ ht.le ht_le 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
    rw [Real.norm_of_nonneg (sq_nonneg _), hw_norm ht, mul_pow, ← Real.exp_nat_mul]
    exact (mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z t ↦ σ t * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t ↦ -(t : ℂ) * σ t * Complex.exp (-z * (t : ℂ)))
    (bound := fun t ↦ ‖σ t‖ * ‖w t‖) (Metric.ball_mem_nhds z₀ (half_pos hz₀))
    (Eventually.of_forall fun _ ↦
      hσ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (Complex.integrableOn_mul_exp_neg_of_memLp hσ (Complex.mem_openRightHalfPlane_iff.mpr hz₀))
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    (by simpa [norm_mul] using (hσ.integrable_mul hw_mem).norm) ?_
  · exact hderiv.2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) z hz ↦ ?_
    have hre : z₀.re / 2 < z.re := by
      have h := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
      simp only [sub_re] at h; linarith [(abs_lt.mp h).1]
    rw [show ‖-(t : ℂ) * σ t * Complex.exp (-z * (t : ℂ))‖ =
        t * ‖σ t‖ * Real.exp (-z.re * t) by
      simp [Real.norm_of_nonneg ht0.le, Complex.norm_exp], hw_norm ht0]
    have hexp := Real.exp_le_exp.mpr (by nlinarith : -z.re * t ≤ -(z₀.re / 2) * t)
    nlinarith [mul_nonneg ht0.le (norm_nonneg (σ t))]
  · refine ae_of_all _ fun t z _ ↦ ?_
    have hd : HasDerivAt (fun z ↦ Complex.exp (-z * (t : ℂ)))
        (-(t : ℂ) * Complex.exp (-z * (t : ℂ))) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    simpa [mul_assoc, mul_left_comm] using hd.const_mul (σ t)

end Helpers

/-! ### Left half-plane Mellin piece `u₁(s) = ∫_{(1, ∞)} φ(t) t^s dt/t` -/

section LeftSplitting

/-- The upper-tail Mellin integral `u₁(s) = ∫_{(1, ∞)} φ(t) t^s dt/t`, holomorphic on `ℂ_{<b}`
for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineMellinSplitLeft (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), φ t * (t : ℂ) ^ s ∂TauCeti.multHaar

/-- The compact-interval Mellin integral `u₂(s) = ∫_{[1/a, 1]} φ(t) t^s dt/t`, entire on `ℂ`
for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})` and `a > 1`. -/
noncomputable def bLineMellinSplitRight (a : ℝ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (t : ℂ) ^ s ∂TauCeti.multHaar

/-- Full Mellin integral on `(1/a, ∞)`: `M_a(φ)(s) = ∫_{(1/a, ∞)} φ(t) t^s dt/t`. -/
noncomputable def bLineMellinUpper (a : ℝ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi a⁻¹, φ t * (t : ℂ) ^ s ∂TauCeti.multHaar

/-- `bLineMellinSplitLeft` vanishes on the zero function. -/
@[simp]
theorem bLineMellinSplitLeft_zero (s : ℂ) : bLineMellinSplitLeft 0 s = 0 := by
  simp [bLineMellinSplitLeft]

/-- `bLineMellinSplitRight` vanishes on the zero function. -/
@[simp]
theorem bLineMellinSplitRight_zero (a : ℝ) (s : ℂ) : bLineMellinSplitRight a 0 s = 0 := by
  simp [bLineMellinSplitRight]

/-- `bLineMellinUpper` vanishes on the zero function. -/
@[simp]
theorem bLineMellinUpper_zero (a : ℝ) (s : ℂ) : bLineMellinUpper a 0 s = 0 := by
  simp [bLineMellinUpper]

/-- Exact multiplicative integral of `t ^ (2 * σ)` over `[1/a, 1]` for `a > 1` and `σ > 0`:
`∫_{[1/a, 1]} t^{2σ} dt/t = (1 - a^{-2σ}) / (2σ)`. -/
theorem integral_Icc_rpow_multHaar {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ) :
    ∫ t in Icc a⁻¹ (1 : ℝ), t ^ (2 * σ) ∂TauCeti.multHaar =
      (1 - a ^ (-2 * σ)) / (2 * σ) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  rw [← TauCeti.map_volume_exp, measurableEmbedding_real_exp.setIntegral_map,
    preimage_exp_Icc_inv_one ha, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hlog_pos.le)]
  have hfn : ∀ u : ℝ, (Real.exp u) ^ (2 * σ) = Real.exp ((2 * σ) * u) := fun u ↦ by
    rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
  simp_rw [hfn]
  have h2σ : 2 * σ ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.uIcc (-Real.log a) 0,
      HasDerivAt (fun x : ℝ ↦ Real.exp ((2 * σ) * x) / (2 * σ)) (Real.exp ((2 * σ) * u)) u := by
    intro u _
    have h1 := ((hasDerivAt_id u).const_mul (2 * σ)).exp.div_const (2 * σ)
    have h2 : Real.exp ((2 * σ) * u) * (2 * σ) / (2 * σ) = Real.exp ((2 * σ) * u) := by
      field_simp [h2σ]
    simpa [mul_one, h2] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  rw [mul_zero, Real.exp_zero, show (2 * σ) * -Real.log a = Real.log a * (-2 * σ) by ring,
    ← Real.rpow_def_of_pos ha0, sub_div]

/-- Logarithmic-weighted `L²` membership on `(0, ∞)`: for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})` and
every `m ≤ N`, `x ↦ e^{bx} x^m φ(e^x)` belongs to `MemLp · 2 (volume.restrict (Ioi 0))`. -/
theorem memLp_bLineLogPullback_Ioi {b : ℝ} {m N : ℕ} (hm : m ≤ N) (φ : BLineSobolevL2 b N) :
    MemLp (fun x : ℝ ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (aestronglyMeasurable_comp_exp_of_bLine φ).restrict
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint_full : Integrable
      (fun x : ℝ ↦ ‖φ (Real.exp x)‖ ^ 2 * bLineSobolevWeight b N (Real.exp x)) volume := by
    have h := integrable_norm_sq_mul_bLineSobolevWeight b N φ
    rw [← TauCeti.map_volume_exp] at h
    exact (measurableEmbedding_real_exp.integrable_map_iff).mp h
  refine hint_full.integrableOn.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm m 2,
    Nat.cast_ofNat, mul_comm _ (‖φ _‖ ^ 2)]
  have hdom := rpow_mul_log_pow_le_bLineSobolevWeight b hm (Real.exp_pos x)
  rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp,
    show x * (2 * b) = 2 * (b * x) by ring] at hdom
  exact mul_le_mul_of_nonneg_left hdom (sq_nonneg _)

/-- Squared `L²(0, ∞)` norm bound for the logarithmic pullback of `φ ∈ W_b^{2N, 2}(ℝ_{>0})`:
for `0 ≤ m ≤ N`, `∫_{(0, ∞)} ‖e^{bx} x^m φ(e^x)‖^2 dx ≤ ‖φ‖^2`. -/
theorem integral_sq_norm_bLineLogPullback_Ioi_le {b : ℝ} {m N : ℕ} (hm : m ≤ N)
    (φ : BLineSobolevL2 b N) :
    ∫ x in Ioi (0 : ℝ), ‖((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)‖ ^ 2 ≤
      ‖φ‖ ^ 2 := by
  have hint_full : Integrable
      (fun x : ℝ ↦ ‖φ (Real.exp x)‖ ^ 2 * bLineSobolevWeight b N (Real.exp x)) volume := by
    have h := integrable_norm_sq_mul_bLineSobolevWeight b N φ
    rw [← TauCeti.map_volume_exp] at h
    exact (measurableEmbedding_real_exp.integrable_map_iff).mp h
  have hmem := memLp_bLineLogPullback_Ioi hm φ
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ ‖((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)‖ ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  calc ∫ x in Ioi (0 : ℝ), ‖((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)‖ ^ 2
      ≤ ∫ x in Ioi (0 : ℝ), ‖φ (Real.exp x)‖ ^ 2 * bLineSobolevWeight b N (Real.exp x) := by
        refine setIntegral_mono_on hint_lhs hint_full.integrableOn measurableSet_Ioi fun x _ ↦ ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          ← Real.exp_nat_mul, ← pow_mul, mul_comm m 2, Nat.cast_ofNat, mul_comm _ (‖φ _‖ ^ 2)]
        have hdom := rpow_mul_log_pow_le_bLineSobolevWeight b hm (Real.exp_pos x)
        rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp,
          show x * (2 * b) = 2 * (b * x) by ring] at hdom
        exact mul_le_mul_of_nonneg_left hdom (sq_nonneg _)
    _ ≤ ∫ x : ℝ, ‖φ (Real.exp x)‖ ^ 2 * bLineSobolevWeight b N (Real.exp x) :=
        setIntegral_le_integral hint_full
          (ae_of_all _ fun x ↦
            mul_nonneg (sq_nonneg _) (bLineSobolevWeight_pos b N (Real.exp_pos x)).le)
    _ = ‖φ‖ ^ 2 := by
        rw [norm_sq_bLineSobolevL2 b N φ, ← TauCeti.map_volume_exp,
          measurableEmbedding_real_exp.integral_map]

/-- Exact Laplace-transform representation of the `(1, ∞)` Mellin integral and its logarithmic
moments: for every `φ : ℝ → ℂ` and `s : ℂ`,
`∫_{(1, ∞)} φ(t) (log t)^m t^s dt/t = halfPlaneLaplace (fun x ↦ e^{bx} x^m φ(e^x)) (b - s)`. -/
theorem setIntegral_Ioi_one_log_pow_mul_cpow_eq_halfPlaneLaplace (b : ℝ) (m : ℕ)
    (φ : ℝ → ℂ) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar =
      Complex.halfPlaneLaplace
        (fun x : ℝ ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)) ((b : ℂ) - s) := by
  have hpre : Real.exp ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp [Real.one_lt_exp_iff]
  rw [← TauCeti.map_volume_exp, measurableEmbedding_real_exp.setIntegral_map, hpre,
    Complex.halfPlaneLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have hcpow : ((Real.exp x : ℝ) : ℂ) ^ s = Complex.exp (s * (x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]
  rw [Real.log_exp, hcpow, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow,
    Complex.ofReal_mul]
  calc φ (Real.exp x) * (x : ℂ) ^ m * Complex.exp (s * (x : ℂ))
      = (x : ℂ) ^ m * φ (Real.exp x) *
          (Complex.exp ((b : ℂ) * (x : ℂ)) * Complex.exp (-((b : ℂ) - s) * (x : ℂ))) := by
        rw [← Complex.exp_add]
        have hexp : s * (x : ℂ) = (b : ℂ) * (x : ℂ) + -((b : ℂ) - s) * (x : ℂ) := by ring
        rw [hexp]; ring
    _ = Complex.exp ((b : ℂ) * (x : ℂ)) * (x : ℂ) ^ m * φ (Real.exp x) *
          Complex.exp (-((b : ℂ) - s) * (x : ℂ)) := by ring

/-- Specialized Laplace representation for `bLineMellinSplitLeft`:
`bLineMellinSplitLeft φ s = halfPlaneLaplace (fun x ↦ e^{bx} φ(e^x)) (b - s)`. -/
theorem bLineMellinSplitLeft_eq_halfPlaneLaplace (b : ℝ) (φ : ℝ → ℂ) (s : ℂ) :
    bLineMellinSplitLeft φ s =
      Complex.halfPlaneLaplace (fun x : ℝ ↦ (Real.exp (b * x) : ℂ) * φ (Real.exp x))
        ((b : ℂ) - s) := by
  simpa [bLineMellinSplitLeft] using
    setIntegral_Ioi_one_log_pow_mul_cpow_eq_halfPlaneLaplace b 0 φ s

/-- Integrability of `t ↦ φ t * (log t)^m * t^s` on `(1, ∞)` with respect to `TauCeti.multHaar`
for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})`, `m ≤ N`, and `s.re < b`. -/
theorem integrableOn_Ioi_one_log_pow_mul_cpow {b : ℝ} {m N : ℕ} (hm : m ≤ N)
    (φ : BLineSobolevL2 b N) {s : ℂ} (hs : s.re < b) :
    IntegrableOn (fun t : ℝ ↦ φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s) (Ioi (1 : ℝ))
      TauCeti.multHaar := by
  have hpre : Real.exp ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp [Real.one_lt_exp_iff]
  rw [← integrable_indicator_iff measurableSet_Ioi, ← TauCeti.map_volume_exp,
    measurableEmbedding_real_exp.integrable_map_iff]
  have hmem := memLp_bLineLogPullback_Ioi hm φ
  have hz : ((b : ℂ) - s) ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff]; simp [sub_pos.mpr hs]
  have hint := (Complex.integrableOn_mul_exp_neg_of_memLp hmem hz).integrable_indicator
    measurableSet_Ioi
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  change (Ioi (0 : ℝ)).indicator _ x = (Ioi (1 : ℝ)).indicator _ (Real.exp x)
  by_cases hx : 0 < x
  · have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
      indicator_of_mem (show Real.exp x ∈ Ioi (1 : ℝ) from hexp)]
    have hcpow : ((Real.exp x : ℝ) : ℂ) ^ s = Complex.exp (s * (x : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
        ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]
    rw [Real.log_exp, hcpow, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow,
      Complex.ofReal_mul]
    calc Complex.exp ((b : ℂ) * (x : ℂ)) * (x : ℂ) ^ m * φ (Real.exp x) *
          Complex.exp (-((b : ℂ) - s) * (x : ℂ))
        = (x : ℂ) ^ m * φ (Real.exp x) *
            (Complex.exp ((b : ℂ) * (x : ℂ)) * Complex.exp (-((b : ℂ) - s) * (x : ℂ))) := by ring
      _ = φ (Real.exp x) * (x : ℂ) ^ m * Complex.exp (s * (x : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          · ring
          · congr 1; ring
  · have hnot : Real.exp x ∉ Ioi (1 : ℝ) := fun h ↦ hx (Real.one_lt_exp_iff.mp h)
    simp [hx, hnot]

/-- Complex derivative of `s ↦ ∫_{(1, ∞)} φ(t) (log t)^m t^s dt/t` for `s.re < b` and `m ≤ N`:
differentiating under the integral multiplies the integrand by `log t`. -/
theorem hasDerivAt_setIntegral_Ioi_one_log_pow_mul_cpow {b : ℝ} {m N : ℕ} (hm : m ≤ N)
    (φ : BLineSobolevL2 b N) {s₀ : ℂ} (hs₀ : s₀.re < b) :
    HasDerivAt
      (fun s : ℂ ↦
        ∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar)
      (∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ (m + 1) * (t : ℂ) ^ s₀ ∂TauCeti.multHaar)
      s₀ := by
  have hfn : (fun s : ℂ ↦
      ∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar) =
      (Complex.halfPlaneLaplace
        (fun x : ℝ ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))) ∘
        (fun s : ℂ ↦ (b : ℂ) - s) :=
    funext (setIntegral_Ioi_one_log_pow_mul_cpow_eq_halfPlaneLaplace b m φ)
  have hval := setIntegral_Ioi_one_log_pow_mul_cpow_eq_halfPlaneLaplace b (m + 1) φ s₀
  rw [hfn, hval]
  have hz₀ : 0 < ((b : ℂ) - s₀).re := by simp [sub_pos.mpr hs₀]
  have hd1 := hasDerivAt_halfPlaneLaplace_of_memLp (memLp_bLineLogPullback_Ioi hm φ) hz₀
  have hd2 : HasDerivAt (fun s : ℂ ↦ (b : ℂ) - s) (-1) s₀ := by
    simpa using (hasDerivAt_id s₀).const_sub (b : ℂ)
  have hcomp := hd1.comp s₀ hd2
  have heq_val :
      (∫ x in Ioi (0 : ℝ), -(x : ℂ) * (((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)) *
          Complex.exp (-((b : ℂ) - s₀) * (x : ℂ))) * (-1 : ℂ) =
      Complex.halfPlaneLaplace
        (fun x : ℝ ↦ ((Real.exp (b * x) * x ^ (m + 1) : ℝ) : ℂ) * φ (Real.exp x))
        ((b : ℂ) - s₀) := by
    rw [Complex.halfPlaneLaplace_def, mul_neg_one, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    push_cast [pow_succ]
    ring
  rwa [heq_val] at hcomp

/-- Holomorphicity of `bLineMellinSplitLeft φ` on the shifted left half-plane
`{s : ℂ | s.re < b}` for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})`. -/
theorem differentiableOn_bLineMellinSplitLeft {b : ℝ} {N : ℕ} (φ : BLineSobolevL2 b N) :
    DifferentiableOn ℂ (bLineMellinSplitLeft φ) {s : ℂ | s.re < b} := by
  intro s₀ hs₀
  have hd := hasDerivAt_setIntegral_Ioi_one_log_pow_mul_cpow (Nat.zero_le N) φ hs₀
  have heq : (fun s : ℂ ↦
      ∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ 0 * (t : ℂ) ^ s ∂TauCeti.multHaar) =
      bLineMellinSplitLeft φ := by
    ext s; simp [bLineMellinSplitLeft]
  rw [heq] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-- Iterated complex derivative of `bLineMellinSplitLeft φ` at `s` with `s.re < b` for `m ≤ N`:
`iteratedDeriv m (bLineMellinSplitLeft φ) s = ∫_{(1, ∞)} φ(t) (log t)^m t^s dt/t`. -/
theorem iteratedDeriv_bLineMellinSplitLeft {b : ℝ} {m N : ℕ} (hm : m ≤ N)
    (φ : BLineSobolevL2 b N) {s : ℂ} (hs : s.re < b) :
    iteratedDeriv m (bLineMellinSplitLeft φ) s =
      ∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar := by
  induction m generalizing s with
  | zero => simp [bLineMellinSplitLeft]
  | succ k ih =>
    have hk : k ≤ N := Nat.le_of_succ_le hm
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
    have hnhds : {z : ℂ | z.re < b} ∈ 𝓝 s := hopen.mem_nhds hs
    have hev : iteratedDeriv k (bLineMellinSplitLeft φ) =ᶠ[𝓝 s]
        fun z ↦
          ∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ k * (t : ℂ) ^ z ∂TauCeti.multHaar :=
      Filter.eventually_of_mem hnhds fun z hz ↦ ih hk hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_setIntegral_Ioi_one_log_pow_mul_cpow hk φ hs).deriv

/-- Hardy-space membership of all holomorphic derivatives `0 ≤ m ≤ N` of `bLineMellinSplitLeft φ`
after reflection/shift `z ↦ b - z` to `openRightHalfPlane`:
`IsInHalfPlaneHardy (Complex.halfPlaneLaplaceExt (fun x ↦ e^{bx} x^m φ(e^x)))`, matching
`iteratedDeriv m (bLineMellinSplitLeft φ) (b - z)` for all `z ∈ openRightHalfPlane`, with
uniform vertical `L²` norm bound `≤ ‖φ‖^2`. -/
theorem isInHalfPlaneHardy_bLineMellinSplitLeft_deriv {b : ℝ} {m N : ℕ} (hm : m ≤ N)
    (φ : BLineSobolevL2 b N) :
    let σ : ℝ → ℂ := fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x)
    Complex.IsInHalfPlaneHardy (Complex.halfPlaneLaplaceExt σ) ∧
      (∀ z ∈ Complex.openRightHalfPlane,
        Complex.halfPlaneLaplaceExt σ z =
          iteratedDeriv m (bLineMellinSplitLeft φ) ((b : ℂ) - z)) ∧
      Complex.halfPlaneHardyNormSq (Complex.halfPlaneLaplaceExt σ) ≤ ‖φ‖ ^ 2 := by
  intro σ
  have hmem : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := memLp_bLineLogPullback_Ioi hm φ
  refine ⟨Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hmem, fun z hz ↦ ?_, ?_⟩
  · have hre : ((b : ℂ) - z).re < b := by
      simp only [sub_re, ofReal_re]; linarith [Complex.mem_openRightHalfPlane_iff.mp hz]
    rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ hz,
      iteratedDeriv_bLineMellinSplitLeft hm φ hre,
      setIntegral_Ioi_one_log_pow_mul_cpow_eq_halfPlaneLaplace b m φ ((b : ℂ) - z),
      sub_sub_cancel]
  · rw [Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt hmem]
    exact integral_sq_norm_bLineLogPullback_Ioi_le hm φ

/-- Vertical-line `L²` integrability of `iteratedDeriv m (bLineMellinSplitLeft φ)` on every
vertical line `Re s = c < b` for `0 ≤ m ≤ N`, with uniform norm bound `≤ ‖φ‖^2` under
`(2π)⁻¹ dy`. -/
theorem integrable_sq_norm_iteratedDeriv_bLineMellinSplitLeft_vertical {b c : ℝ} {m N : ℕ}
    (hm : m ≤ N) (hc : c < b) (φ : BLineSobolevL2 b N) :
    Integrable (fun y : ℝ ↦ ‖iteratedDeriv m (bLineMellinSplitLeft φ) ((c : ℂ) + I * y)‖ ^ 2)
      volume ∧
    (2 * Real.pi)⁻¹ *
      ∫ y : ℝ, ‖iteratedDeriv m (bLineMellinSplitLeft φ) ((c : ℂ) + I * y)‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  obtain ⟨hH, hmatch, hnorm⟩ := isInHalfPlaneHardy_bLineMellinSplitLeft_deriv hm φ
  have hη : 0 < b - c := sub_pos.mpr hc
  have hslice := hH.integrable_sq_vertical hη
  have hbound := hH.integral_norm_sq_vertical_le hη
  have hrewrite : (fun y : ℝ ↦
      ‖iteratedDeriv m (bLineMellinSplitLeft φ) ((c : ℂ) + I * y)‖ ^ 2) =
      fun y : ℝ ↦ ‖Complex.halfPlaneLaplaceExt
        (fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))
        (((b - c : ℝ) : ℂ) + I * ((-y : ℝ) : ℂ))‖ ^ 2 := by
    ext y
    have hz : (((b - c : ℝ) : ℂ) + I * ((-y : ℝ) : ℂ)) ∈ Complex.openRightHalfPlane := by
      rw [Complex.mem_openRightHalfPlane_iff]; simp [hη]
    rw [hmatch _ hz]
    have harg : (c : ℂ) + I * (y : ℂ) = (b : ℂ) - (((b - c : ℝ) : ℂ) + I * ((-y : ℝ) : ℂ)) := by
      push_cast; ring
    rw [harg]
  rw [hrewrite]
  refine ⟨by simpa using hslice.comp_neg, ?_⟩
  have hneg_int : ∫ y : ℝ, ‖Complex.halfPlaneLaplaceExt
      (fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))
      (((b - c : ℝ) : ℂ) + I * ((-y : ℝ) : ℂ))‖ ^ 2 =
      ∫ y : ℝ, ‖Complex.halfPlaneLaplaceExt
        (fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))
        (((b - c : ℝ) : ℂ) + I * (y : ℂ))‖ ^ 2 := by
    have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
      ⟨continuous_neg.measurable, Measure.map_neg_eq_self volume⟩
    exact hmp.integral_comp' (f := MeasurableEquiv.neg ℝ) (g := fun y : ℝ ↦
      ‖Complex.halfPlaneLaplaceExt
        (fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))
        (((b - c : ℝ) : ℂ) + I * (y : ℂ))‖ ^ 2)
  rw [hneg_int]
  have hbd' : (2 * Real.pi)⁻¹ *
      ∫ y : ℝ, ‖Complex.halfPlaneLaplaceExt
        (fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))
        (((b - c : ℝ) : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
      Complex.halfPlaneHardyNormSq
        (Complex.halfPlaneLaplaceExt
          (fun x ↦ ((Real.exp (b * x) * x ^ m : ℝ) : ℂ) * φ (Real.exp x))) := by
    rw [Complex.halfPlaneHardyNormSq_eq_integral]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  exact hbd'.trans hnorm

end LeftSplitting

/-! ### Compact-interval Mellin piece `u₂(s) = ∫_{[1/a, 1]} φ(t) t^s dt/t`: entirety and decay -/

section RightSplitting

private lemma memLp_Icc_compact_logPullback {b a : ℝ} (ha : 1 < a) (m : ℕ) {N : ℕ}
    (φ : BLineSobolevL2 b N) :
    MemLp (fun t : ℝ ↦ φ t * (Real.log t : ℂ) ^ m * ((t ^ b : ℝ) : ℂ)) 2
      (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hφ_meas : AEStronglyMeasurable (φ : ℝ → ℂ) TauCeti.multHaar :=
    (Lp.aestronglyMeasurable φ).mono_ac (multHaar_ac_bLineSobolevMeasure b N)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ φ t * (Real.log t : ℂ) ^ m * ((t ^ b : ℝ) : ℂ))
      (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) :=
    ((hφ_meas.restrict.mul (Complex.continuous_ofReal.measurable.comp
        Real.measurable_log |>.pow_const m).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_id.pow_const b)).aestronglyMeasurable)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsub : Icc a⁻¹ (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ (inv_pos.mpr ha0).trans_le ht.1
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ (2 * m)) (Icc a⁻¹ 1) :=
    (Real.continuousOn_log.mono fun t ht ↦ (hsub ht).ne').pow (2 * m)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hlog_cont
  refine ((integrable_norm_sq_mul_bLineSobolevWeight b N φ).integrableOn.const_mul
    (max M 0)).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0 < t := hsub ht
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, mul_pow, mul_pow,
    norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 b).le, rpow_sq_eq_rpow_two_mul ht0]
  have hlog_sq : (|Real.log t| ^ m) ^ 2 = (Real.log t) ^ (2 * m) := by
    rw [← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
  rw [hlog_sq]
  have hMle : (Real.log t) ^ (2 * m) ≤ max M 0 := by
    have hnn : 0 ≤ (Real.log t) ^ (2 * m) := by rw [pow_mul]; positivity
    have h1 := hM t ht
    rw [Real.norm_of_nonneg hnn] at h1
    exact h1.trans (le_max_left _ _)
  have hw := rpow_le_bLineSobolevWeight b N ht0
  calc ‖φ t‖ ^ 2 * (Real.log t) ^ (2 * m) * t ^ (2 * b)
      = (Real.log t) ^ (2 * m) * (‖φ t‖ ^ 2 * t ^ (2 * b)) := by ring
    _ ≤ max M 0 * (‖φ t‖ ^ 2 * bLineSobolevWeight b N t) :=
        mul_le_mul hMle (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos ht0 _).le) (le_max_right _ _)

/-- Integrability of `t ↦ φ t * (log t)^m * t^s` on `[1/a, 1]` with respect to `TauCeti.multHaar`
for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})`, `a > 1`, `m : ℕ`, and every `s : ℂ`. -/
theorem integrableOn_Icc_log_pow_mul_cpow {b a : ℝ} (ha : 1 < a) (m : ℕ) {N : ℕ}
    (φ : BLineSobolevL2 b N) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s) (Icc a⁻¹ (1 : ℝ))
      TauCeti.multHaar := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub : Icc a⁻¹ (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ (inv_pos.mpr ha0).trans_le ht.1
  have hmem1 := memLp_Icc_compact_logPullback ha m φ
  have hfin : TauCeti.multHaar (Icc a⁻¹ (1 : ℝ)) < ∞ := by
    rw [TauCeti.multHaar_Icc (inv_pos.mpr ha0) (inv_le_one_of_one_le₀ ha.le)]
    exact ENNReal.ofReal_lt_top
  have hcont_k : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - (b : ℂ))) (Icc a⁻¹ 1) := by
    intro t ht
    have ht0 : 0 < t := hsub ht
    exact ((continuousAt_cpow_const (Or.inl (by simp [ht0]))).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_k
  have hmem2 : MemLp (fun t : ℝ ↦ (t : ℂ) ^ (s - (b : ℂ))) 2
      (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := by
    have hmeas2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - (b : ℂ)))
        (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) :=
      (Complex.continuous_ofReal.measurable.pow_const (s - (b : ℂ))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas2]
    refine (integrableOn_const (C := max C 0 ^ 2) (hs := hfin.ne)).mono' (hmeas2.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC t ht).trans (le_max_left _ _)) 2
  have hmul : Integrable (fun t : ℝ ↦
      (φ t * (Real.log t : ℂ) ^ m * ((t ^ b : ℝ) : ℂ)) * (t : ℂ) ^ (s - (b : ℂ)))
      (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := hmem1.integrable_mul hmem2
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0 < t := hsub ht
  have hcpow : ((t ^ b : ℝ) : ℂ) * (t : ℂ) ^ (s - (b : ℂ)) = (t : ℂ) ^ s := by
    rw [Complex.ofReal_cpow ht0.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
    simp
  rw [mul_assoc, hcpow]

/-- Complex derivative of `s ↦ ∫_{[1/a, 1]} φ(t) (log t)^m t^s dt/t` at every `s₀ : ℂ`. -/
theorem hasDerivAt_setIntegral_Icc_log_pow_mul_cpow {b a : ℝ} (ha : 1 < a) (m : ℕ) {N : ℕ}
    (φ : BLineSobolevL2 b N) (s₀ : ℂ) :
    HasDerivAt
      (fun s : ℂ ↦
        ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar)
      (∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ (m + 1) * (t : ℂ) ^ s₀ ∂TauCeti.multHaar)
      s₀ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub : Icc a⁻¹ (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ (inv_pos.mpr ha0).trans_le ht.1
  have hφ_meas : AEStronglyMeasurable (φ : ℝ → ℂ) (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) :=
    ((Lp.aestronglyMeasurable φ).mono_ac (multHaar_ac_bLineSobolevMeasure b N)).restrict
  have hbound_int : IntegrableOn
      (fun t : ℝ ↦ ‖φ t * (Real.log t : ℂ) ^ (m + 1) * (t : ℂ) ^ ((s₀.re - 1 : ℝ) : ℂ)‖)
      (Icc a⁻¹ 1) TauCeti.multHaar :=
    (integrableOn_Icc_log_pow_mul_cpow ha (m + 1) φ ((s₀.re - 1 : ℝ) : ℂ)).norm
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := TauCeti.multHaar.restrict (Icc a⁻¹ (1 : ℝ)))
    (F := fun s t ↦ φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s)
    (F' := fun s t ↦ φ t * (Real.log t : ℂ) ^ (m + 1) * (t : ℂ) ^ s)
    (bound := fun t ↦ ‖φ t * (Real.log t : ℂ) ^ (m + 1) * (t : ℂ) ^ ((s₀.re - 1 : ℝ) : ℂ)‖)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦
      (hφ_meas.mul (Complex.continuous_ofReal.measurable.comp
        Real.measurable_log |>.pow_const m).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.measurable.pow_const s).aestronglyMeasurable)
    (integrableOn_Icc_log_pow_mul_cpow ha m φ s₀)
    ((hφ_meas.mul (Complex.continuous_ofReal.measurable.comp
        Real.measurable_log |>.pow_const (m + 1)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.pow_const s₀).aestronglyMeasurable)
    ?_ hbound_int ?_
  · exact hderiv.2
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht s hs ↦ ?_
    have ht0 : 0 < t := hsub ht
    have hre : s₀.re - 1 < s.re := by
      have h := (Complex.abs_re_le_norm (s - s₀)).trans_lt (by simpa [Complex.dist_eq] using hs)
      simp only [sub_re] at h; linarith [(abs_lt.mp h).1]
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 hre.le
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht s _ ↦ ?_
    have ht0 : 0 < t := hsub ht
    have hcp : HasDerivAt (fun s : ℂ ↦ (t : ℂ) ^ s) ((t : ℂ) ^ s * Complex.log (t : ℂ)) s := by
      simpa [mul_one] using
        (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))
    rw [← Complex.ofReal_log ht0.le] at hcp
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      hcp.const_mul (φ t * (Real.log t : ℂ) ^ m)

/-- Entirety of `bLineMellinSplitRight a φ` on all of `ℂ` for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})`
and `a > 1`. -/
theorem differentiable_bLineMellinSplitRight {b a : ℝ} (ha : 1 < a) {N : ℕ}
    (φ : BLineSobolevL2 b N) :
    Differentiable ℂ (bLineMellinSplitRight a φ) := fun s₀ ↦ by
  have hd := hasDerivAt_setIntegral_Icc_log_pow_mul_cpow ha 0 φ s₀
  have heq : (fun s : ℂ ↦
      ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ 0 * (t : ℂ) ^ s ∂TauCeti.multHaar) =
      bLineMellinSplitRight a φ := by
    ext s; simp [bLineMellinSplitRight]
  rw [heq] at hd
  exact hd.differentiableAt

/-- Iterated complex derivative of `bLineMellinSplitRight a φ` at every `s : ℂ` and `m : ℕ`:
`iteratedDeriv m (bLineMellinSplitRight a φ) s = ∫_{[1/a, 1]} φ(t) (log t)^m t^s dt/t`. -/
theorem iteratedDeriv_bLineMellinSplitRight {b a : ℝ} (ha : 1 < a) (m : ℕ) {N : ℕ}
    (φ : BLineSobolevL2 b N) (s : ℂ) :
    iteratedDeriv m (bLineMellinSplitRight a φ) s =
      ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar := by
  induction m generalizing s with
  | zero => simp [bLineMellinSplitRight]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (bLineMellinSplitRight a φ) =
        fun z ↦
          ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ k * (t : ℂ) ^ z ∂TauCeti.multHaar :=
      funext ih
    rw [hfun]
    exact (hasDerivAt_setIntegral_Icc_log_pow_mul_cpow ha k φ s).deriv

/-- Hardy-space membership of `bLineMellinSplitRight a φ` and all its derivatives on the right
half-plane `ℂ_{>b}` (`z ↦ b + z`): `u₂(b + z)` is the unilateral Laplace transform of an
`L²(0, ∞)` function supported on `[0, log a]`. -/
theorem isInHalfPlaneHardy_bLineMellinSplitRight_deriv {b a : ℝ} (ha : 1 < a) (m : ℕ) {N : ℕ}
    (φ : BLineSobolevL2 b N) :
    let σ : ℝ → ℂ := Set.indicator (Icc (0 : ℝ) (Real.log a))
      (fun x ↦ ((Real.exp (-b * x) * (-x) ^ m : ℝ) : ℂ) * φ (Real.exp (-x)))
    Complex.IsInHalfPlaneHardy (Complex.halfPlaneLaplaceExt σ) ∧
      (∀ z ∈ Complex.openRightHalfPlane,
        Complex.halfPlaneLaplaceExt σ z =
          iteratedDeriv m (bLineMellinSplitRight a φ) ((b : ℂ) + z)) := by
  intro σ
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hφ_eneg : AEStronglyMeasurable (fun x : ℝ ↦ φ (Real.exp (-x))) volume :=
    (aestronglyMeasurable_comp_exp_of_bLine φ).comp_quasiMeasurePreserving
      ⟨continuous_neg.measurable.aemeasurable, by rw [Measure.map_neg_eq_self]⟩
  have hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ioi (0 : ℝ))) :=
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ_eneg).indicator
      measurableSet_Icc).restrict
  have hσ_mem : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm hσ_meas]
    have hint_full : Integrable
        (fun x : ℝ ↦ ‖φ (Real.exp (-x))‖ ^ 2 * bLineSobolevWeight b N (Real.exp (-x))) volume := by
      have h := integrable_norm_sq_mul_bLineSobolevWeight b N φ
      rw [← TauCeti.map_volume_exp] at h
      exact ((measurableEmbedding_real_exp.integrable_map_iff).mp h).comp_neg
    refine (hint_full.integrableOn.const_mul ((Real.log a) ^ (2 * m))).mono'
      (hσ_meas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    by_cases hx : x ∈ Icc (0 : ℝ) (Real.log a)
    · simp only [σ, indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, ← pow_mul, mul_comm m 2,
        Nat.cast_ofNat]
      have hdom := rpow_le_bLineSobolevWeight b N (Real.exp_pos (-x))
      rw [Real.rpow_def_of_pos (Real.exp_pos (-x)), Real.log_exp,
        show (-x) * (2 * b) = 2 * (-b * x) by ring] at hdom
      have hxpow : (-x) ^ (2 * m) ≤ (Real.log a) ^ (2 * m) := by
        rw [pow_mul, pow_mul, neg_sq]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx.1 hx.2 2) m
      rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (by rw [pow_mul]; positivity)]
      calc Real.exp (2 * (-b * x)) * (-x) ^ (2 * m) * ‖φ (Real.exp (-x))‖ ^ 2
          = (-x) ^ (2 * m) * (‖φ (Real.exp (-x))‖ ^ 2 * Real.exp (2 * (-b * x))) := by ring
        _ ≤ (Real.log a) ^ (2 * m) *
              (‖φ (Real.exp (-x))‖ ^ 2 * bLineSobolevWeight b N (Real.exp (-x))) :=
            mul_le_mul hxpow (mul_le_mul_of_nonneg_left hdom (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (by positivity)
    · simp only [σ, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (bLineSobolevWeight_pos b N (Real.exp_pos (-x))).le)
  refine ⟨Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ_mem, fun z hz ↦ ?_⟩
  rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ hz,
    iteratedDeriv_bLineMellinSplitRight ha m φ ((b : ℂ) + z),
    Complex.halfPlaneLaplace_def, ← TauCeti.map_volume_exp,
    measurableEmbedding_real_exp.setIntegral_map, preimage_exp_Icc_inv_one ha]
  have hneg_eq : ∫ u in Icc (-Real.log a) 0,
      φ (Real.exp u) * (Real.log (Real.exp u) : ℂ) ^ m * ((Real.exp u : ℝ) : ℂ) ^ ((b : ℂ) + z) =
      ∫ x in Icc (0 : ℝ) (Real.log a),
        ((Real.exp (-b * x) * (-x) ^ m : ℝ) : ℂ) * φ (Real.exp (-x)) *
          Complex.exp (-z * (x : ℂ)) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr hlog_pos.le),
      ← intervalIntegral.integral_of_le hlog_pos.le,
      show ∫ x in (0 : ℝ)..Real.log a,
          ((Real.exp (-b * x) * (-x) ^ m : ℝ) : ℂ) * φ (Real.exp (-x)) *
            Complex.exp (-z * (x : ℂ)) =
        ∫ u in -Real.log a..0,
          ((Real.exp (-b * (-u)) * (-(-u)) ^ m : ℝ) : ℂ) * φ (Real.exp (-(-u))) *
            Complex.exp (-z * ((-u : ℝ) : ℂ)) by
        simpa [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.log a)
          (f := fun u : ℝ ↦ ((Real.exp (-b * (-u)) * (-(-u)) ^ m : ℝ) : ℂ) *
            φ (Real.exp (-(-u))) * Complex.exp (-z * ((-u : ℝ) : ℂ))))]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hcpow : ((Real.exp u : ℝ) : ℂ) ^ ((b : ℂ) + z) =
        Complex.exp (((b : ℂ) + z) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
    rw [Real.log_exp, hcpow]
    push_cast
    rw [neg_neg, neg_neg, show -(b : ℂ) * -(u : ℂ) = (b : ℂ) * (u : ℂ) by ring]
    calc φ (Real.exp u) * (u : ℂ) ^ m * Complex.exp (((b : ℂ) + z) * (u : ℂ))
        = (u : ℂ) ^ m * φ (Real.exp u) *
            (Complex.exp ((b : ℂ) * (u : ℂ)) * Complex.exp (-z * -(u : ℂ))) := by
          rw [← Complex.exp_add]
          have hexp : ((b : ℂ) + z) * (u : ℂ) = (b : ℂ) * (u : ℂ) + -z * -(u : ℂ) := by ring
          rw [hexp]; ring
      _ = Complex.exp ((b : ℂ) * (u : ℂ)) * (u : ℂ) ^ m * φ (Real.exp u) *
            Complex.exp (-z * -(u : ℂ)) := by ring
  rw [hneg_eq]
  have hind : ∫ x in Ioi (0 : ℝ), σ x * Complex.exp (-z * (x : ℂ)) =
      ∫ x in Ioc (0 : ℝ) (Real.log a),
        ((Real.exp (-b * x) * (-x) ^ m : ℝ) : ℂ) * φ (Real.exp (-x)) *
          Complex.exp (-z * (x : ℂ)) := by
    have hmul : (fun x : ℝ ↦ σ x * Complex.exp (-z * (x : ℂ))) =
        Set.indicator (Icc (0 : ℝ) (Real.log a))
          (fun x ↦ ((Real.exp (-b * x) * (-x) ^ m : ℝ) : ℂ) * φ (Real.exp (-x)) *
            Complex.exp (-z * (x : ℂ))) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) (Real.log a) <;> simp [σ, hx]
    rw [hmul, setIntegral_indicator measurableSet_Icc,
      show Ioi (0 : ℝ) ∩ Icc (0 : ℝ) (Real.log a) = Ioc (0 : ℝ) (Real.log a) by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]; constructor
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h1.le, h2⟩]
  rw [hind, integral_Icc_eq_integral_Ioc]

/-- Exact shifted quantitative decay bound for `u₂(s) = bLineMellinSplitRight a φ s` (Corollary
9.2.1.6, eq. `(9.2.1.23)`): for `a > 1`, `φ ∈ W_b^{2N, 2}(ℝ_{>0})`, and `s ∈ ℂ` with `b < s.re`,
`‖u₂(s)‖ ≤ ‖M_{[1/a, 1]} φ‖ * ((1 - a^{-2(Re s - b)}) / (2 (Re s - b)))^{1/2}`. -/
theorem norm_bLineMellinSplitRight_le_shifted {b a : ℝ} (ha : 1 < a) {N : ℕ}
    (φ : BLineSobolevL2 b N) {s : ℂ} (hs : b < s.re) :
    ‖bLineMellinSplitRight a φ s‖ ≤
      ‖bLineCompactCutoffCLM b N a φ‖ *
        ((1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b))) ^ (1 / 2 : ℝ) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub : Icc a⁻¹ (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ (inv_pos.mpr ha0).trans_le ht.1
  have hσ : 0 < s.re - b := sub_pos.mpr hs
  have hφ_meas : AEStronglyMeasurable (φ : ℝ → ℂ) TauCeti.multHaar :=
    (Lp.aestronglyMeasurable φ).mono_ac (multHaar_ac_bLineSobolevMeasure b N)
  let f : ℝ → ℂ := fun t ↦ ((t ^ b : ℝ) : ℂ) * φ t
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - (b : ℂ))
  have hf_mem : MemLp f 2 (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := by
    have hmeas_f : AEStronglyMeasurable f (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_id.pow_const b)).aestronglyMeasurable.mul hφ_meas.restrict
    rw [memLp_two_iff_integrable_sq_norm hmeas_f]
    refine (integrable_norm_sq_mul_bLineSobolevWeight b N φ).integrableOn.mono'
      (hmeas_f.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := hsub ht
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 b).le, rpow_sq_eq_rpow_two_mul ht0, mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_bLineSobolevWeight b N ht0) (sq_nonneg _)
  have hg_mem : MemLp g 2 (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := by
    have hmeas_g : AEStronglyMeasurable g (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) :=
      (Complex.continuous_ofReal.measurable.pow_const (s - (b : ℂ))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas_g]
    have hfin : TauCeti.multHaar (Icc a⁻¹ (1 : ℝ)) < ∞ := by
      rw [TauCeti.multHaar_Icc (inv_pos.mpr ha0) (inv_le_one_of_one_le₀ ha.le)]
      exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono' (hmeas_g.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := hsub ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      sub_re, Complex.ofReal_re, rpow_sq_eq_rpow_two_mul ht0]
    exact Real.rpow_le_one ht0.le ht.2 (by positivity)
  have hprod : ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (t : ℂ) ^ s ∂TauCeti.multHaar =
      ∫ t in Icc a⁻¹ (1 : ℝ), f t * g t ∂TauCeti.multHaar := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 < t := hsub ht
    have hcp : ((t ^ b : ℝ) : ℂ) * (t : ℂ) ^ (s - (b : ℂ)) = (t : ℂ) ^ s := by
      rw [Complex.ofReal_cpow ht0.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      simp
    dsimp only [f, g]
    calc φ t * (t : ℂ) ^ s = φ t * (((t ^ b : ℝ) : ℂ) * (t : ℂ) ^ (s - (b : ℂ))) := by rw [hcp]
      _ = ((t ^ b : ℝ) : ℂ) * φ t * (t : ℂ) ^ (s - (b : ℂ)) := by ring
  have hf_le : ∫ t in Icc a⁻¹ (1 : ℝ), ‖f t‖ ^ 2 ∂TauCeti.multHaar ≤
      ‖bLineCompactCutoffCLM b N a φ‖ ^ 2 := by
    rw [norm_sq_bLineSobolevL2 b N (bLineCompactCutoffCLM b N a φ)]
    have hcutoff_eq : ∫ t : ℝ, ‖bLineCompactCutoffCLM b N a φ t‖ ^ 2 *
          bLineSobolevWeight b N t ∂TauCeti.multHaar =
        ∫ t in Icc a⁻¹ (1 : ℝ), ‖φ t‖ ^ 2 * bLineSobolevWeight b N t ∂TauCeti.multHaar := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [ae_bLineSobolevMeasure_iff.mp
          (coeFn_bLineCompactCutoffCLM b N a φ)] with t ht
      rw [ht]
      by_cases hmem : t ∈ Icc a⁻¹ (1 : ℝ) <;> simp [hmem]
    rw [hcutoff_eq]
    refine setIntegral_mono_on
      ((memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem)
      (integrable_norm_sq_mul_bLineSobolevWeight b N φ).integrableOn measurableSet_Icc
      fun t ht ↦ ?_
    have ht0 : 0 < t := hsub ht
    dsimp only [f]
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 b).le, rpow_sq_eq_rpow_two_mul ht0, mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_bLineSobolevWeight b N ht0) (sq_nonneg _)
  have hg_eq : ∫ t in Icc a⁻¹ (1 : ℝ), ‖g t‖ ^ 2 ∂TauCeti.multHaar =
      (1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b)) := by
    rw [← integral_Icc_rpow_multHaar ha hσ]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 < t := hsub ht
    dsimp only [g]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, Complex.ofReal_re,
      rpow_sq_eq_rpow_two_mul ht0]
  rw [bLineMellinSplitRight, hprod]
  refine (integral_mul_le_rpow_half hf_mem hg_mem).trans ?_
  rw [hg_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)))
      (by positivity)) _)
  calc (∫ t in Icc a⁻¹ (1 : ℝ), ‖f t‖ ^ 2 ∂TauCeti.multHaar) ^ (1 / 2 : ℝ)
      ≤ (‖bLineCompactCutoffCLM b N a φ‖ ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) hf_le
          (by norm_num)
    _ = ‖bLineCompactCutoffCLM b N a φ‖ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- Quantitative decay bound `(9.2.1.23)` directly on `{s : ℂ | 0 < s.re}`:
for `a > 1`, `φ ∈ W_b^{2N, 2}(ℝ_{>0})`, and `0 < s.re`,
`‖u₂(s)‖ ≤ max 1 (a ^ b) * ‖M_{[1/a, 1]} φ‖ * ((1 - a^{-2 Re s}) / (2 Re s))^{1/2}`. -/
theorem norm_bLineMellinSplitRight_le {b a : ℝ} (ha : 1 < a) {N : ℕ}
    (φ : BLineSobolevL2 b N) {s : ℂ} (hs : 0 < s.re) :
    ‖bLineMellinSplitRight a φ s‖ ≤
      max 1 (a ^ b) * ‖bLineCompactCutoffCLM b N a φ‖ *
        ((1 - a ^ (-2 * s.re)) / (2 * s.re)) ^ (1 / 2 : ℝ) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub : Icc a⁻¹ (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ (inv_pos.mpr ha0).trans_le ht.1
  have hφ_meas : AEStronglyMeasurable (φ : ℝ → ℂ) TauCeti.multHaar :=
    (Lp.aestronglyMeasurable φ).mono_ac (multHaar_ac_bLineSobolevMeasure b N)
  have hpow_bound : ∀ t ∈ Icc a⁻¹ (1 : ℝ), (1 : ℝ) ≤ (max 1 (a ^ b)) ^ 2 * t ^ (2 * b) := by
    intro t ht
    have ht0 : 0 < t := hsub ht
    by_cases hb : 0 ≤ b
    · have h1 : a ^ (-b) ≤ t ^ b := by
        rw [Real.rpow_neg ha0.le, ← Real.inv_rpow ha0.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr ha0.le) ht.1 hb
      have h2 : (1 : ℝ) ≤ a ^ b * t ^ b := by
        calc (1 : ℝ) = a ^ b * a ^ (-b) := by
              rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
          _ ≤ a ^ b * t ^ b := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos ha0 b).le
      have h3 : (1 : ℝ) ≤ max 1 (a ^ b) * t ^ b :=
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos ht0 b).le)
      have hsq := pow_le_pow_left₀ zero_le_one h3 2
      rwa [one_pow, mul_pow, rpow_sq_eq_rpow_two_mul ht0] at hsq
    · push Not at hb
      have h1 : (1 : ℝ) ≤ t ^ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2 hb.le
      have h2 : (1 : ℝ) ≤ max 1 (a ^ b) * t ^ b := by
        nlinarith [le_max_left (1 : ℝ) (a ^ b), Real.rpow_pos_of_pos ht0 b]
      have hsq := pow_le_pow_left₀ zero_le_one h2 2
      rwa [one_pow, mul_pow, rpow_sq_eq_rpow_two_mul ht0] at hsq
  have hf_mem : MemLp (φ : ℝ → ℂ) 2 (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := by
    rw [memLp_two_iff_integrable_sq_norm hφ_meas.restrict]
    refine ((integrable_norm_sq_mul_bLineSobolevWeight b N φ).integrableOn.const_mul
      ((max 1 (a ^ b)) ^ 2)).mono' (hφ_meas.restrict.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := hsub ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖φ t‖ ^ 2 = ‖φ t‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖φ t‖ ^ 2 * ((max 1 (a ^ b)) ^ 2 * t ^ (2 * b)) :=
          mul_le_mul_of_nonneg_left (hpow_bound t ht) (sq_nonneg _)
      _ = (max 1 (a ^ b)) ^ 2 * (‖φ t‖ ^ 2 * t ^ (2 * b)) := by ring
      _ ≤ (max 1 (a ^ b)) ^ 2 * (‖φ t‖ ^ 2 * bLineSobolevWeight b N t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_le_bLineSobolevWeight b N ht0) (sq_nonneg _))
            (sq_nonneg _)
  have hg_mem : MemLp (fun t : ℝ ↦ (t : ℂ) ^ s) 2 (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) := by
    have hmeas_g : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ s)
        (TauCeti.multHaar.restrict (Icc a⁻¹ 1)) :=
      (Complex.continuous_ofReal.measurable.pow_const s).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas_g]
    have hfin : TauCeti.multHaar (Icc a⁻¹ (1 : ℝ)) < ∞ := by
      rw [TauCeti.multHaar_Icc (inv_pos.mpr ha0) (inv_le_one_of_one_le₀ ha.le)]
      exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono' (hmeas_g.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := hsub ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      rpow_sq_eq_rpow_two_mul ht0]
    exact Real.rpow_le_one ht0.le ht.2 (by positivity)
  have hf_le : ∫ t in Icc a⁻¹ (1 : ℝ), ‖φ t‖ ^ 2 ∂TauCeti.multHaar ≤
      (max 1 (a ^ b) * ‖bLineCompactCutoffCLM b N a φ‖) ^ 2 := by
    rw [mul_pow, norm_sq_bLineSobolevL2 b N (bLineCompactCutoffCLM b N a φ), ← integral_const_mul]
    have hcutoff_eq : ∫ t : ℝ, (max 1 (a ^ b)) ^ 2 * (‖bLineCompactCutoffCLM b N a φ t‖ ^ 2 *
          bLineSobolevWeight b N t) ∂TauCeti.multHaar =
        ∫ t in Icc a⁻¹ (1 : ℝ), (max 1 (a ^ b)) ^ 2 * (‖φ t‖ ^ 2 * bLineSobolevWeight b N t)
          ∂TauCeti.multHaar := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [ae_bLineSobolevMeasure_iff.mp
          (coeFn_bLineCompactCutoffCLM b N a φ)] with t ht
      rw [ht]
      by_cases hmem : t ∈ Icc a⁻¹ (1 : ℝ) <;> simp [hmem]
    rw [hcutoff_eq]
    refine setIntegral_mono_on
      ((memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem)
      ((integrable_norm_sq_mul_bLineSobolevWeight b N φ).integrableOn.const_mul _)
      measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 < t := hsub ht
    calc ‖φ t‖ ^ 2 = ‖φ t‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖φ t‖ ^ 2 * ((max 1 (a ^ b)) ^ 2 * t ^ (2 * b)) :=
          mul_le_mul_of_nonneg_left (hpow_bound t ht) (sq_nonneg _)
      _ = (max 1 (a ^ b)) ^ 2 * (‖φ t‖ ^ 2 * t ^ (2 * b)) := by ring
      _ ≤ (max 1 (a ^ b)) ^ 2 * (‖φ t‖ ^ 2 * bLineSobolevWeight b N t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rpow_le_bLineSobolevWeight b N ht0) (sq_nonneg _))
            (sq_nonneg _)
  have hg_eq : ∫ t in Icc a⁻¹ (1 : ℝ), ‖(t : ℂ) ^ s‖ ^ 2 ∂TauCeti.multHaar =
      (1 - a ^ (-2 * s.re)) / (2 * s.re) := by
    rw [← integral_Icc_rpow_multHaar ha hs]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 < t := hsub ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, rpow_sq_eq_rpow_two_mul ht0]
  rw [bLineMellinSplitRight]
  refine (integral_mul_le_rpow_half hf_mem hg_mem).trans ?_
  rw [hg_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)))
      (by positivity)) _)
  have hnn : 0 ≤ max 1 (a ^ b) * ‖bLineCompactCutoffCLM b N a φ‖ :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _)
  calc (∫ t in Icc a⁻¹ (1 : ℝ), ‖φ t‖ ^ 2 ∂TauCeti.multHaar) ^ (1 / 2 : ℝ)
      ≤ ((max 1 (a ^ b) * ‖bLineCompactCutoffCLM b N a φ‖) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) hf_le
          (by norm_num)
    _ = max 1 (a ^ b) * ‖bLineCompactCutoffCLM b N a φ‖ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hnn]

end RightSplitting

/-! ### Full splitting `M_a(φ) = u₁ + u₂` and continuous derivative evaluations `δ_z^{(m)}` -/

section FullSplittingAndEvaluation

/-- Canonical splitting identity `(9.2.1.24)` on `ℂ_{<b}` for every derivative order `0 ≤ m ≤ N`:
`∫_{(1/a, ∞)} φ(t) (log t)^m t^s dt/t = ∫_{(1, ∞)} ... + ∫_{[1/a, 1]} ...`. -/
theorem setIntegral_Ioi_inv_log_pow_mul_cpow_eq_add {b a : ℝ} (ha : 1 < a) {m N : ℕ}
    (hm : m ≤ N) (φ : BLineSobolevL2 b N) {s : ℂ} (hs : s.re < b) :
    ∫ t in Ioi a⁻¹, φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar =
      (∫ t in Ioi (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar) +
      (∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar) := by
  have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hdisj : Disjoint (Ioc a⁻¹ (1 : ℝ)) (Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
  have hunion : Ioc a⁻¹ (1 : ℝ) ∪ Ioi (1 : ℝ) = Ioi a⁻¹ := Set.Ioc_union_Ioi_eq_Ioi hlt.le
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s)
      (Ioc a⁻¹ (1 : ℝ)) TauCeti.multHaar :=
    (integrableOn_Icc_log_pow_mul_cpow ha m φ s).mono_set Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s)
      (Ioi (1 : ℝ)) TauCeti.multHaar :=
    integrableOn_Ioi_one_log_pow_mul_cpow hm φ hs
  have hIcc_Ioc :
      ∫ t in Icc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar =
      ∫ t in Ioc a⁻¹ (1 : ℝ), φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar := by
    refine setIntegral_congr_set ?_
    have hdiff : Icc a⁻¹ (1 : ℝ) \ Ioc a⁻¹ (1 : ℝ) = {a⁻¹} := by
      ext t; simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact le_antisymm (not_lt.mp fun hgt ↦ h3 ⟨hgt, h2⟩) h1
      · rintro rfl; exact ⟨⟨le_rfl, hlt.le⟩, fun h ↦ lt_irrefl _ h.1⟩
    rw [ae_eq_set]
    exact ⟨by rw [hdiff, multHaar_singleton],
      by rw [Set.sdiff_eq_empty.mpr Ioc_subset_Icc_self, measure_empty]⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi, hIcc_Ioc, add_comm]

/-- Canonical holomorphic splitting `M_a(φ) = u₁ + u₂` on `ℂ_{<b}` (Corollary 9.2.1.6,
eq. `(9.2.1.24)`). -/
theorem bLineMellinUpper_eq_splitLeft_add_splitRight {b a : ℝ} (ha : 1 < a) {N : ℕ}
    (φ : BLineSobolevL2 b N) {s : ℂ} (hs : s.re < b) :
    bLineMellinUpper a φ s = bLineMellinSplitLeft φ s + bLineMellinSplitRight a φ s := by
  simpa [bLineMellinUpper, bLineMellinSplitLeft, bLineMellinSplitRight] using
    setIntegral_Ioi_inv_log_pow_mul_cpow_eq_add ha (Nat.zero_le N) φ hs

/-- Holomorphicity of `bLineMellinUpper a φ` on `{s : ℂ | s.re < b}`. -/
theorem differentiableOn_bLineMellinUpper {b a : ℝ} (ha : 1 < a) {N : ℕ}
    (φ : BLineSobolevL2 b N) :
    DifferentiableOn ℂ (bLineMellinUpper a φ) {s : ℂ | s.re < b} := by
  refine ((differentiableOn_bLineMellinSplitLeft φ).add
    (differentiable_bLineMellinSplitRight ha φ).differentiableOn).congr fun s hs ↦ ?_
  exact bLineMellinUpper_eq_splitLeft_add_splitRight ha φ hs

/-- Iterated complex derivative of `bLineMellinUpper a φ` at `s` with `s.re < b` for `0 ≤ m ≤ N`:
`iteratedDeriv m (bLineMellinUpper a φ) s = ∫_{(1/a, ∞)} φ(t) (log t)^m t^s dt/t`. -/
theorem iteratedDeriv_bLineMellinUpper {b a : ℝ} (ha : 1 < a) {m N : ℕ} (hm : m ≤ N)
    (φ : BLineSobolevL2 b N) {s : ℂ} (hs : s.re < b) :
    iteratedDeriv m (bLineMellinUpper a φ) s =
      ∫ t in Ioi a⁻¹, φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ s ∂TauCeti.multHaar := by
  have hopen : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have hnhds : {z : ℂ | z.re < b} ∈ 𝓝 s := hopen.mem_nhds hs
  have hev : bLineMellinUpper a φ =ᶠ[𝓝 s]
      fun z ↦ bLineMellinSplitLeft φ z + bLineMellinSplitRight a φ z :=
    Filter.eventually_of_mem hnhds fun z hz ↦
      bLineMellinUpper_eq_splitLeft_add_splitRight ha φ hz
  have hadd :
      iteratedDeriv m (fun z ↦ bLineMellinSplitLeft φ z + bLineMellinSplitRight a φ z) s =
      iteratedDeriv m (bLineMellinSplitLeft φ) s +
        iteratedDeriv m (bLineMellinSplitRight a φ) s := by
    have hdiff1 : ContDiffAt ℂ m (bLineMellinSplitLeft φ) s :=
      ((differentiableOn_bLineMellinSplitLeft φ).contDiffOn hopen).contDiffAt hnhds |>.of_le le_top
    have hdiff2 : ContDiffAt ℂ m (bLineMellinSplitRight a φ) s :=
      (differentiable_bLineMellinSplitRight ha φ).contDiff.contDiffAt.of_le le_top
    exact iteratedDeriv_add hdiff1 hdiff2
  rw [hev.iteratedDeriv_eq m, hadd, iteratedDeriv_bLineMellinSplitLeft hm φ hs,
    iteratedDeriv_bLineMellinSplitRight ha m φ s,
    setIntegral_Ioi_inv_log_pow_mul_cpow_eq_add ha hm φ hs]

private lemma memLp_evalKernel {b a : ℝ} (ha : 1 < a) {m N : ℕ} (hm : m ≤ N) {z : ℂ}
    (hz : z.re < b) :
    MemLp (fun t : ℝ ↦ Set.indicator (Ioi a⁻¹)
      (fun t ↦ (Real.log t : ℂ) ^ m * (t : ℂ) ^ z *
        ((Real.sqrt (bLineSobolevWeight b N t))⁻¹ : ℝ)) t) 2 TauCeti.multHaar := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Set.indicator (Ioi a⁻¹)
        (fun t ↦ (Real.log t : ℂ) ^ m * (t : ℂ) ^ z *
          ((Real.sqrt (bLineSobolevWeight b N t))⁻¹ : ℝ)) t) TauCeti.multHaar :=
    (((Complex.continuous_ofReal.measurable.comp Real.measurable_log |>.pow_const m).mul
      (Complex.continuous_ofReal.measurable.pow_const z)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_bLineSobolevWeight b N).sqrt.inv))).aestronglyMeasurable.indicator
      measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas, ← TauCeti.map_volume_exp,
    measurableEmbedding_real_exp.integrable_map_iff]
  have hpre : ∀ x : ℝ, Real.exp x ∈ Ioi a⁻¹ ↔ -Real.log a < x := fun x ↦ by
    simp only [mem_Ioi]
    constructor
    · intro h
      have := Real.log_lt_log (inv_pos.mpr ha0) h
      rwa [Real.log_inv, Real.log_exp] at this
    · intro h
      have := Real.exp_lt_exp.mpr h
      rwa [Real.exp_neg, Real.exp_log ha0] at this
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp ((2 * (z.re - b)) * x))
      (Ioi (-Real.log a)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) (-Real.log a)
  have hmeas_exp : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖Set.indicator (Ioi a⁻¹)
        (fun t ↦ (Real.log t : ℂ) ^ m * (t : ℂ) ^ z *
          ((Real.sqrt (bLineSobolevWeight b N t))⁻¹ : ℝ)) (Real.exp x)‖ ^ 2) volume :=
    ((hmeas.mono_ac (by rw [TauCeti.map_volume_exp])).comp_quasiMeasurePreserving
      ⟨Real.continuous_exp.measurable.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).norm.pow 2
  refine (hint_exp.integrable_indicator measurableSet_Ioi).mono' hmeas_exp ?_
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : -Real.log a < x
  · have hmem : Real.exp x ∈ Ioi a⁻¹ := (hpre x).mpr hx
    simp only [Function.comp_apply, indicator_of_mem hmem,
      indicator_of_mem (show x ∈ Ioi _ from hx), Real.norm_of_nonneg (sq_nonneg _), norm_mul,
      mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos x), Real.log_exp]
    have hw_pos := bLineSobolevWeight_pos b N (Real.exp_pos x)
    have hsqrt_pos : 0 < Real.sqrt (bLineSobolevWeight b N (Real.exp x)) := Real.sqrt_pos.mpr hw_pos
    rw [abs_of_pos (inv_pos.mpr hsqrt_pos), inv_pow, Real.sq_sqrt hw_pos.le,
      ← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul,
      rpow_sq_eq_rpow_two_mul (Real.exp_pos x), Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
    have hdom := rpow_mul_log_pow_le_bLineSobolevWeight b hm (Real.exp_pos x)
    rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp] at hdom
    have hfrac : x ^ (2 * m) * (bLineSobolevWeight b N (Real.exp x))⁻¹ ≤
        Real.exp (-(x * (2 * b))) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hw_pos,
        ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hdom
    have hgoal : x ^ (2 * m) * Real.exp (x * (2 * z.re)) *
        (bLineSobolevWeight b N (Real.exp x))⁻¹ ≤ Real.exp (2 * (z.re - b) * x) := by
      rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc]
      calc x ^ (2 * m) * (bLineSobolevWeight b N (Real.exp x))⁻¹ * Real.exp (x * (2 * z.re))
          ≤ Real.exp (-(x * (2 * b))) * Real.exp (x * (2 * z.re)) :=
            mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
        _ = Real.exp (2 * (z.re - b) * x) := by rw [← Real.exp_add]; congr 1; ring
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hgoal
  · have hnot : Real.exp x ∉ Ioi a⁻¹ := fun h ↦ hx ((hpre x).mp h)
    simp [hnot, hx]

/-- Continuous point-evaluation derivative functional `δ_z^{(m)} : W_b^{2N, 2}(ℝ_{>0}) →L[ℂ] ℂ`
for `a > 1`, `z ∈ ℂ_{<b}`, and `0 ≤ m ≤ N` (covering `0 ≤ m ≤ N - 1` of Corollary 9.2.1.7):
`δ_z^{(m)}(φ) = ∫_{(1/a, ∞)} φ(t) (log t)^m t^z dt/t`. -/
noncomputable def bLineMellinEvalCLM (b : ℝ) {m N : ℕ} (hm : m ≤ N) {a : ℝ} (ha : 1 < a)
    {z : ℂ} (hz : z.re < b) :
    BLineSobolevL2 b N →L[ℂ] ℂ :=
  let k := (memLp_evalKernel (b := b) ha hm hz).toLp _
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 TauCeti.multHaar)
    (PaperLib.MeasureTheory.lpStarEquiv TauCeti.multHaar k)).comp
    (bLineWeightIsometry b N).toLinearIsometry.toContinuousLinearMap

/-- Exact integral formula for `bLineMellinEvalCLM`:
`bLineMellinEvalCLM b hm ha hz φ = ∫_{(1/a, ∞)} φ(t) (log t)^m t^z dt/t`. -/
theorem bLineMellinEvalCLM_apply (b : ℝ) {m N : ℕ} (hm : m ≤ N) {a : ℝ} (ha : 1 < a)
    {z : ℂ} (hz : z.re < b) (φ : BLineSobolevL2 b N) :
    bLineMellinEvalCLM b hm ha hz φ =
      ∫ t in Ioi a⁻¹, φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ z ∂TauCeti.multHaar := by
  dsimp only [bLineMellinEvalCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [InnerProductSpace.toDual_apply_apply, L2.inner_def, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [PaperLib.MeasureTheory.coeFn_lpStarEquiv TauCeti.multHaar
      ((memLp_evalKernel (b := b) ha hm hz).toLp _),
    MemLp.coeFn_toLp (memLp_evalKernel (b := b) ha hm hz),
    coeFn_bLineWeightIsometry b N φ,
    ae_pos_bLineSobolevWeight b N] with t h1 h2 h3 hpos
  rw [RCLike.inner_apply, h1, Complex.conj_conj, h2, h3, Complex.real_smul]
  by_cases hmem : t ∈ Ioi a⁻¹
  · simp only [indicator_of_mem hmem]
    have hsqrt : ((Real.sqrt (bLineSobolevWeight b N t) : ℝ) : ℂ) *
        (((Real.sqrt (bLineSobolevWeight b N t))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one]
    calc ((Real.sqrt (bLineSobolevWeight b N t) : ℝ) : ℂ) * φ t *
          ((Real.log t : ℂ) ^ m * (t : ℂ) ^ z *
            (((Real.sqrt (bLineSobolevWeight b N t))⁻¹ : ℝ) : ℂ))
        = (((Real.sqrt (bLineSobolevWeight b N t) : ℝ) : ℂ) *
            (((Real.sqrt (bLineSobolevWeight b N t))⁻¹ : ℝ) : ℂ)) *
            (φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ z) := by ring
      _ = φ t * (Real.log t : ℂ) ^ m * (t : ℂ) ^ z := by rw [hsqrt, one_mul]
  · simp [hmem]

/-- Identification of `bLineMellinEvalCLM` with the `m`-th complex derivative of
`bLineMellinUpper a φ` at `z ∈ ℂ_{<b}`. -/
theorem bLineMellinEvalCLM_eq_iteratedDeriv (b : ℝ) {m N : ℕ} (hm : m ≤ N) {a : ℝ} (ha : 1 < a)
    {z : ℂ} (hz : z.re < b) (φ : BLineSobolevL2 b N) :
    bLineMellinEvalCLM b hm ha hz φ = iteratedDeriv m (bLineMellinUpper a φ) z := by
  rw [bLineMellinEvalCLM_apply, iteratedDeriv_bLineMellinUpper ha hm φ hz]

end FullSplittingAndEvaluation

end MeasureTheory
