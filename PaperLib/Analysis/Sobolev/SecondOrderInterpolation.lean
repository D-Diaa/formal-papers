module

public import PaperLib.Analysis.Sobolev.SecondOrderComplex

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Second-Order 1D Half-Line and Exterior-Ball Hessian Interpolation

This module develops second-order exterior-domain Sobolev gradient interpolation on Mathlib's
complex Bessel-potential space `H^{2}(E, ℂ)` over any finite-dimensional real inner product space
`E` equipped with Lebesgue measure `volume`:

1. **1D half-line and exterior-interval Schwartz interpolation**:
   a 1D half-line second-order interpolation inequality for complex Schwartz functions
   `g : 𝓢(ℝ, ℂ)` on `(a, ∞)` via Hestenes `C¹` reflection, transferred by reflection and
   two-term Cauchy–Schwarz to `(-∞, b)`, `(-∞, -a) ∪ (a, ∞)`, and `ℝ`.
2. **Exterior-ball full-Hessian interpolation on `H^{2}(E, ℂ)`**:
   lifting the 1D exterior-interval estimate along orthogonal coordinate slices to exterior balls
   `{x : E | R < ‖x‖}` for Schwartz functions and extending by density to `H^{2}(E, ℂ)`.
3. **Exterior harmonic counterexample (`5 ≤ dim E`)**:
   constructing an explicit `u : H^{2}(E, ℂ)` matching `‖x‖ ^ (2 - dim E)` outside
   `closedBall 0 R` whose weak Laplacian vanishes almost everywhere on `{x : E | R < ‖x‖}` while
   its exterior-ball `L²` gradient energy remains strictly positive, showing that the full
   exterior-ball Hessian cannot be replaced by the exterior-ball Laplacian.

## Main declarations

* `BiharmonicSchrodinger.integral_norm_deriv_sq_Ioi_le_schwartz`,
  `BiharmonicSchrodinger.integral_norm_deriv_sq_Iio_le_schwartz`,
  `BiharmonicSchrodinger.integral_norm_deriv_sq_exterior_interval_le_schwartz`,
  `BiharmonicSchrodinger.integral_norm_deriv_sq_univ_le_schwartz`
* `BiharmonicSchrodinger.exists_const_exterior_ball_grad_sq_le_hessian_mul_value`,
  `BiharmonicSchrodinger.exists_const_exterior_ball_grad_le_hessian_rpow_half`
* `BiharmonicSchrodinger.exists_exteriorHarmonic_h2`,
  `BiharmonicSchrodinger.not_gradEstBall_laplacian_erratum`,
  `BiharmonicSchrodinger.not_gradEstBall_laplacian_rpow_erratum`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal InnerProductSpace
  Laplacian LineDeriv NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1D Half-Line and Exterior-Ball Full-Hessian Interpolation -/

section HalfLineSchwartz

private lemma schwartz_tendsto_cocompact (g : 𝓢(ℝ, ℂ)) :
    Tendsto (g : ℝ → ℂ) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ t : ℝ, ‖t‖ * ‖g t‖ ≤ SchwartzMap.seminorm ℝ 1 0 g := fun t ↦ by
    simpa using g.le_seminorm ℝ 1 0 t
  have hlim : Tendsto (fun t : ℝ ↦ SchwartzMap.seminorm ℝ 1 0 g / ‖t‖)
      (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [le_div_iff₀ ht, mul_comm]
  exact hbd t

private lemma schwartz_deriv_eq_lineDerivOp (g : 𝓢(ℝ, ℂ)) :
    deriv (g : ℝ → ℂ) = ⇑(∂_{(1 : ℝ)} g : 𝓢(ℝ, ℂ)) := by
  ext t
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

private lemma schwartz_integrable_norm_sq (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume :=
  (g.memLp 2 volume).integrable_norm_pow two_ne_zero

private lemma schwartz_integrable_deriv_norm_sq (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ ‖deriv g t‖ ^ 2) volume := by
  rw [schwartz_deriv_eq_lineDerivOp]
  exact schwartz_integrable_norm_sq (∂_{(1 : ℝ)} g)

private lemma schwartz_integrable_deriv_deriv_norm_sq (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ ‖deriv (deriv g) t‖ ^ 2) volume := by
  rw [schwartz_deriv_eq_lineDerivOp, schwartz_deriv_eq_lineDerivOp]
  exact schwartz_integrable_norm_sq (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} g))

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  set A : ℝ := √(∫ x, f x ^ 2 ∂μ)
  set B : ℝ := √(∫ x, g x ^ 2 ∂μ)
  have hA2 : A ^ 2 = ∫ x, f x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ x, g x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rcases (by positivity : 0 ≤ A).eq_or_lt with hA0 | hApos
  · have hae : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hf).mp
        (by rw [← hA2, ← hA0]; norm_num)
    have h0 : ∫ x, f x * g x ∂μ = 0 := integral_eq_zero_of_ae <| hae.mono fun x hx ↦ by
      have hfx : f x = 0 := sq_eq_zero_iff.mp hx
      simp [hfx]
    rw [h0, ← hA0, zero_mul]
  rcases (by positivity : 0 ≤ B).eq_or_lt with hB0 | hBpos
  · have hae : (fun x ↦ g x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hg).mp
        (by rw [← hB2, ← hB0]; norm_num)
    have h0 : ∫ x, f x * g x ∂μ = 0 := integral_eq_zero_of_ae <| hae.mono fun x hx ↦ by
      have hgx : g x = 0 := sq_eq_zero_iff.mp hx
      simp [hgx]
    rw [h0, ← hB0, mul_zero]
  have hquad : 0 ≤ ∫ x, (B * f x - A * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h12 : Integrable (fun x ↦ B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2) μ :=
    ((hf.const_mul (B ^ 2)).add (hg.const_mul (A ^ 2))).congr (Eventually.of_forall fun _ ↦ rfl)
  have hrew : (fun x ↦ (B * f x - A * g x) ^ 2) =
      fun x ↦ (B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2) - 2 * A * B * (f x * g x) := by
    ext x; ring
  rw [hrew, integral_sub h12 (hfg.const_mul (2 * A * B)),
    integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ← hA2, ← hB2] at hquad
  have h2AB : 0 < 2 * A * B := by positivity
  nlinarith

private lemma two_term_cauchy_schwarz {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    √a₁ * √b₁ + √a₂ * √b₂ ≤ √(a₁ + a₂) * √(b₁ + b₂) := by
  have hsq : (√a₁ * √b₁ + √a₂ * √b₂) ^ 2 ≤ (√(a₁ + a₂) * √(b₁ + b₂)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg ha₁ ha₂), Real.sq_sqrt (add_nonneg hb₁ hb₂), add_sq,
      mul_pow, mul_pow, Real.sq_sqrt ha₁, Real.sq_sqrt ha₂, Real.sq_sqrt hb₁, Real.sq_sqrt hb₂]
    have hcs : 2 * (√a₁ * √b₂) * (√a₂ * √b₁) ≤ (√a₁ * √b₂) ^ 2 + (√a₂ * √b₁) ^ 2 :=
      two_mul_le_add_sq _ _
    rw [mul_pow, mul_pow, Real.sq_sqrt ha₁, Real.sq_sqrt ha₂, Real.sq_sqrt hb₁,
      Real.sq_sqrt hb₂] at hcs
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma complex_re_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma complex_abs_re_conj_mul_le (z w : ℂ) : |(starRingEnd ℂ z * w).re| ≤ ‖z‖ * ‖w‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

private lemma integrable_mul_of_norm_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℂ} (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ)
    (hg : Integrable (fun x ↦ ‖g x‖ ^ 2) μ) (hf_m : AEStronglyMeasurable f μ)
    (hg_m : AEStronglyMeasurable g μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
  refine ((hf.add hg).const_mul (2⁻¹ : ℝ)).mono'
    (hf_m.norm.mul hg_m.norm) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  change ‖f x‖ * ‖g x‖ ≤ 2⁻¹ * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

/-- **1D half-line second-order Schwartz interpolation on `(a, ∞)`**:
for every `a : ℝ` and `g : 𝓢(ℝ, ℂ)`,
`∫_{a}^{∞} ‖g'(t)‖² dt ≤ 44 (∫_{a}^{∞} ‖g''(t)‖² dt)^{1/2} (∫_{a}^{∞} ‖g(t)‖² dt)^{1/2}`. -/
theorem integral_norm_deriv_sq_Ioi_le_schwartz (a : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∫ t in Set.Ioi a, ‖deriv g t‖ ^ 2 ≤
      44 * √(∫ t in Set.Ioi a, ‖deriv (deriv g) t‖ ^ 2) * √(∫ t in Set.Ioi a, ‖g t‖ ^ 2) := by
  let h : ℝ → ℂ := fun t ↦ g (t + a)
  let h₁ : ℝ → ℂ := fun t ↦ deriv g (t + a)
  let h₂ : ℝ → ℂ := fun t ↦ deriv (deriv g) (t + a)
  let FL : ℝ → ℂ := fun t ↦ 3 * h (-t) - 2 * h (-2 * t)
  let FL₁ : ℝ → ℂ := fun t ↦ -3 * h₁ (-t) + 4 * h₁ (-2 * t)
  let FL₂ : ℝ → ℂ := fun t ↦ 3 * h₂ (-t) - 8 * h₂ (-2 * t)
  have hg_cd : ContDiff ℝ ∞ (g : ℝ → ℂ) := g.smooth ⊤
  have hg₁_cd : ContDiff ℝ ∞ (deriv (g : ℝ → ℂ)) := by
    simpa only [schwartz_deriv_eq_lineDerivOp] using (∂_{(1 : ℝ)} g).smooth ⊤
  have hg₂_cd : ContDiff ℝ ∞ (deriv (deriv (g : ℝ → ℂ))) := by
    simpa only [schwartz_deriv_eq_lineDerivOp] using (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} g)).smooth ⊤
  have hh_cd : ContDiff ℝ ∞ h := hg_cd.comp (contDiff_id.add contDiff_const)
  have hh₁_cd : ContDiff ℝ ∞ h₁ := hg₁_cd.comp (contDiff_id.add contDiff_const)
  have hh₂_cd : ContDiff ℝ ∞ h₂ := hg₂_cd.comp (contDiff_id.add contDiff_const)
  have hh_diff : ∀ t, HasDerivAt h (h₁ t) t := fun t ↦ by
    convert ((hg_cd.differentiable (by simp) (t + a)).hasDerivAt).scomp t
      ((hasDerivAt_id' t).add_const a) using 1
    · rfl
    · simp [h₁]
  have hh₁_diff : ∀ t, HasDerivAt h₁ (h₂ t) t := fun t ↦ by
    convert ((hg₁_cd.differentiable (by simp) (t + a)).hasDerivAt).scomp t
      ((hasDerivAt_id' t).add_const a) using 1
    · rfl
    · simp [h₂]
  have hFL_diff : ∀ t, HasDerivAt FL (FL₁ t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have h1 : HasDerivAt (fun s ↦ 3 * h (-s)) (-3 * h₁ (-t)) t := by
      have ha : HasDerivAt (fun s ↦ h (-s)) ((-1 : ℝ) • h₁ (-t)) t :=
        (hh_diff (-t)).scomp t (hasDerivAt_neg t)
      convert ha.const_mul (3 : ℂ) using 1
      simp only [Complex.real_smul]; push_cast; ring
    have h2 : HasDerivAt (fun s ↦ 2 * h (-2 * s)) (-4 * h₁ (-2 * t)) t := by
      have ha : HasDerivAt (fun s ↦ h (-2 * s)) ((-2 : ℝ) • h₁ (-2 * t)) t :=
        (hh_diff (-2 * t)).scomp t ht2
      convert ha.const_mul (2 : ℂ) using 1
      simp only [Complex.real_smul]; push_cast; ring
    convert h1.sub h2 using 1; simp only [FL₁]; ring
  have hFL₁_diff : ∀ t, HasDerivAt FL₁ (FL₂ t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have h1 : HasDerivAt (fun s ↦ -3 * h₁ (-s)) (3 * h₂ (-t)) t := by
      have ha : HasDerivAt (fun s ↦ h₁ (-s)) ((-1 : ℝ) • h₂ (-t)) t :=
        (hh₁_diff (-t)).scomp t (hasDerivAt_neg t)
      convert ha.const_mul (-3 : ℂ) using 1
      simp only [Complex.real_smul]; push_cast; ring
    have h2 : HasDerivAt (fun s ↦ 4 * h₁ (-2 * s)) (-8 * h₂ (-2 * t)) t := by
      have ha : HasDerivAt (fun s ↦ h₁ (-2 * s)) ((-2 : ℝ) • h₂ (-2 * t)) t :=
        (hh₁_diff (-2 * t)).scomp t ht2
      convert ha.const_mul (4 : ℂ) using 1
      simp only [Complex.real_smul]; push_cast; ring
    convert h1.add h2 using 1; simp only [FL₂]; ring
  let u : ℝ → ℝ := fun t ↦ (starRingEnd ℂ (h t) * h₁ t).re
  let v : ℝ → ℝ := fun t ↦ (starRingEnd ℂ (FL t) * FL₁ t).re
  have hu_deriv : ∀ t, HasDerivAt u (‖h₁ t‖ ^ 2 + (starRingEnd ℂ (h t) * h₂ t).re) t := fun t ↦ by
    have hs : HasDerivAt (fun s ↦ starRingEnd ℂ (h s)) (starRingEnd ℂ (h₁ t)) t :=
      (Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t (hh_diff t)
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hs.mul (hh₁_diff t))
    refine hr.congr_deriv ?_
    simp only [Complex.reCLM_apply, map_add, complex_re_conj_mul_self]
  have hv_deriv : ∀ t, HasDerivAt v (‖FL₁ t‖ ^ 2 + (starRingEnd ℂ (FL t) * FL₂ t).re) t :=
    fun t ↦ by
      have hs : HasDerivAt (fun s ↦ starRingEnd ℂ (FL s)) (starRingEnd ℂ (FL₁ t)) t :=
        (Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t (hFL_diff t)
      have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hs.mul (hFL₁_diff t))
      refine hr.congr_deriv ?_
      simp only [Complex.reCLM_apply, map_add, complex_re_conj_mul_self]
  have hv0 : v 0 = u 0 := by
    have hFL0 : FL 0 = h 0 := by simp [FL]; ring
    have hFL₁0 : FL₁ 0 = h₁ 0 := by simp [FL₁]; ring
    simp [v, u, hFL0, hFL₁0]
  have hi_h : Integrable (fun t ↦ ‖h t‖ ^ 2) volume :=
    (schwartz_integrable_norm_sq g).comp_add_right a
  have hi_h₁ : Integrable (fun t ↦ ‖h₁ t‖ ^ 2) volume :=
    (schwartz_integrable_deriv_norm_sq g).comp_add_right a
  have hi_h₂ : Integrable (fun t ↦ ‖h₂ t‖ ^ 2) volume :=
    (schwartz_integrable_deriv_deriv_norm_sq g).comp_add_right a
  have hi_h_comp2 : Integrable (fun t ↦ ‖h (-2 * t)‖ ^ 2) volume :=
    hi_h.comp_mul_left' (by norm_num : (-2 : ℝ) ≠ 0)
  have hi_h₂_comp2 : Integrable (fun t ↦ ‖h₂ (-2 * t)‖ ^ 2) volume :=
    hi_h₂.comp_mul_left' (by norm_num : (-2 : ℝ) ≠ 0)
  have hFL_cont : Continuous FL := by fun_prop
  have hFL₁_cont : Continuous FL₁ := by fun_prop
  have hFL₂_cont : Continuous FL₂ := by fun_prop
  have hi_FL : Integrable (fun t ↦ ‖FL t‖ ^ 2) volume := by
    refine ((hi_h.comp_neg.const_mul 18).add (hi_h_comp2.const_mul 8)).mono'
      (hFL_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h3 : ‖(3 : ℂ) * h (-t)‖ = 3 * ‖h (-t)‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h2 : ‖(2 : ℂ) * h (-2 * t)‖ = 2 * ‖h (-2 * t)‖ := by rw [norm_mul, Complex.norm_ofNat]
    have htri : ‖FL t‖ ≤ 3 * ‖h (-t)‖ + 2 * ‖h (-2 * t)‖ :=
      (norm_sub_le _ _).trans (add_le_add h3.le h2.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    change ‖FL t‖ ^ 2 ≤ 18 * ‖h (-t)‖ ^ 2 + 8 * ‖h (-2 * t)‖ ^ 2
    nlinarith [sq_nonneg (3 * ‖h (-t)‖ - 2 * ‖h (-2 * t)‖)]
  have hi_FL₂ : Integrable (fun t ↦ ‖FL₂ t‖ ^ 2) volume := by
    refine ((hi_h₂.comp_neg.const_mul 18).add (hi_h₂_comp2.const_mul 128)).mono'
      (hFL₂_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h3 : ‖(3 : ℂ) * h₂ (-t)‖ = 3 * ‖h₂ (-t)‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h8 : ‖(8 : ℂ) * h₂ (-2 * t)‖ = 8 * ‖h₂ (-2 * t)‖ := by rw [norm_mul, Complex.norm_ofNat]
    have htri : ‖FL₂ t‖ ≤ 3 * ‖h₂ (-t)‖ + 8 * ‖h₂ (-2 * t)‖ :=
      (norm_sub_le _ _).trans (add_le_add h3.le h8.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    change ‖FL₂ t‖ ^ 2 ≤ 18 * ‖h₂ (-t)‖ ^ 2 + 128 * ‖h₂ (-2 * t)‖ ^ 2
    nlinarith [sq_nonneg (3 * ‖h₂ (-t)‖ - 8 * ‖h₂ (-2 * t)‖)]
  have hi_h_h₂ : Integrable (fun t ↦ ‖h t‖ * ‖h₂ t‖) volume :=
    integrable_mul_of_norm_sq hi_h hi_h₂ hh_cd.continuous.aestronglyMeasurable
      hh₂_cd.continuous.aestronglyMeasurable
  have hi_FL_FL₂ : Integrable (fun t ↦ ‖FL t‖ * ‖FL₂ t‖) volume :=
    integrable_mul_of_norm_sq hi_FL hi_FL₂ hFL_cont.aestronglyMeasurable
      hFL₂_cont.aestronglyMeasurable
  have hu'_cont : Continuous (fun t ↦ ‖h₁ t‖ ^ 2 + (starRingEnd ℂ (h t) * h₂ t).re) := by fun_prop
  have hv'_cont : Continuous (fun t ↦ ‖FL₁ t‖ ^ 2 + (starRingEnd ℂ (FL t) * FL₂ t).re) := by
    fun_prop
  have hM_bound (M : ℝ) (hM : 0 ≤ M) :
      ∫ t in Set.Ioc 0 M, ‖h₁ t‖ ^ 2 ≤
        (∫ t in Set.Ioc 0 M, ‖h t‖ * ‖h₂ t‖) +
          (∫ t in Set.Ioc (-M) 0, ‖FL t‖ * ‖FL₂ t‖) + |u M| + |v (-M)| := by
    have hftc_R :
        (∫ t in Set.Ioc 0 M, ‖h₁ t‖ ^ 2) +
            (∫ t in Set.Ioc 0 M, (starRingEnd ℂ (h t) * h₂ t).re) = u M - u 0 := by
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hu_deriv t)
        (hu'_cont.intervalIntegrable 0 M)
      rw [intervalIntegral.integral_of_le hM] at h0
      rw [← h0]
      exact (integral_add (hh₁_cd.continuous.norm.pow 2).integrableOn_Ioc
        (by fun_prop : Continuous fun t ↦ (starRingEnd ℂ (h t) * h₂ t).re).integrableOn_Ioc).symm
    have hftc_L :
        (∫ t in Set.Ioc (-M) 0, ‖FL₁ t‖ ^ 2) +
            (∫ t in Set.Ioc (-M) 0, (starRingEnd ℂ (FL t) * FL₂ t).re) = v 0 - v (-M) := by
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hv_deriv t)
        (hv'_cont.intervalIntegrable (-M) 0)
      rw [intervalIntegral.integral_of_le (by linarith : -M ≤ 0)] at h0
      rw [← h0]
      exact (integral_add (hFL₁_cont.norm.pow 2).integrableOn_Ioc
        (by fun_prop :
          Continuous fun t ↦ (starRingEnd ℂ (FL t) * FL₂ t).re).integrableOn_Ioc).symm
    have hL_nn : 0 ≤ ∫ t in Set.Ioc (-M) 0, ‖FL₁ t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hR_bd : -(∫ t in Set.Ioc 0 M, (starRingEnd ℂ (h t) * h₂ t).re) ≤
        ∫ t in Set.Ioc 0 M, ‖h t‖ * ‖h₂ t‖ := by
      rw [← integral_neg]
      refine setIntegral_mono_on
        (by fun_prop : Continuous fun t ↦ -(starRingEnd ℂ (h t) * h₂ t).re).integrableOn_Ioc
        (hh_cd.continuous.norm.mul hh₂_cd.continuous.norm).integrableOn_Ioc
        measurableSet_Ioc fun t _ ↦ (neg_le_abs _).trans (complex_abs_re_conj_mul_le (h t) (h₂ t))
    have hL_bd : -(∫ t in Set.Ioc (-M) 0, (starRingEnd ℂ (FL t) * FL₂ t).re) ≤
        ∫ t in Set.Ioc (-M) 0, ‖FL t‖ * ‖FL₂ t‖ := by
      rw [← integral_neg]
      refine setIntegral_mono_on
        (by fun_prop : Continuous fun t ↦ -(starRingEnd ℂ (FL t) * FL₂ t).re).integrableOn_Ioc
        (hFL_cont.norm.mul hFL₂_cont.norm).integrableOn_Ioc
        measurableSet_Ioc fun t _ ↦
          (neg_le_abs _).trans (complex_abs_re_conj_mul_le (FL t) (FL₂ t))
    have hub : u M - v (-M) ≤ |u M| + |v (-M)| := by
      linarith [le_abs_self (u M), neg_le_abs (v (-M))]
    linarith [hv0]
  have hh_top : Tendsto h atTop (𝓝 0) :=
    ((schwartz_tendsto_cocompact g).mono_left atTop_le_cocompact).comp
      (Filter.tendsto_atTop_add_const_right atTop a tendsto_id)
  have hh₁_top : Tendsto h₁ atTop (𝓝 0) := by
    have hg1 : Tendsto (deriv (g : ℝ → ℂ)) (cocompact ℝ) (𝓝 0) := by
      simpa only [schwartz_deriv_eq_lineDerivOp] using schwartz_tendsto_cocompact (∂_{(1 : ℝ)} g)
    exact (hg1.mono_left atTop_le_cocompact).comp
      (Filter.tendsto_atTop_add_const_right atTop a tendsto_id)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hh_top.norm.mul hh₁_top.norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ complex_abs_re_conj_mul_le (h t) (h₁ t))
  have hv_lim : Tendsto (fun M ↦ v (-M)) atTop (𝓝 0) := by
    have ht2 : Tendsto (fun M : ℝ ↦ 2 * M) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
    have hFL_top : Tendsto (fun M ↦ FL (-M)) atTop (𝓝 0) := by
      have : (fun M ↦ FL (-M)) = fun M ↦ 3 * h M - 2 * h (2 * M) := by
        ext M; simp [FL, mul_neg]
      rw [this]
      simpa using (hh_top.const_mul 3).sub ((hh_top.comp ht2).const_mul 2)
    have hFL₁_top : Tendsto (fun M ↦ FL₁ (-M)) atTop (𝓝 0) := by
      have : (fun M ↦ FL₁ (-M)) = fun M ↦ -3 * h₁ M + 4 * h₁ (2 * M) := by
        ext M; simp [FL₁, mul_neg]
      rw [this]
      simpa using (hh₁_top.const_mul (-3)).add ((hh₁_top.comp ht2).const_mul 4)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hFL_top.norm.mul hFL₁_top.norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun M ↦ complex_abs_re_conj_mul_le (FL (-M)) (FL₁ (-M)))
  have hLHS_lim : Tendsto (fun M : ℝ ↦ ∫ t in Set.Ioc 0 M, ‖h₁ t‖ ^ 2) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), ‖h₁ t‖ ^ 2)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hi_h₁.integrableOn tendsto_id).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hM ↦ intervalIntegral.integral_of_le hM)
  have hRHS1_lim : Tendsto (fun M : ℝ ↦ ∫ t in Set.Ioc 0 M, ‖h t‖ * ‖h₂ t‖) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), ‖h t‖ * ‖h₂ t‖)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hi_h_h₂.integrableOn tendsto_id).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hM ↦ intervalIntegral.integral_of_le hM)
  have hRHS2_lim : Tendsto (fun M : ℝ ↦ ∫ t in Set.Ioc (-M) 0, ‖FL t‖ * ‖FL₂ t‖) atTop
      (𝓝 (∫ t in Set.Iio (0 : ℝ), ‖FL t‖ * ‖FL₂ t‖)) := by
    rw [setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume) (a := (0 : ℝ)))]
    exact ((intervalIntegral_tendsto_integral_Iic 0 hi_FL_FL₂.integrableOn tendsto_id).comp
      tendsto_neg_atTop_atBot).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hM ↦
        intervalIntegral.integral_of_le (by linarith))
  have hmain : ∫ t in Set.Ioi (0 : ℝ), ‖h₁ t‖ ^ 2 ≤
      (∫ t in Set.Ioi (0 : ℝ), ‖h t‖ * ‖h₂ t‖) +
        (∫ t in Set.Iio (0 : ℝ), ‖FL t‖ * ‖FL₂ t‖) := by
    have hRHS_lim := ((hRHS1_lim.add hRHS2_lim).add hu_lim.abs).add hv_lim.abs
    simpa using le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun M ↦ by
      rcases le_total 0 M with hM | hM
      · exact hM_bound M hM
      · rw [Set.Ioc_eq_empty (not_lt.mpr hM), setIntegral_empty]
        have hn1 : 0 ≤ ∫ t in (∅ : Set ℝ), ‖h t‖ * ‖h₂ t‖ := by simp
        have hn2 : 0 ≤ ∫ t in Set.Ioc (-M) 0, ‖FL t‖ * ‖FL₂ t‖ :=
          integral_nonneg fun _ ↦ by positivity
        linarith [abs_nonneg (u M), abs_nonneg (v (-M))]
  have hCS1 : ∫ t in Set.Ioi (0 : ℝ), ‖h t‖ * ‖h₂ t‖ ≤
      √(∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2) * √(∫ t in Set.Ioi (0 : ℝ), ‖h t‖ ^ 2) := by
    rw [mul_comm (√(∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2))]
    exact integral_mul_le_sqrt_mul_sqrt hi_h.integrableOn hi_h₂.integrableOn hi_h_h₂.integrableOn
  have hCS2 : ∫ t in Set.Iio (0 : ℝ), ‖FL t‖ * ‖FL₂ t‖ ≤
      √(∫ t in Set.Iio (0 : ℝ), ‖FL₂ t‖ ^ 2) * √(∫ t in Set.Iio (0 : ℝ), ‖FL t‖ ^ 2) := by
    rw [mul_comm (√(∫ t in Set.Iio (0 : ℝ), ‖FL₂ t‖ ^ 2))]
    exact integral_mul_le_sqrt_mul_sqrt hi_FL.integrableOn hi_FL₂.integrableOn
      hi_FL_FL₂.integrableOn
  have hneg_Iio (φ : ℝ → ℝ) :
      ∫ t in Set.Iio (0 : ℝ), φ (-t) = ∫ u in Set.Ioi (0 : ℝ), φ u := by
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding φ (Set.Ioi 0)
  have hscale_Ioi (φ : ℝ → ℝ) :
      ∫ u in Set.Ioi (0 : ℝ), φ (2 * u) = 2⁻¹ * ∫ v in Set.Ioi (0 : ℝ), φ v := by
    simpa [smul_eq_mul, mul_zero] using
      MeasureTheory.integral_comp_mul_left_Ioi φ 0 (by norm_num : (0 : ℝ) < 2)
  have hFL_bd : ∫ t in Set.Iio (0 : ℝ), ‖FL t‖ ^ 2 ≤ 22 * ∫ u in Set.Ioi (0 : ℝ), ‖h u‖ ^ 2 := by
    have hpt (t : ℝ) : ‖FL t‖ ^ 2 ≤ 18 * ‖h (-t)‖ ^ 2 + 8 * ‖h (-2 * t)‖ ^ 2 := by
      have h3 : ‖(3 : ℂ) * h (-t)‖ = 3 * ‖h (-t)‖ := by rw [norm_mul, Complex.norm_ofNat]
      have h2 : ‖(2 : ℂ) * h (-2 * t)‖ = 2 * ‖h (-2 * t)‖ := by rw [norm_mul, Complex.norm_ofNat]
      have htri : ‖FL t‖ ≤ 3 * ‖h (-t)‖ + 2 * ‖h (-2 * t)‖ :=
        (norm_sub_le _ _).trans (add_le_add h3.le h2.le)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (3 * ‖h (-t)‖ - 2 * ‖h (-2 * t)‖)]
    have hi_r : IntegrableOn (fun t ↦ 18 * ‖h (-t)‖ ^ 2 + 8 * ‖h (-2 * t)‖ ^ 2) (Set.Iio 0) :=
      ((hi_h.comp_neg.const_mul 18).add (hi_h_comp2.const_mul 8)).integrableOn
    calc ∫ t in Set.Iio (0 : ℝ), ‖FL t‖ ^ 2
        ≤ ∫ t in Set.Iio (0 : ℝ), (18 * ‖h (-t)‖ ^ 2 + 8 * ‖h (-2 * t)‖ ^ 2) :=
          integral_mono_ae hi_FL.integrableOn hi_r (Eventually.of_forall hpt)
      _ = 18 * (∫ t in Set.Iio (0 : ℝ), ‖h (-t)‖ ^ 2) +
            8 * (∫ t in Set.Iio (0 : ℝ), ‖h (2 * (-t))‖ ^ 2) := by
          rw [integral_add (hi_h.comp_neg.const_mul 18).integrableOn
              (hi_h_comp2.const_mul 8).integrableOn,
            integral_const_mul, integral_const_mul,
            show (fun t : ℝ ↦ ‖h (-2 * t)‖ ^ 2) = fun t ↦ ‖h (2 * (-t))‖ ^ 2 by
              ext t; ring_nf]
      _ = 18 * (∫ u in Set.Ioi (0 : ℝ), ‖h u‖ ^ 2) +
            8 * (2⁻¹ * ∫ v in Set.Ioi (0 : ℝ), ‖h v‖ ^ 2) := by
          rw [hneg_Iio (fun u ↦ ‖h u‖ ^ 2), hneg_Iio (fun u ↦ ‖h (2 * u)‖ ^ 2),
            hscale_Ioi (fun v ↦ ‖h v‖ ^ 2)]
      _ = 22 * ∫ u in Set.Ioi (0 : ℝ), ‖h u‖ ^ 2 := by ring
  have hFL₂_bd :
      ∫ t in Set.Iio (0 : ℝ), ‖FL₂ t‖ ^ 2 ≤ 82 * ∫ u in Set.Ioi (0 : ℝ), ‖h₂ u‖ ^ 2 := by
    have hpt (t : ℝ) : ‖FL₂ t‖ ^ 2 ≤ 18 * ‖h₂ (-t)‖ ^ 2 + 128 * ‖h₂ (-2 * t)‖ ^ 2 := by
      have h3 : ‖(3 : ℂ) * h₂ (-t)‖ = 3 * ‖h₂ (-t)‖ := by rw [norm_mul, Complex.norm_ofNat]
      have h8 : ‖(8 : ℂ) * h₂ (-2 * t)‖ = 8 * ‖h₂ (-2 * t)‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      have htri : ‖FL₂ t‖ ≤ 3 * ‖h₂ (-t)‖ + 8 * ‖h₂ (-2 * t)‖ :=
        (norm_sub_le _ _).trans (add_le_add h3.le h8.le)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (3 * ‖h₂ (-t)‖ - 8 * ‖h₂ (-2 * t)‖)]
    have hi_r : IntegrableOn (fun t ↦ 18 * ‖h₂ (-t)‖ ^ 2 + 128 * ‖h₂ (-2 * t)‖ ^ 2) (Set.Iio 0) :=
      ((hi_h₂.comp_neg.const_mul 18).add (hi_h₂_comp2.const_mul 128)).integrableOn
    calc ∫ t in Set.Iio (0 : ℝ), ‖FL₂ t‖ ^ 2
        ≤ ∫ t in Set.Iio (0 : ℝ), (18 * ‖h₂ (-t)‖ ^ 2 + 128 * ‖h₂ (-2 * t)‖ ^ 2) :=
          integral_mono_ae hi_FL₂.integrableOn hi_r (Eventually.of_forall hpt)
      _ = 18 * (∫ t in Set.Iio (0 : ℝ), ‖h₂ (-t)‖ ^ 2) +
            128 * (∫ t in Set.Iio (0 : ℝ), ‖h₂ (2 * (-t))‖ ^ 2) := by
          rw [integral_add (hi_h₂.comp_neg.const_mul 18).integrableOn
              (hi_h₂_comp2.const_mul 128).integrableOn,
            integral_const_mul, integral_const_mul,
            show (fun t : ℝ ↦ ‖h₂ (-2 * t)‖ ^ 2) = fun t ↦ ‖h₂ (2 * (-t))‖ ^ 2 by
              ext t; ring_nf]
      _ = 18 * (∫ u in Set.Ioi (0 : ℝ), ‖h₂ u‖ ^ 2) +
            128 * (2⁻¹ * ∫ v in Set.Ioi (0 : ℝ), ‖h₂ v‖ ^ 2) := by
          rw [hneg_Iio (fun u ↦ ‖h₂ u‖ ^ 2), hneg_Iio (fun u ↦ ‖h₂ (2 * u)‖ ^ 2),
            hscale_Ioi (fun v ↦ ‖h₂ v‖ ^ 2)]
      _ = 82 * ∫ u in Set.Ioi (0 : ℝ), ‖h₂ u‖ ^ 2 := by ring
  have h1804 : √(82 : ℝ) * √22 ≤ 43 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hCS2' : ∫ t in Set.Iio (0 : ℝ), ‖FL t‖ * ‖FL₂ t‖ ≤
      43 * √(∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2) * √(∫ t in Set.Ioi (0 : ℝ), ‖h t‖ ^ 2) := by
    calc ∫ t in Set.Iio (0 : ℝ), ‖FL t‖ * ‖FL₂ t‖
        ≤ √(∫ t in Set.Iio (0 : ℝ), ‖FL₂ t‖ ^ 2) * √(∫ t in Set.Iio (0 : ℝ), ‖FL t‖ ^ 2) := hCS2
      _ ≤ √(82 * ∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2) *
            √(22 * ∫ t in Set.Ioi (0 : ℝ), ‖h t‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hFL₂_bd) (Real.sqrt_le_sqrt hFL_bd)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (√(82 : ℝ) * √22) * √(∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2) *
            √(∫ t in Set.Ioi (0 : ℝ), ‖h t‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 43 * √(∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2) *
            √(∫ t in Set.Ioi (0 : ℝ), ‖h t‖ ^ 2) := by
          gcongr
  have hshift (φ : ℝ → ℝ) :
      ∫ t in Set.Ioi (0 : ℝ), φ (t + a) = ∫ s in Set.Ioi a, φ s := by
    have hpre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi (0 : ℝ) := by ext t; simp
    rw [← hpre]
    exact (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a) φ (Set.Ioi a)
  rw [← hshift (fun s ↦ ‖deriv g s‖ ^ 2), ← hshift (fun s ↦ ‖deriv (deriv g) s‖ ^ 2),
    ← hshift (fun s ↦ ‖g s‖ ^ 2)]
  change ∫ t in Set.Ioi (0 : ℝ), ‖h₁ t‖ ^ 2 ≤
    44 * √(∫ t in Set.Ioi (0 : ℝ), ‖h₂ t‖ ^ 2) * √(∫ t in Set.Ioi (0 : ℝ), ‖h t‖ ^ 2)
  linarith

/-- **1D half-line second-order Schwartz interpolation on `(-∞, b)`**:
for every `b : ℝ` and `g : 𝓢(ℝ, ℂ)`,
`∫_{-∞}^{b} ‖g'(t)‖² dt ≤ 44 (∫_{-∞}^{b} ‖g''(t)‖² dt)^{1/2} (∫_{-∞}^{b} ‖g(t)‖² dt)^{1/2}`. -/
theorem integral_norm_deriv_sq_Iio_le_schwartz (b : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∫ t in Set.Iio b, ‖deriv g t‖ ^ 2 ≤
      44 * √(∫ t in Set.Iio b, ‖deriv (deriv g) t‖ ^ 2) * √(∫ t in Set.Iio b, ‖g t‖ ^ 2) := by
  let g_neg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv g
  have h_neg_val (t : ℝ) : g_neg t = g (-t) := rfl
  have h_neg_d1 (t : ℝ) : deriv g_neg t = -deriv g (-t) := by
    have hd : HasDerivAt (fun s : ℝ ↦ g (-s)) (-deriv g (-t)) t := by
      convert (((g.smooth ⊤).differentiable (by simp) (-t)).hasDerivAt.scomp t
        (hasDerivAt_neg t)) using 1
      · rfl
      · simp
    rw [show (g_neg : ℝ → ℂ) = fun s ↦ g (-s) from rfl]
    exact hd.deriv
  have h_neg_d2 (t : ℝ) : deriv (deriv g_neg) t = deriv (deriv g) (-t) := by
    have hd1 : deriv (g_neg : ℝ → ℂ) = fun s ↦ -deriv g (-s) := funext h_neg_d1
    have hg1_cd : ContDiff ℝ ∞ (deriv (g : ℝ → ℂ)) := by
      simpa only [schwartz_deriv_eq_lineDerivOp] using (∂_{(1 : ℝ)} g).smooth ⊤
    have hd : HasDerivAt (fun s : ℝ ↦ -deriv g (-s)) (deriv (deriv g) (-t)) t := by
      convert (((hg1_cd.differentiable (by simp) (-t)).hasDerivAt.scomp t
        (hasDerivAt_neg t)).neg) using 1
      · rfl
      · simp
    rw [hd1]
    exact hd.deriv
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : Neg.neg ⁻¹' Set.Iio b = Set.Ioi (-b) := by ext t; simp
  have hI (φ : ℝ → ℝ) : ∫ s in Set.Ioi (-b), φ (-s) = ∫ t in Set.Iio b, φ t := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding φ (Set.Iio b)
  have hmain := integral_norm_deriv_sq_Ioi_le_schwartz (-b) g_neg
  have h0 : ∫ s in Set.Ioi (-b), ‖g_neg s‖ ^ 2 = ∫ t in Set.Iio b, ‖g t‖ ^ 2 := by
    simpa only [h_neg_val] using hI (fun t ↦ ‖g t‖ ^ 2)
  have h1 : ∫ s in Set.Ioi (-b), ‖deriv g_neg s‖ ^ 2 = ∫ t in Set.Iio b, ‖deriv g t‖ ^ 2 := by
    simpa only [h_neg_d1, norm_neg] using hI (fun t ↦ ‖deriv g t‖ ^ 2)
  have h2 : ∫ s in Set.Ioi (-b), ‖deriv (deriv g_neg) s‖ ^ 2 =
      ∫ t in Set.Iio b, ‖deriv (deriv g) t‖ ^ 2 := by
    simpa only [h_neg_d2] using hI (fun t ↦ ‖deriv (deriv g) t‖ ^ 2)
  rwa [h0, h1, h2] at hmain

/-- **1D exterior-interval second-order Schwartz interpolation on `(-∞, -a) ∪ (a, ∞)`**
(`0 ≤ a`). -/
theorem integral_norm_deriv_sq_exterior_interval_le_schwartz {a : ℝ} (ha : 0 ≤ a)
    (g : 𝓢(ℝ, ℂ)) :
    ∫ t in Set.Iio (-a) ∪ Set.Ioi a, ‖deriv g t‖ ^ 2 ≤
      44 * √(∫ t in Set.Iio (-a) ∪ Set.Ioi a, ‖deriv (deriv g) t‖ ^ 2) *
        √(∫ t in Set.Iio (-a) ∪ Set.Ioi a, ‖g t‖ ^ 2) := by
  have hdisj : Disjoint (Set.Iio (-a)) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.out, ht2.out]
  have hU (φ : ℝ → ℝ) (hφ : Integrable φ volume) :
      ∫ t in Set.Iio (-a) ∪ Set.Ioi a, φ t =
        (∫ t in Set.Iio (-a), φ t) + (∫ t in Set.Ioi a, φ t) :=
    setIntegral_union hdisj measurableSet_Ioi hφ.integrableOn hφ.integrableOn
  rw [hU _ (schwartz_integrable_deriv_norm_sq g),
    hU _ (schwartz_integrable_deriv_deriv_norm_sq g),
    hU _ (schwartz_integrable_norm_sq g)]
  have hL := integral_norm_deriv_sq_Iio_le_schwartz (-a) g
  have hR := integral_norm_deriv_sq_Ioi_le_schwartz a g
  have hnnL2 : 0 ≤ ∫ t in Set.Iio (-a), ‖deriv (deriv g) t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _
  have hnnR2 : 0 ≤ ∫ t in Set.Ioi a, ‖deriv (deriv g) t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hnnL0 : 0 ≤ ∫ t in Set.Iio (-a), ‖g t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _
  have hnnR0 : 0 ≤ ∫ t in Set.Ioi a, ‖g t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hcs := two_term_cauchy_schwarz hnnL2 hnnR2 hnnL0 hnnR0
  nlinarith

/-- **1D whole-line second-order Schwartz interpolation**. -/
theorem integral_norm_deriv_sq_univ_le_schwartz (g : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, ‖deriv g t‖ ^ 2 ≤
      44 * √(∫ t : ℝ, ‖deriv (deriv g) t‖ ^ 2) * √(∫ t : ℝ, ‖g t‖ ^ 2) := by
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hU (φ : ℝ → ℝ) : ∫ t : ℝ, φ t = ∫ t in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), φ t := by
    rw [hcompl, ← setIntegral_univ]
    have hae : ({0} : Set ℝ)ᶜ =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ, compl_compl]
      exact measure_singleton (0 : ℝ)
    exact (setIntegral_congr_set hae).symm
  rw [hU _, hU (fun t ↦ ‖deriv (deriv g) t‖ ^ 2), hU (fun t ↦ ‖g t‖ ^ 2)]
  simpa only [neg_zero] using integral_norm_deriv_sq_exterior_interval_le_schwartz le_rfl g

end HalfLineSchwartz

section ExteriorBallHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sobolevH2Value_toBesselPotential (φ : 𝓢(E, ℂ)) :
    sobolevH2Value (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = φ.toLp 2 volume := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toDistr_sobolevH2Value, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_toLp_eq]

private lemma sobolevH2Partial_toBesselPotential (v : E) (φ : 𝓢(E, ℂ)) :
    sobolevH2Partial v (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) =
      (∂_{v} φ).toLp 2 volume := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toDistr_sobolevH2Partial, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_toLp_eq]
  simpa using TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (μ := volume) φ v

private lemma sobolevH2SecondPartial_toBesselPotential (v w : E) (φ : 𝓢(E, ℂ)) :
    sobolevH2SecondPartial v w (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) =
      (∂_{v} (∂_{w} φ)).toLp 2 volume := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toDistr_sobolevH2SecondPartial, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_toLp_eq]
  have h1 := TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (μ := volume) φ w
  have h2 := TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (μ := volume)
    (∂_{w} φ) v
  simpa [h1] using h2

private lemma sobolevH2Laplacian_toBesselPotential (φ : 𝓢(E, ℂ)) :
    sobolevH2Laplacian (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = (Δ φ).toLp 2 volume := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toDistr_sobolevH2Laplacian, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_toLp_eq]
  simp only [TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

private lemma setIntegral_norm_sq_tendsto_of_tendsto_lp {S : Set E}
    {f : ℕ → Lp ℂ 2 (volume : Measure E)} {f₀ : Lp ℂ 2 (volume : Measure E)}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun k ↦ ∫ x in S, ‖(f k : E → ℂ) x‖ ^ 2) atTop
      (𝓝 (∫ x in S, ‖(f₀ : E → ℂ) x‖ ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd (k : ℕ) :
      ‖(∫ x in S, ‖(f k : E → ℂ) x‖ ^ 2) - (∫ x in S, ‖(f₀ : E → ℂ) x‖ ^ 2)‖ ≤
        ‖f k - f₀‖ * √(2 * ‖f k‖ ^ 2 + 2 * ‖f₀‖ ^ 2) := by
    have hi1 : Integrable (fun x ↦ ‖(f k : E → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp (f k)).integrable_norm_pow two_ne_zero
    have hi0 : Integrable (fun x ↦ ‖(f₀ : E → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp f₀).integrable_norm_pow two_ne_zero
    have hid : Integrable (fun x ↦ ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp (f k - f₀)).integrable_norm_pow two_ne_zero
    have hisum : Integrable (fun x ↦ (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2) volume := by
      refine ((hi1.const_mul 2).add (hi0.const_mul 2)).mono'
        (((Lp.aestronglyMeasurable (f k)).norm.add
          (Lp.aestronglyMeasurable f₀).norm).pow 2) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2 ≤
        2 * ‖(f k : E → ℂ) x‖ ^ 2 + 2 * ‖(f₀ : E → ℂ) x‖ ^ 2
      nlinarith [sq_nonneg (‖(f k : E → ℂ) x‖ - ‖(f₀ : E → ℂ) x‖)]
    have himul :
        Integrable
          (fun x ↦ ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ *
            (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖)) volume := by
      refine ((hid.add hisum).const_mul (2⁻¹ : ℝ)).mono'
        ((Lp.aestronglyMeasurable (f k - f₀)).norm.mul
          ((Lp.aestronglyMeasurable (f k)).norm.add (Lp.aestronglyMeasurable f₀).norm))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      change ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ * (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ≤
        2⁻¹ * (‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ ^ 2 +
          (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2)
      nlinarith [sq_nonneg (‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ -
        (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖))]
    have hpt :
        ∀ᵐ x ∂(volume.restrict S),
          ‖‖(f k : E → ℂ) x‖ ^ 2 - ‖(f₀ : E → ℂ) x‖ ^ 2‖ ≤
            ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ *
              (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (f k) f₀)] with x hx
      rw [Real.norm_eq_abs,
        show ‖(f k : E → ℂ) x‖ ^ 2 - ‖(f₀ : E → ℂ) x‖ ^ 2 =
          (‖(f k : E → ℂ) x‖ - ‖(f₀ : E → ℂ) x‖) * (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) by
            ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖)]
      gcongr
      rw [hx, Pi.sub_apply]
      exact abs_norm_sub_norm_le _ _
    have hstep1 :
        ‖(∫ x in S, ‖(f k : E → ℂ) x‖ ^ 2) - (∫ x in S, ‖(f₀ : E → ℂ) x‖ ^ 2)‖ ≤
          ∫ x in S, ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ *
            (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) := by
      rw [← integral_sub hi1.integrableOn hi0.integrableOn]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hi1.integrableOn.sub hi0.integrableOn).norm himul.integrableOn hpt)
    have hCS := integral_mul_le_sqrt_mul_sqrt (hid.integrableOn (s := S))
      (hisum.integrableOn (s := S)) (himul.integrableOn (s := S))
    have hd_le : ∫ x in S, ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ ^ 2 ≤ ‖f k - f₀‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (f k - f₀)]
      exact setIntegral_le_integral hid (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hs_le : ∫ x in S, (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2 ≤
        2 * ‖f k‖ ^ 2 + 2 * ‖f₀‖ ^ 2 := by
      have h1 : ∫ x in S, (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2 ≤
          ∫ x : E, (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2 :=
        setIntegral_le_integral hisum (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have h2 : ∫ x : E, (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2 ≤
          ∫ x : E, (2 * ‖(f k : E → ℂ) x‖ ^ 2 + 2 * ‖(f₀ : E → ℂ) x‖ ^ 2) := by
        refine integral_mono_ae hisum
          (((hi1.const_mul 2).add (hi0.const_mul 2)).congr (Eventually.of_forall fun _ ↦ rfl))
          (Eventually.of_forall fun x ↦ ?_)
        nlinarith [sq_nonneg (‖(f k : E → ℂ) x‖ - ‖(f₀ : E → ℂ) x‖)]
      rw [integral_add (hi1.const_mul 2) (hi0.const_mul 2), integral_const_mul,
        integral_const_mul, Lp.integral_norm_sq_eq_norm_sq,
        Lp.integral_norm_sq_eq_norm_sq] at h2
      exact h1.trans h2
    calc ‖(∫ x in S, ‖(f k : E → ℂ) x‖ ^ 2) - (∫ x in S, ‖(f₀ : E → ℂ) x‖ ^ 2)‖
        ≤ √(∫ x in S, ‖((f k - f₀ : Lp ℂ 2 volume) : E → ℂ) x‖ ^ 2) *
            √(∫ x in S, (‖(f k : E → ℂ) x‖ + ‖(f₀ : E → ℂ) x‖) ^ 2) := hstep1.trans hCS
      _ ≤ √(‖f k - f₀‖ ^ 2) * √(2 * ‖f k‖ ^ 2 + 2 * ‖f₀‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hd_le) (Real.sqrt_le_sqrt hs_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖f k - f₀‖ * √(2 * ‖f k‖ ^ 2 + 2 * ‖f₀‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  have hlim : Tendsto (fun k ↦ ‖f k - f₀‖ * √(2 * ‖f k‖ ^ 2 + 2 * ‖f₀‖ ^ 2)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ ‖f k - f₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hf
    have hnorm : Tendsto (fun k ↦ √(2 * ‖f k‖ ^ 2 + 2 * ‖f₀‖ ^ 2)) atTop
        (𝓝 √(2 * ‖f₀‖ ^ 2 + 2 * ‖f₀‖ ^ 2)) :=
      (((hf.norm.pow 2).const_mul 2).add tendsto_const_nhds).sqrt
    simpa using hdiff.mul hnorm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbd)

private lemma exterior_ball_partial_schwartz_le (hdim : 0 < Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι) (R : ℝ) (φ : 𝓢(E, ℂ)) :
    ∫ x in {x : E | R < ‖x‖}, ‖(∂_{b i} φ) x‖ ^ 2 ≤
      44 * √(∫ x in {x : E | R < ‖x‖}, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2) *
        √(∫ x in {x : E | R < ‖x‖}, ‖φ x‖ ^ 2) := by
  let n : ℕ := Fintype.card ι - 1
  have hcard : Fintype.card ι = n + 1 := by
    have hfin := Module.finrank_eq_card_basis b.toBasis
    omega
  let σ : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard
  let b' : OrthonormalBasis (Fin (n + 1)) ℝ E := b.reindex σ
  let k : Fin (n + 1) := σ i
  have hbk : b' k = b i := by simp [b', k]
  let splitLE : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun p ↦ k.insertNth p.2 p.1
      invFun := fun f ↦ (fun j ↦ f (k.succAbove j), f k)
      map_add' := fun p q ↦ by
        ext m
        refine k.succAboveCases (by simp) (fun j ↦ by simp) m
      map_smul' := fun c p ↦ by
        ext m
        refine k.succAboveCases (by simp) (fun j ↦ by simp) m
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun f ↦ by
        ext m
        refine k.succAboveCases (by simp) (fun j ↦ by simp) m }
  let L : ((Fin n → ℝ) × ℝ) ≃L[ℝ] E :=
    ((splitLE.trans (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm).trans
      b'.repr.symm.toLinearEquiv).toContinuousLinearEquiv
  have hL_apply (y : Fin n → ℝ) (t : ℝ) :
      L (y, t) = b'.repr.symm (WithLp.toLp 2 (k.insertNth t y)) := rfl
  have hL_01 : L (0, 1) = b i := by
    rw [hL_apply, ← hbk, ← b'.repr_symm_single k]
    congr 1
    ext m
    refine k.succAboveCases ?_ (fun j ↦ ?_) m
    · simp
    · simp [EuclideanSpace.single, k.succAbove_ne j]
  have hL_norm_sq (y : Fin n → ℝ) (t : ℝ) :
      ‖L (y, t)‖ ^ 2 = t ^ 2 + ∑ j : Fin n, y j ^ 2 := by
    rw [hL_apply, b'.repr.symm.norm_map, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Real.norm_eq_abs, sq_abs]
  have hL_mp : MeasurePreserving (L : (Fin n → ℝ) × ℝ → E) volume volume := by
    have hswap : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ))
        volume volume := by
      simpa only [← Measure.volume_eq_prod] using
        (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
          (ν := (volume : Measure ℝ)))
    have hpi : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
    have hcomp :=
      (((b'.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin (n + 1)))).comp
        hpi).comp hswap)
    have hfun :
        (((⇑b'.repr.symm ∘ WithLp.toLp 2) ∘
            ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm) ∘
          Prod.swap) = (L : (Fin n → ℝ) × ℝ → E) := by
      ext ⟨y, t⟩
      rfl
    rwa [hfun] at hcomp
  let S : Set E := {x : E | R < ‖x‖}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  let slice (y : Fin n → ℝ) : Set ℝ := {t : ℝ | R < ‖L (y, t)‖}
  have hslice_meas (y : Fin n → ℝ) : MeasurableSet (slice y) :=
    (isOpen_lt continuous_const
      (L.continuous.comp (continuous_const.prodMk continuous_id)).norm).measurableSet
  have hfubini (Φ : 𝓢(E, ℂ)) :
      Integrable (fun y : Fin n → ℝ ↦ ∫ t in slice y, ‖Φ (L (y, t))‖ ^ 2) volume ∧
        ∫ x in S, ‖Φ x‖ ^ 2 = ∫ y : Fin n → ℝ, ∫ t in slice y, ‖Φ (L (y, t))‖ ^ 2 := by
    have hintE : Integrable (S.indicator fun x : E ↦ ‖Φ x‖ ^ 2) volume :=
      ((Φ.memLp 2 volume).integrable_norm_pow two_ne_zero).indicator hS_meas
    have hintP : Integrable (fun p : (Fin n → ℝ) × ℝ ↦
        (L ⁻¹' S).indicator (fun p ↦ ‖Φ (L p)‖ ^ 2) p) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h1 := (hL_mp.integrable_comp_emb L.toHomeomorph.measurableEmbedding).mpr hintE
      refine h1.congr (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : L p ∈ S <;> simp [hp]
    have hinner (y : Fin n → ℝ) :
        (∫ t : ℝ, (L ⁻¹' S).indicator (fun p ↦ ‖Φ (L p)‖ ^ 2) (y, t)) =
          ∫ t in slice y, ‖Φ (L (y, t))‖ ^ 2 := by
      rw [← integral_indicator (hslice_meas y)]
      congr 1
    refine ⟨?_, ?_⟩
    · simpa only [hinner] using hintP.integral_prod_left
    · rw [← integral_indicator hS_meas, ← hL_mp.integral_comp L.toHomeomorph.measurableEmbedding,
        Measure.volume_eq_prod]
      have hrew : (fun p : (Fin n → ℝ) × ℝ ↦ S.indicator (fun x ↦ ‖Φ x‖ ^ 2) (L p)) =
          fun p ↦ (L ⁻¹' S).indicator (fun p ↦ ‖Φ (L p)‖ ^ 2) p := by
        ext p; by_cases hp : L p ∈ S <;> simp [hp]
      rw [hrew, integral_prod _ hintP]
      simp_rw [hinner]
  let ψ : 𝓢((Fin n → ℝ) × ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L φ
  have hslice_deriv (y : Fin n → ℝ) (Φ : 𝓢(E, ℂ)) :
      deriv (SchwartzMap.sliceRightCLM ℂ y (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L Φ) :
          ℝ → ℂ) =
        fun t ↦ (∂_{b i} Φ) (L (y, t)) := by
    ext t
    rw [schwartz_deriv_eq_lineDerivOp, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.coe_sliceRightCLM]
    have hcomp :
        HasFDerivAt (fun s : ℝ ↦ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L Φ) (y, s))
          ((fderiv ℝ (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L Φ)) (y, t)).comp
            (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)) t := by
      have h1 := ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L Φ).smooth ⊤).differentiable
        (by simp) (y, t) |>.hasFDerivAt
      exact h1.comp t ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ (0, 1) L Φ, hL_01]
    rfl
  have h1D (y : Fin n → ℝ) :
      ∫ t in slice y, ‖(∂_{b i} φ) (L (y, t))‖ ^ 2 ≤
        44 * √(∫ t in slice y, ‖(∂_{b i} (∂_{b i} φ)) (L (y, t))‖ ^ 2) *
          √(∫ t in slice y, ‖φ (L (y, t))‖ ^ 2) := by
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.sliceRightCLM ℂ y ψ
    have hg0 (t : ℝ) : g t = φ (L (y, t)) := by rw [SchwartzMap.sliceRightCLM_apply]; rfl
    have hg1 : deriv (g : ℝ → ℂ) = fun t ↦ (∂_{b i} φ) (L (y, t)) := hslice_deriv y φ
    have hg2 : deriv (deriv (g : ℝ → ℂ)) = fun t ↦ (∂_{b i} (∂_{b i} φ)) (L (y, t)) := by
      rw [hg1]
      have hsub :
          (fun t ↦ (∂_{b i} φ) (L (y, t))) =
            ⇑(SchwartzMap.sliceRightCLM ℂ y
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L (∂_{b i} φ))) := by
        ext t; rw [SchwartzMap.sliceRightCLM_apply]; rfl
      rw [hsub]
      exact hslice_deriv y (∂_{b i} φ)
    simp_rw [← hg0, ← congrFun hg1, ← congrFun hg2]
    by_cases hcase : R < 0 ∨ R ^ 2 < ∑ j : Fin n, y j ^ 2
    · have huniv : slice y = Set.univ := by
        ext t
        simp only [slice, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases hcase with hR | hy
        · exact hR.trans_le (norm_nonneg _)
        · have hsq : R ^ 2 < ‖L (y, t)‖ ^ 2 := by
            rw [hL_norm_sq]; linarith [sq_nonneg t]
          exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
      rw [huniv, setIntegral_univ, setIntegral_univ, setIntegral_univ]
      exact integral_norm_deriv_sq_univ_le_schwartz g
    · push Not at hcase
      set a : ℝ := √(R ^ 2 - ∑ j : Fin n, y j ^ 2)
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = R ^ 2 - ∑ j : Fin n, y j ^ 2 :=
        Real.sq_sqrt (sub_nonneg.mpr hcase.2)
      have hext : slice y = Set.Iio (-a) ∪ Set.Ioi a := by
        ext t
        simp only [slice, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        have h1 : R < ‖L (y, t)‖ ↔ R ^ 2 < ‖L (y, t)‖ ^ 2 :=
          (sq_lt_sq₀ hcase.1 (norm_nonneg _)).symm
        rw [h1, hL_norm_sq]
        have h2 : R ^ 2 < t ^ 2 + ∑ j : Fin n, y j ^ 2 ↔ a ^ 2 < t ^ 2 := by
          constructor <;> intro h <;> linarith
        rw [h2, sq_lt_sq, abs_of_nonneg ha, lt_abs, or_comm, lt_neg]
      rw [hext]
      exact integral_norm_deriv_sq_exterior_interval_le_schwartz ha g
  obtain ⟨hi1, heq1⟩ := hfubini (∂_{b i} φ)
  obtain ⟨hi2, heq2⟩ := hfubini (∂_{b i} (∂_{b i} φ))
  obtain ⟨hi0, heq0⟩ := hfubini φ
  rw [heq1, heq2, heq0]
  let A : (Fin n → ℝ) → ℝ := fun y ↦ √(∫ t in slice y, ‖(∂_{b i} (∂_{b i} φ)) (L (y, t))‖ ^ 2)
  let B : (Fin n → ℝ) → ℝ := fun y ↦ √(∫ t in slice y, ‖φ (L (y, t))‖ ^ 2)
  have hA2 (y : Fin n → ℝ) : A y ^ 2 = ∫ t in slice y, ‖(∂_{b i} (∂_{b i} φ)) (L (y, t))‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 (y : Fin n → ℝ) : B y ^ 2 = ∫ t in slice y, ‖φ (L (y, t))‖ ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hiA2 : Integrable (fun y ↦ A y ^ 2) volume := by simpa only [hA2] using hi2
  have hiB2 : Integrable (fun y ↦ B y ^ 2) volume := by simpa only [hB2] using hi0
  have hiAB : Integrable (fun y ↦ A y * B y) volume := by
    refine ((hiA2.add hiB2).const_mul (2⁻¹ : ℝ)).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hi2.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hi0.aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change A y * B y ≤ 2⁻¹ * (A y ^ 2 + B y ^ 2)
    nlinarith [sq_nonneg (A y - B y)]
  calc ∫ y : Fin n → ℝ, ∫ t in slice y, ‖(∂_{b i} φ) (L (y, t))‖ ^ 2
      ≤ ∫ y : Fin n → ℝ, 44 * (A y * B y) := by
        refine integral_mono_ae hi1 (hiAB.const_mul 44) (Eventually.of_forall fun y ↦ ?_)
        simpa only [A, B, mul_assoc] using h1D y
    _ = 44 * ∫ y : Fin n → ℝ, A y * B y := integral_const_mul _ _
    _ ≤ 44 * (√(∫ y : Fin n → ℝ, A y ^ 2) * √(∫ y : Fin n → ℝ, B y ^ 2)) := by
        gcongr; exact integral_mul_le_sqrt_mul_sqrt hiA2 hiB2 hiAB
    _ = 44 * √(∫ y : Fin n → ℝ, ∫ t in slice y, ‖(∂_{b i} (∂_{b i} φ)) (L (y, t))‖ ^ 2) *
          √(∫ y : Fin n → ℝ, ∫ t in slice y, ‖φ (L (y, t))‖ ^ 2) := by
        simp_rw [hA2, hB2]; ring

private lemma tendsto_finset_sum {α β : Type*} {l : Filter α} (s : Finset β)
    {f : β → α → ℝ} {a : β → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Exterior-ball full-Hessian interpolation on `H^{2}(E, ℂ)` (squared form)**:
for `0 < finrank ℝ E` and any orthonormal basis `b` of `E`, there exists an explicit
radius-independent constant `C > 0` such that every `R : ℝ` and `u : H^{2}(E, ℂ)` satisfy
`∑_i ∫_{‖x‖ > R} ‖∂_{b_i} u‖² ≤ C (∑_{i,j} ∫_{‖x‖ > R} ‖∂_{b_i} ∂_{b_j} u‖²)^{1/2}
(∫_{‖x‖ > R} ‖u‖²)^{1/2}`. -/
theorem exists_const_exterior_ball_grad_sq_le_hessian_mul_value
    (hdim : 0 < Module.finrank ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (u : H^{2}(E, ℂ)),
      (∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2) ≤
        C * √(∑ i : ι, ∑ j : ι,
            ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2) *
          √(∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Value u x‖ ^ 2) := by
  refine ⟨44 * √(Module.finrank ℝ E : ℝ), by positivity, fun R u ↦ ?_⟩
  let S : Set E := {x : E | R < ‖x‖}
  have hschwartz (φ : 𝓢(E, ℂ)) :
      let w := SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ
      (∑ i : ι, ∫ x in S, ‖sobolevH2Partial (b i) w x‖ ^ 2) ≤
        44 * √(Module.finrank ℝ E : ℝ) *
          √(∑ i : ι, ∑ j : ι, ∫ x in S, ‖sobolevH2SecondPartial (b i) (b j) w x‖ ^ 2) *
          √(∫ x in S, ‖sobolevH2Value w x‖ ^ 2) := by
    intro w
    have hv : ∫ x in S, ‖sobolevH2Value w x‖ ^ 2 = ∫ x in S, ‖φ x‖ ^ 2 := by
      rw [sobolevH2Value_toBesselPotential]
      exact integral_congr_ae (ae_restrict_of_ae <|
        (φ.coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
    have hp (i : ι) : ∫ x in S, ‖sobolevH2Partial (b i) w x‖ ^ 2 =
        ∫ x in S, ‖(∂_{b i} φ) x‖ ^ 2 := by
      rw [sobolevH2Partial_toBesselPotential]
      exact integral_congr_ae (ae_restrict_of_ae <|
        ((∂_{b i} φ).coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
    have hp2 (i j : ι) : ∫ x in S, ‖sobolevH2SecondPartial (b i) (b j) w x‖ ^ 2 =
        ∫ x in S, ‖(∂_{b i} (∂_{b j} φ)) x‖ ^ 2 := by
      rw [sobolevH2SecondPartial_toBesselPotential]
      exact integral_congr_ae (ae_restrict_of_ae <|
        ((∂_{b i} (∂_{b j} φ)).coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hv]
    simp_rw [hp, hp2]
    have hsum1 : ∑ i : ι, ∫ x in S, ‖(∂_{b i} φ) x‖ ^ 2 ≤
        44 * (∑ i : ι, √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) *
          √(∫ x in S, ‖φ x‖ ^ 2) := by
      calc ∑ i : ι, ∫ x in S, ‖(∂_{b i} φ) x‖ ^ 2
          ≤ ∑ i : ι, 44 * √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2) *
              √(∫ x in S, ‖φ x‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ exterior_ball_partial_schwartz_le hdim b i R φ
        _ = 44 * (∑ i : ι, √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) *
              √(∫ x in S, ‖φ x‖ ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hcs_sum : ∑ i : ι, √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2) ≤
        √(Module.finrank ℝ E : ℝ) *
          √(∑ i : ι, ∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2) := by
      have hsq : (∑ i : ι, √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) ^ 2 ≤
          (√(Module.finrank ℝ E : ℝ) *
            √(∑ i : ι, ∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) ^ 2 := by
        have h0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun _ ↦ (1 : ℝ)) (fun i ↦ √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one] at h0
        have hsq_int (i : ι) :
            √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2) ^ 2 =
              ∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2 :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
        simp_rw [hsq_int] at h0
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
          Module.finrank_eq_card_basis b.toBasis]
        exact h0
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiag : ∑ i : ι, ∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2 ≤
        ∑ i : ι, ∑ j : ι, ∫ x in S, ‖(∂_{b i} (∂_{b j} φ)) x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun j ↦ ∫ x in S, ‖(∂_{b i} (∂_{b j} φ)) x‖ ^ 2)
          (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hV_nn : 0 ≤ √(∫ x in S, ‖φ x‖ ^ 2) := Real.sqrt_nonneg _
    have hdim_nn : 0 ≤ √(Module.finrank ℝ E : ℝ) := Real.sqrt_nonneg _
    have h44_nn : (0 : ℝ) ≤ 44 := by norm_num
    have hstep1 :
        44 * (∑ i : ι, √(∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) * √(∫ x in S, ‖φ x‖ ^ 2) ≤
          44 * (√(Module.finrank ℝ E : ℝ) *
              √(∑ i : ι, ∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) *
            √(∫ x in S, ‖φ x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs_sum h44_nn) hV_nn
    have hstep2 :
        44 * (√(Module.finrank ℝ E : ℝ) *
              √(∑ i : ι, ∫ x in S, ‖(∂_{b i} (∂_{b i} φ)) x‖ ^ 2)) *
            √(∫ x in S, ‖φ x‖ ^ 2) ≤
          44 * (√(Module.finrank ℝ E : ℝ) *
              √(∑ i : ι, ∑ j : ι, ∫ x in S, ‖(∂_{b i} (∂_{b j} φ)) x‖ ^ 2)) *
            √(∫ x in S, ‖φ x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiag) hdim_nn) h44_nn)
        hV_nn
    have hstep3 :
        44 * (√(Module.finrank ℝ E : ℝ) *
              √(∑ i : ι, ∑ j : ι, ∫ x in S, ‖(∂_{b i} (∂_{b j} φ)) x‖ ^ 2)) *
            √(∫ x in S, ‖φ x‖ ^ 2) =
          44 * √(Module.finrank ℝ E : ℝ) *
            √(∑ i : ι, ∑ j : ι, ∫ x in S, ‖(∂_{b i} (∂_{b j} φ)) x‖ ^ 2) *
            √(∫ x in S, ‖φ x‖ ^ 2) := by
      ring
    exact ((hsum1.trans hstep1).trans hstep2).trans_eq hstep3
  have hdense :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2)
      2 ENNReal.ofNat_ne_top
  choose φ hφ using fun k : ℕ ↦
    Metric.denseRange_iff.mp hdense u (((k : ℝ) + 1)⁻¹) (by positivity)
  let w : ℕ → H^{2}(E, ℂ) := fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM 2 2 (φ k)
  have hw_lim : Tendsto w atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [dist_comm]
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (hφ k).trans (hinv.trans_lt (by simpa only [one_div] using hM))
  have hLHS : Tendsto (fun k ↦ ∑ i : ι, ∫ x in S, ‖sobolevH2Partial (b i) (w k) x‖ ^ 2) atTop
      (𝓝 (∑ i : ι, ∫ x in S, ‖sobolevH2Partial (b i) u x‖ ^ 2)) :=
    tendsto_finset_sum Finset.univ fun i _ ↦
      setIntegral_norm_sq_tendsto_of_tendsto_lp
        ((sobolevH2Partial (b i)).continuous.tendsto u |>.comp hw_lim)
  have hHess : Tendsto (fun k ↦ ∑ i : ι, ∑ j : ι,
      ∫ x in S, ‖sobolevH2SecondPartial (b i) (b j) (w k) x‖ ^ 2) atTop
      (𝓝 (∑ i : ι, ∑ j : ι, ∫ x in S, ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2)) :=
    tendsto_finset_sum Finset.univ fun i _ ↦
      tendsto_finset_sum Finset.univ fun j _ ↦
        setIntegral_norm_sq_tendsto_of_tendsto_lp
          ((sobolevH2SecondPartial (b i) (b j)).continuous.tendsto u |>.comp hw_lim)
  have hVal : Tendsto (fun k ↦ ∫ x in S, ‖sobolevH2Value (w k) x‖ ^ 2) atTop
      (𝓝 (∫ x in S, ‖sobolevH2Value u x‖ ^ 2)) :=
    setIntegral_norm_sq_tendsto_of_tendsto_lp
      (sobolevH2Value.continuous.tendsto u |>.comp hw_lim)
  have hRHS :=
    ((tendsto_const_nhds (x := 44 * √(Module.finrank ℝ E : ℝ))).mul hHess.sqrt).mul hVal.sqrt
  exact le_of_tendsto_of_tendsto' hLHS hRHS fun k ↦ hschwartz (φ k)

/-- **Exterior-ball full-Hessian interpolation on `H^{2}(E, ℂ)` (`L²`-norm form)**:
square-root form of `exists_const_exterior_ball_grad_sq_le_hessian_mul_value`. -/
theorem exists_const_exterior_ball_grad_le_hessian_rpow_half
    (hdim : 0 < Module.finrank ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (u : H^{2}(E, ℂ)),
      √(∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2) ≤
        C * (∑ i : ι, ∑ j : ι,
            ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2) ^
              (1 / 4 : ℝ) *
          (∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Value u x‖ ^ 2) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_const_exterior_ball_grad_sq_le_hessian_mul_value hdim b
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun R u ↦ ?_⟩
  set H : ℝ := ∑ i : ι, ∑ j : ι,
    ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2
  set V : ℝ := ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Value u x‖ ^ 2
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  calc √(∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2)
      ≤ √(C * √H * √V) := Real.sqrt_le_sqrt (hbd R u)
    _ = √C * √(√H) * √(√V) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC.le]
    _ = √C * H ^ (1 / 4 : ℝ) * V ^ (1 / 4 : ℝ) := by
        simp_rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul hH, ← Real.rpow_mul hV]
        norm_num

end ExteriorBallHessian

section ExteriorHarmonicCounterexample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exterior-harmonic `H^{2}(E, ℂ)` witness (`5 ≤ finrank ℝ E`)**: for every `R > 0`, there
exists `u : H^{2}(E, ℂ)` whose weak Laplacian vanishes almost everywhere on `{x : E | R < ‖x‖}`,
yet whose exterior-ball `L²` gradient energy is strictly positive. -/
theorem exists_exteriorHarmonic_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {R : ℝ} (hR : 0 < R) :
    ∃ u : H^{2}(E, ℂ),
      (∀ᵐ x ∂(volume.restrict {x : E | R < ‖x‖}), sobolevH2Laplacian u x = 0) ∧
      (∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Laplacian u x‖ ^ 2 = 0) ∧
      0 < ∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2 := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN5 : (5 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  let D : ℝ := (R / 2) ^ 2 - (R / 4) ^ 2
  have hD : 0 < D := by dsimp only [D]; nlinarith
  let cut : E → ℝ := fun x ↦ Real.smoothTransition ((‖x‖ ^ 2 - (R / 4) ^ 2) / D)
  have hcut_cd : ContDiff ℝ ∞ cut :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const D)
  have hcut_zero {x : E} (hx : ‖x‖ ≤ R / 4) : cut x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD.le
    have hsq : ‖x‖ ^ 2 ≤ (R / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith
  have hcut_one {x : E} (hx : R / 2 ≤ ‖x‖) : cut x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hD]
    have hsq : (R / 2) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    dsimp only [D]; linarith
  let f₀ : E → ℝ := fun x ↦ cut x * ‖x‖ ^ (2 - N)
  let f : E → ℂ := fun x ↦ (f₀ x : ℂ)
  have hf₀_zero {x : E} (hx : ‖x‖ ≤ R / 4) : f₀ x = 0 := by
    simp [f₀, hcut_zero hx]
  have hf₀_eq {x : E} (hx : R / 2 ≤ ‖x‖) : f₀ x = ‖x‖ ^ (2 - N) := by
    simp [f₀, hcut_one hx]
  have hf₀_cd : ContDiff ℝ ∞ f₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : (0 : ℝ) < R / 4)] with y hy
      exact hf₀_zero (mem_ball_zero_iff.mp hy).le
    · exact hcut_cd.contDiffAt.mul
        ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx))
  have hf_cd : ContDiff ℝ 2 f :=
    (Complex.ofRealCLM.contDiff.comp hf₀_cd).of_le (by simp)
  have hfL2 : MemLp f 2 volume := by
    refine (integrable_norm_rpow_iff hf_cd.continuous.aestronglyMeasurable
      two_ne_zero ENNReal.ofNat_ne_top).mp ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hK : IntegrableOn (fun x : E ↦ ‖f x‖ ^ 2) (closedBall 0 (R / 2)) volume :=
      (hf_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R / 2))
    have hC_rpow : IntegrableOn (fun x : E ↦ ‖x‖ ^ (4 - 2 * N)) (closedBall 0 (R / 2))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (by positivity : 0 < R / 2)).mpr (by dsimp only [N]; linarith)
    have hC : IntegrableOn (fun x : E ↦ ‖f x‖ ^ 2) (closedBall 0 (R / 2))ᶜ volume := by
      refine hC_rpow.congr_fun (fun x hx ↦ ?_) isClosed_closedBall.measurableSet.compl
      have hxgt : R / 2 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      have hxpos : 0 < ‖x‖ := lt_trans (by positivity) hxgt
      simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, hf₀_eq hxgt.le,
        ← Real.rpow_natCast (‖x‖ ^ (2 - N)) 2, ← Real.rpow_mul hxpos.le]
      congr 1; push_cast; ring
    have huniv : IntegrableOn (fun x : E ↦ ‖f x‖ ^ 2) Set.univ volume := by
      rw [← Set.union_compl_self (closedBall (0 : E) (R / 2))]
      exact integrableOn_union.mpr ⟨hK, hC⟩
    exact integrableOn_univ.mp huniv
  have hΔf₀_zero {x : E} (hx : R / 2 < ‖x‖) : Δ f₀ x = 0 := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp ((by positivity : (0 : ℝ) < R / 2).trans hx)
    have hev : f₀ =ᶠ[𝓝 x] fun y : E ↦ ‖y‖ ^ (2 - N) := by
      have hopen : IsOpen {y : E | R / 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hf₀_eq hy.le
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      TauCeti.laplacian_norm_rpow_of_ne (2 - N) hx0]
    dsimp only [N]; ring
  have hΔf_zero {x : E} (hx : R / 2 < ‖x‖) : Δ f x = 0 := by
    have h1 := ((hf₀_cd.of_le (by simp)).contDiffAt (x := x)).laplacian_CLM_comp_left
      (l := Complex.ofRealCLM)
    change Δ (Complex.ofRealCLM ∘ f₀) x = 0
    rw [h1, Function.comp_apply, hΔf₀_zero hx, map_zero]
  have hΔL2 : MemLp (Δ f) 2 volume := by
    have hcont : Continuous (Δ f) := by
      have heq : Δ f = fun x ↦ Complex.ofRealCLM (Δ f₀ x) := by
        ext x
        exact ((hf₀_cd.of_le (by simp)).contDiffAt (x := x)).laplacian_CLM_comp_left
          (l := Complex.ofRealCLM)
      rw [heq]
      exact Complex.ofRealCLM.continuous.comp
        ((hf₀_cd.of_le (by simp)).continuous_laplacian)
    have hsupp : HasCompactSupport (Δ f) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R / 2)) fun x hx ↦
        by_contra fun hnot ↦ hx (hΔf_zero (by simpa [mem_closedBall_zero_iff] using hnot))
    exact hcont.memLp_of_hasCompactSupport hsupp
  let u : H^{2}(E, ℂ) := ofContDiffMemLpH2 hf_cd hfL2 hΔL2
  have hlap_ae : ∀ᵐ x ∂(volume.restrict {x : E | R < ‖x‖}), sobolevH2Laplacian u x = 0 := by
    filter_upwards [ae_restrict_of_ae (sobolevH2Laplacian_ofContDiffMemLpH2_ae hf_cd hfL2 hΔL2),
      ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with x hx hmem
    rw [hx, hΔf_zero (by linarith [show R < ‖x‖ from hmem])]
  have hlap_int : ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Laplacian u x‖ ^ 2 = 0 :=
    integral_eq_zero_of_ae <| hlap_ae.mono fun x hx ↦ by simp [hx]
  have hcard : 0 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b.toBasis]; omega
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hcard
  let x₀ : E := (R + 2) • b i₀
  have hx₀_norm : ‖x₀‖ = R + 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), b.orthonormal.norm_eq_one, mul_one]
  have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (by rw [hx₀_norm]; linarith)
  have hfd_x₀ : fderiv ℝ f x₀ (b i₀) = (((2 - N) * (R + 2) ^ (1 - N) : ℝ) : ℂ) := by
    have hev : f₀ =ᶠ[𝓝 x₀] fun y : E ↦ ‖y‖ ^ (2 - N) := by
      have hopen : IsOpen {y : E | R / 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show R / 2 < ‖x₀‖ by rw [hx₀_norm]; linarith)] with y hy
      exact hf₀_eq hy.le
    have hfd_f : HasFDerivAt f (Complex.ofRealCLM.comp (fderiv ℝ f₀ x₀)) x₀ :=
      Complex.ofRealCLM.hasFDerivAt.comp x₀ (hf₀_cd.differentiable (by simp) x₀).hasFDerivAt
    rw [hfd_f.fderiv, ContinuousLinearMap.comp_apply, hev.fderiv_eq,
      TauCeti.fderiv_norm_rpow_of_ne (2 - N) hx₀_ne]
    simp only [Complex.ofRealCLM_apply, smul_apply, coe_innerSL_apply,
      smul_eq_mul, x₀, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow, mul_one, hx₀_norm]
    congr 1
    have hR2 : 0 < R + 2 := by linarith
    calc (2 - N) * (R + 2) ^ (2 - N - 2) * (R + 2)
        = (2 - N) * ((R + 2) ^ (2 - N - 2) * (R + 2) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (2 - N) * (R + 2) ^ (1 - N) := by
          rw [← Real.rpow_add hR2]; congr 2; ring
  have hval_pos : 0 < ‖fderiv ℝ f x₀ (b i₀)‖ ^ 2 := by
    rw [hfd_x₀, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hne : (2 - N) * (R + 2) ^ (1 - N) ≠ 0 :=
      mul_ne_zero (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne'
    exact sq_pos_of_ne_zero hne
  have hcont_g : Continuous fun x : E ↦ ‖fderiv ℝ f x (b i₀)‖ ^ 2 :=
    ((hf_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2
  have hopen_pos : IsOpen ({x : E | R < ‖x‖} ∩ {x : E | ‖fderiv ℝ f x₀ (b i₀)‖ ^ 2 / 2 <
      ‖fderiv ℝ f x (b i₀)‖ ^ 2}) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hcont_g)
  have hx₀_mem : x₀ ∈ {x : E | R < ‖x‖} ∩
      {x : E | ‖fderiv ℝ f x₀ (b i₀)‖ ^ 2 / 2 < ‖fderiv ℝ f x (b i₀)‖ ^ 2} :=
    ⟨by simp [hx₀_norm], half_lt_self hval_pos⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_pos x₀ hx₀_mem
  have hpart_i₀_pos : 0 < ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i₀) u x‖ ^ 2 := by
    have hi_part : IntegrableOn (fun x : E ↦ ‖sobolevH2Partial (b i₀) u x‖ ^ 2)
        {x : E | R < ‖x‖} volume :=
      ((Lp.memLp (sobolevH2Partial (b i₀) u)).integrable_norm_pow two_ne_zero).integrableOn
    have hcongr : ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i₀) u x‖ ^ 2 =
        ∫ x in {x : E | R < ‖x‖}, ‖fderiv ℝ f x (b i₀)‖ ^ 2 :=
      integral_congr_ae (ae_restrict_of_ae <|
        (sobolevH2Partial_ofContDiffMemLpH2_ae (b i₀) hf_cd hfL2 hΔL2).mono fun x hx ↦ by
          dsimp only; rw [hx])
    rw [hcongr]
    have hi_f : IntegrableOn (fun x : E ↦ ‖fderiv ℝ f x (b i₀)‖ ^ 2) {x : E | R < ‖x‖} volume :=
      hi_part.congr (ae_restrict_of_ae <|
        (sobolevH2Partial_ofContDiffMemLpH2_ae (b i₀) hf_cd hfL2 hΔL2).mono fun x hx ↦ by
          dsimp only; rw [hx])
    have hball_sub : ball x₀ δ ⊆ {x : E | R < ‖x‖} := fun y hy ↦ (hδ_sub hy).1
    have hvol_pos : 0 < volume.real (ball x₀ δ) :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ_pos)).ne'
        measure_ball_lt_top.ne
    have hlow : (‖fderiv ℝ f x₀ (b i₀)‖ ^ 2 / 2) * volume.real (ball x₀ δ) ≤
        ∫ x in ball x₀ δ, ‖fderiv ℝ f x (b i₀)‖ ^ 2 := by
      calc (‖fderiv ℝ f x₀ (b i₀)‖ ^ 2 / 2) * volume.real (ball x₀ δ)
          = ∫ _ in ball x₀ δ, (‖fderiv ℝ f x₀ (b i₀)‖ ^ 2 / 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in ball x₀ δ, ‖fderiv ℝ f x (b i₀)‖ ^ 2 := by
              refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                (hi_f.mono_set hball_sub) measurableSet_ball fun y hy ↦ (hδ_sub hy).2.le
    exact lt_of_lt_of_le (by positivity)
      (hlow.trans (setIntegral_mono_set hi_f (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hball_sub.eventuallySubset))
  have hsum_pos : 0 < ∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2 :=
    lt_of_lt_of_le hpart_i₀_pos
      (Finset.single_le_sum
        (f := fun i ↦ ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  exact ⟨u, hlap_ae, hlap_int, hsum_pos⟩

/-- **Counterexample to replacing the exterior-ball Hessian by the exterior-ball Laplacian
(`L²`-norm form)**: for `5 ≤ finrank ℝ E`, `R > 0`, and any `C : ℝ`, there exists
`u : H^{2}(E, ℂ)` violating
`‖∇ u‖_{L²(‖x‖>R)} ≤ C ‖Δ u‖_{L²(‖x‖>R)}^{1/2} ‖u‖_{L²(‖x‖>R)}^{1/2}`. -/
theorem not_gradEstBall_laplacian_erratum (hn : 5 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {R : ℝ} (hR : 0 < R) (C : ℝ) :
    ∃ u : H^{2}(E, ℂ),
      C * (∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Laplacian u x‖ ^ 2) ^ (1 / 4 : ℝ) *
          (∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Value u x‖ ^ 2) ^ (1 / 4 : ℝ) <
        √(∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2) := by
  obtain ⟨u, _, hlap0, hgrad_pos⟩ := exists_exteriorHarmonic_h2 hn b hR
  refine ⟨u, ?_⟩
  rw [hlap0, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  exact Real.sqrt_pos.mpr hgrad_pos

/-- **Counterexample to replacing the exterior-ball Hessian by the exterior-ball Laplacian
(squared form)**: for `5 ≤ finrank ℝ E`, `R > 0`, and any `C : ℝ`, there exists
`u : H^{2}(E, ℂ)` violating
`‖∇ u‖_{L²(‖x‖>R)}² ≤ C ‖Δ u‖_{L²(‖x‖>R)} ‖u‖_{L²(‖x‖>R)}`. -/
theorem not_gradEstBall_laplacian_rpow_erratum (hn : 5 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {R : ℝ} (hR : 0 < R) (C : ℝ) :
    ∃ u : H^{2}(E, ℂ),
      C * √(∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Laplacian u x‖ ^ 2) *
          √(∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Value u x‖ ^ 2) <
        ∑ i : ι, ∫ x in {x : E | R < ‖x‖}, ‖sobolevH2Partial (b i) u x‖ ^ 2 := by
  obtain ⟨u, _, hlap0, hgrad_pos⟩ := exists_exteriorHarmonic_h2 hn b hR
  refine ⟨u, ?_⟩
  rw [hlap0, Real.sqrt_zero, mul_zero, zero_mul]
  exact hgrad_pos

end ExteriorHarmonicCounterexample

end BiharmonicSchrodinger
