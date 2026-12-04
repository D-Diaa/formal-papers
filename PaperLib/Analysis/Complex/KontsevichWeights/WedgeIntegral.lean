module

public import PaperLib.Analysis.Complex.KontsevichWeights.AngleFunction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Kontsevich Wedge 2-Form Integrals on the Upper Half-Plane

This module establishes the integrability and exact evaluation of the Kontsevich wedge $2$-form
density `wedgeDensity u v z` over the open upper half-plane
`UpperHalfPlane.upperHalfPlaneSet` ($\mathbb{H} = \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$)
under standard Lean axioms:

1. **Upper half-plane measurability (`measurableSet_upperHalfPlaneSet`)**: Borel measurability of
   `UpperHalfPlane.upperHalfPlaneSet` and product-coordinate Fubini reductions over
   $\mathbb{R} \times (0, \infty)$.
2. **Global integrability (`integrableOn_wedgeDensity`)**: $O(\|z - u\|^{-1})$ and
   $O(\|z - v\|^{-1})$ local polar bounds near vertices and $O(\|z\|^{-3})$ decay at infinity via
   polar coordinates.
3. **Horizontal-slice rational integration (`cauchyKernel`)**: evaluation of
   $\int_{\mathbb{R}} (x - \alpha)^{-1}(x - \beta)^{-1}\,dx$ via $\log$ and $\arctan$
   antiderivatives, yielding the four-term Cauchy kernel decomposition along horizontal lines
   $z = x + i y$.
4. **Master wedge integral and specializations (`integral_wedgeDensity`,
   `integral_wedgeDensity_bulk`, `integral_wedgeDensity_boundary`,
   `integral_wedgeDensity_real`)**: exact evaluation
   $\int_{\mathbb{H}} d\varphi(z, u) \wedge d\varphi(z, v) = 2\pi(\pi - 2\arg(v - \bar{u}))$ for
   all $u, v \in \overline{\mathbb{H}}$ (with $u \neq v$ when both are real), specializing to:
   - Bulk-bulk wedge: $2\pi(\varphi(x, y) - \varphi(y, x) + [x; y]\pi)$ and normalized
     $\frac{1}{2\pi}(\varphi(x, y) - \varphi(y, x)) + \frac{1}{2}[x; y]$, plus diagonal vanishing
     when $\mathrm{Re}(x) = \mathrm{Re}(y)$.
   - Bulk-boundary wedge: $2\pi(\varphi(x, q) - \varphi_\partial(q, x) + [x; q]\pi)$ and
     $2\pi(\varphi(x, q) - \varphi_\partial(q, x) - \pi + 2\pi(x; q))$, plus the limit as
     $\mathrm{Im}(y) \to 0^+$.
   - Boundary-boundary wedge: $2\pi^2$ (normalized value $1/2$) for $p < q$ in $\mathbb{R}$, plus
     the boundary limit of bulk-bulk wedges.

## Main declarations

- `measurableSet_upperHalfPlaneSet`, `cauchyKernel`, `cauchyKernel_zero_left`.
- `integrableOn_inv_norm_sub_closedBall`, `integrableOn_inv_norm_pow_three_compl`,
  `integrableOn_wedgeDensity`.
- `integral_wedgeDensity`, `integral_wedgeDensity_bulk`, `integral_wedgeDensity_bulk_normalized`,
  `integral_wedgeDensity_bulk_re_eq`, `integral_wedgeDensity_boundary`,
  `integral_wedgeDensity_boundary_reStep`, `integral_wedgeDensity_boundary_normalized`,
  `tendsto_integral_wedgeDensity_boundary`, `integral_wedgeDensity_real`,
  `integral_wedgeDensity_real_normalized`, `tendsto_integral_wedgeDensity_real`.

## Source correspondence

- M. Kontsevich, *Deformation quantization of Poisson manifolds*, Lett. Math. Phys. 66 (2003),
  157–216.
- M. Van den Bergh, *The Kontsevich weight of a wheel with spokes pointing outward*, Algebr.
  Represent. Theory 12 (2009), 443–479.
- P. Banks, E. Panzer, and B. Pym, *Multiple zeta values in deformation quantization*, Invent.
  Math. 222 (2020), 79–159.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace KontsevichWeights

/-! ### Upper Half-Plane Domain -/

/-- The open upper half-plane `UpperHalfPlane.upperHalfPlaneSet` is Lebesgue measurable. -/
theorem measurableSet_upperHalfPlaneSet : MeasurableSet upperHalfPlaneSet :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet

/-! ### Polar Integrability Estimates -/

/-- `z ↦ ‖z - c‖⁻¹` is Lebesgue integrable on every closed ball in `ℂ`. -/
theorem integrableOn_inv_norm_sub_closedBall (c : ℂ) (r : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖z - c‖⁻¹) (closedBall c r) := by
  classical
  have haes : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - c‖⁻¹) (volume.restrict (closedBall c r)) :=
    ((continuous_id.sub continuous_const).norm.measurable.inv).aestronglyMeasurable
  refine ⟨haes, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_closedBall]
  have hshift :
      (∫⁻ z, (closedBall c r).indicator (fun z ↦ ‖‖z - c‖⁻¹‖ₑ) z) =
        ∫⁻ z, (closedBall (0 : ℂ) r).indicator (fun z ↦ ‖‖z‖⁻¹‖ₑ) z := by
    rw [← lintegral_add_left_eq_self _ c]
    refine lintegral_congr fun z ↦ ?_
    simp only [indicator_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  rw [hshift, ← Complex.lintegral_comp_polarCoord_symm]
  have hbound :
      (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
          (closedBall (0 : ℂ) r).indicator (fun z ↦ ‖‖z‖⁻¹‖ₑ)
            (Complex.polarCoord.symm p)) ≤
        ∫⁻ _ in Set.Ioc (0 : ℝ) (max r 0) ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ENNReal) := by
    rw [Complex.polarCoord_target, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine lintegral_mono fun p ↦ ?_
    simp only [indicator_apply, mem_prod, mem_Ioi, mem_Ioc, mem_Ioo, mem_closedBall_zero_iff,
      Complex.norm_polarCoord_symm]
    by_cases hp : 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi
    · have hp1 : 0 < p.1 := hp.1
      rw [abs_of_pos hp1, ite_eq_left hp]
      by_cases hpr : p.1 ≤ r
      · rw [ite_eq_left hpr, ite_eq_left ⟨⟨hp1, hpr.trans (le_max_left _ _)⟩, hp.2⟩, smul_eq_mul,
          Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos hp1,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp1).ne' ENNReal.ofReal_ne_top]
      · rw [ite_eq_right hpr, smul_zero]; exact zero_le
    · rw [ite_eq_right hp]; exact zero_le
  refine lt_of_le_of_lt hbound ?_
  rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (by simp)

/-- `z ↦ (‖z‖ ^ 3)⁻¹` is Lebesgue integrable outside any ball of positive radius in `ℂ`. -/
theorem integrableOn_inv_norm_pow_three_compl {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ ↦ (‖z‖ ^ 3)⁻¹) {z : ℂ | R ≤ ‖z‖} := by
  have hS : MeasurableSet {z : ℂ | R ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have haes : AEStronglyMeasurable (fun z : ℂ ↦ (‖z‖ ^ 3)⁻¹)
      (volume.restrict {z : ℂ | R ≤ ‖z‖}) :=
    (continuous_norm.pow 3).measurable.inv.aestronglyMeasurable
  refine ⟨haes, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm]
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (-2 : ℝ))
      (Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Set.Ioi (R / 2)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (half_pos hR)
    have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hp := h1.integrable.mul_prod h2.integrable
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
    simpa [IntegrableOn, mul_one] using hp
  have hbound :
      (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
          ({z : ℂ | R ≤ ‖z‖}).indicator (fun z ↦ ‖(‖z‖ ^ 3)⁻¹‖ₑ)
            (Complex.polarCoord.symm p)) ≤
        ∫⁻ p in Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ‖p.1 ^ (-2 : ℝ)‖ₑ := by
    rw [Complex.polarCoord_target, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine lintegral_mono fun p ↦ ?_
    simp only [indicator_apply, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq,
      Complex.norm_polarCoord_symm]
    by_cases hp : 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi
    · have hp1 : 0 < p.1 := hp.1
      rw [abs_of_pos hp1, ite_eq_left hp]
      by_cases hRp : R ≤ p.1
      · have hp2 : R / 2 < p.1 := by linarith
        rw [ite_eq_left hRp, ite_eq_left ⟨hp2, hp.2⟩, smul_eq_mul,
          Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal (by positivity),
          ← ENNReal.ofReal_mul hp1.le]
        exact le_of_eq <| congrArg ENNReal.ofReal <| by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_natCast]
          field_simp
      · rw [ite_eq_right hRp, smul_zero]; exact zero_le
    · rw [ite_eq_right hp]; exact zero_le
  have hfin := hprod_int.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  exact lt_of_le_of_lt hbound hfin

private lemma norm_conj_sub_ge_norm_sub {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) :
    ‖w - z‖ ≤ ‖starRingEnd ℂ w - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg hw hz]

private lemma measurable_propKernel (u : ℂ) : Measurable (propKernel u) := by
  rw [show propKernel u = fun z : ℂ ↦ (u - z)⁻¹ + (starRingEnd ℂ u - z)⁻¹ from
    funext (propKernel_def u)]
  exact ((continuous_const.sub continuous_id).measurable.inv).add
    ((continuous_const.sub continuous_id).measurable.inv)

private lemma measurable_wedgeDensity (u v : ℂ) : Measurable (wedgeDensity u v) := by
  have heq : wedgeDensity u v = fun z ↦ (propKernel u z * starRingEnd ℂ (propKernel v z)).im :=
    funext (wedgeDensity_eq_im_mul_conj u v)
  rw [heq]
  exact Complex.continuous_im.measurable.comp
    ((measurable_propKernel u).mul
      (Complex.continuous_conj.measurable.comp (measurable_propKernel v)))

private lemma norm_propKernel_le {u z : ℂ} (hu : 0 ≤ u.im) (hz : 0 < z.im) (hzu : z ≠ u) :
    ‖propKernel u z‖ ≤ 2 * ‖z - u‖⁻¹ := by
  have hle : ‖z - u‖ ≤ ‖starRingEnd ℂ u - z‖ := by
    rw [norm_sub_rev z u]; exact norm_conj_sub_ge_norm_sub hu hz.le
  have hpos : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzu)
  rw [propKernel_def]
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv, norm_inv, norm_sub_rev u z]
  have hinv : ‖starRingEnd ℂ u - z‖⁻¹ ≤ ‖z - u‖⁻¹ :=
    inv_anti₀ hpos hle
  linarith

private lemma propKernel_add_two_div {u z : ℂ} (hz : z ≠ 0) (hzu : z ≠ u)
    (hzcu : z ≠ starRingEnd ℂ u) :
    propKernel u z + 2 / z =
      u / (z * (u - z)) + starRingEnd ℂ u / (z * (starRingEnd ℂ u - z)) := by
  rw [propKernel_def]
  have h1 : u - z ≠ 0 := sub_ne_zero.mpr hzu.symm
  have h2 : starRingEnd ℂ u - z ≠ 0 := sub_ne_zero.mpr hzcu.symm
  field_simp; ring

private lemma norm_propKernel_add_two_div_le {u z : ℂ} (hR : 2 * ‖u‖ ≤ ‖z‖) (hz0 : z ≠ 0) :
    ‖propKernel u z + 2 / z‖ ≤ 4 * ‖u‖ / ‖z‖ ^ 2 := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzu : z ≠ u := fun h ↦ by subst h; linarith
  have hzcu : z ≠ starRingEnd ℂ u := fun h ↦ by
    have hnorm : ‖z‖ = ‖u‖ := by rw [h, Complex.norm_conj]
    linarith
  have h1 : ‖z‖ / 2 ≤ ‖z - u‖ := by
    have := norm_sub_norm_le z u; linarith
  have h2 : ‖z‖ / 2 ≤ ‖z - starRingEnd ℂ u‖ := by
    have := norm_sub_norm_le z (starRingEnd ℂ u)
    rw [Complex.norm_conj] at this; linarith
  rw [propKernel_add_two_div hz0 hzu hzcu]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_mul, Complex.norm_conj, norm_sub_rev u z,
    norm_sub_rev (starRingEnd ℂ u) z]
  have ha : ‖u‖ / (‖z‖ * ‖z - u‖) ≤ 2 * ‖u‖ / ‖z‖ ^ 2 := by
    have hden : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖z - u‖ := by nlinarith
    calc ‖u‖ / (‖z‖ * ‖z - u‖) ≤ ‖u‖ / (‖z‖ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg u) (by positivity) hden
      _ = 2 * ‖u‖ / ‖z‖ ^ 2 := by ring
  have hb : ‖u‖ / (‖z‖ * ‖z - starRingEnd ℂ u‖) ≤ 2 * ‖u‖ / ‖z‖ ^ 2 := by
    have hden : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖z - starRingEnd ℂ u‖ := by nlinarith
    calc ‖u‖ / (‖z‖ * ‖z - starRingEnd ℂ u‖) ≤ ‖u‖ / (‖z‖ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg u) (by positivity) hden
      _ = 2 * ‖u‖ / ‖z‖ ^ 2 := by ring
  exact (add_le_add ha hb).trans_eq (by ring)

/-- The wedge $2$-form density `wedgeDensity u v` is Lebesgue integrable over
`UpperHalfPlane.upperHalfPlaneSet` whenever `0 ≤ u.im` and `0 ≤ v.im`. -/
theorem integrableOn_wedgeDensity (u v : ℂ) (hu : 0 ≤ u.im) (hv : 0 ≤ v.im) :
    IntegrableOn (wedgeDensity u v) upperHalfPlaneSet := by
  by_cases huv : u = v
  · subst huv
    rw [show wedgeDensity u u = fun _ ↦ (0 : ℝ) from funext (wedgeDensity_self u)]
    exact integrableOn_zero
  let r : ℝ := ‖u - v‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  let R : ℝ := 2 * max (max ‖u‖ ‖v‖) 1
  have hR : 0 < R := by positivity
  have hRu : 2 * ‖u‖ ≤ R := by
    have : ‖u‖ ≤ max (max ‖u‖ ‖v‖) 1 := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hRv : 2 * ‖v‖ ≤ R := by
    have : ‖v‖ ≤ max (max ‖u‖ ‖v‖) 1 := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hmeas : AEStronglyMeasurable (wedgeDensity u v) volume :=
    (measurable_wedgeDensity u v).aestronglyMeasurable
  have hint_u : IntegrableOn (wedgeDensity u v) (upperHalfPlaneSet ∩ closedBall u r) := by
    refine ((integrableOn_inv_norm_sub_closedBall u r).mono_set inter_subset_right |>.const_mul
      (4 / r)).mono' hmeas.restrict ?_
    have hae : ∀ᵐ z ∂volume.restrict (upperHalfPlaneSet ∩ closedBall u r), z ≠ u :=
      ae_restrict_of_ae <| by
        rw [ae_iff]
        exact measure_mono_null (fun z hz ↦ congrArg Complex.re (by simpa using hz))
          (Complex.volume_setOf_re_eq u.re)
    filter_upwards [ae_restrict_mem
      (measurableSet_upperHalfPlaneSet.inter measurableSet_closedBall), hae] with z ⟨hzH, hzc⟩ hzu
    have hzv : r ≤ ‖z - v‖ := by
      rw [mem_closedBall, dist_eq_norm] at hzc
      have htri := norm_add_le (u - z) (z - v)
      rw [show (u - z) + (z - v) = u - v by ring, norm_sub_rev u z] at htri
      dsimp only [r] at hzc ⊢
      linarith
    have hkv : ‖propKernel v z‖ ≤ 2 / r := by
      have hne : z ≠ v := fun h ↦ by rw [h, sub_self, norm_zero] at hzv; linarith
      exact (norm_propKernel_le hv hzH hne).trans (by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hzv) (by norm_num))
    have hku : ‖propKernel u z‖ ≤ 2 * ‖z - u‖⁻¹ := norm_propKernel_le hu hzH hzu
    rw [wedgeDensity_eq_im_mul_conj, Real.norm_eq_abs]
    calc |(propKernel u z * starRingEnd ℂ (propKernel v z)).im|
        ≤ ‖propKernel u z * starRingEnd ℂ (propKernel v z)‖ := Complex.abs_im_le_norm _
      _ = ‖propKernel u z‖ * ‖propKernel v z‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ (2 * ‖z - u‖⁻¹) * (2 / r) :=
          mul_le_mul hku hkv (norm_nonneg _) (by positivity)
      _ = (4 / r) * ‖z - u‖⁻¹ := by ring
  have hint_v : IntegrableOn (wedgeDensity u v) (upperHalfPlaneSet ∩ closedBall v r) := by
    have hswap : IntegrableOn (wedgeDensity v u) (upperHalfPlaneSet ∩ closedBall v r) := by
      refine ((integrableOn_inv_norm_sub_closedBall v r).mono_set inter_subset_right |>.const_mul
        (4 / r)).mono' (measurable_wedgeDensity v u).aestronglyMeasurable.restrict ?_
      have hae : ∀ᵐ z ∂volume.restrict (upperHalfPlaneSet ∩ closedBall v r), z ≠ v :=
        ae_restrict_of_ae <| by
          rw [ae_iff]
          exact measure_mono_null (fun z hz ↦ congrArg Complex.re (by simpa using hz))
            (Complex.volume_setOf_re_eq v.re)
      filter_upwards [ae_restrict_mem
        (measurableSet_upperHalfPlaneSet.inter measurableSet_closedBall), hae]
        with z ⟨hzH, hzc⟩ hzv
      have hzu : r ≤ ‖z - u‖ := by
        rw [mem_closedBall, dist_eq_norm] at hzc
        have htri := norm_add_le (v - z) (z - u)
        rw [show (v - z) + (z - u) = v - u by ring, norm_sub_rev v z, norm_sub_rev v u] at htri
        dsimp only [r] at hzc ⊢
        linarith
      have hku : ‖propKernel u z‖ ≤ 2 / r := by
        have hne : z ≠ u := fun h ↦ by rw [h, sub_self, norm_zero] at hzu; linarith
        exact (norm_propKernel_le hu hzH hne).trans (by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hzu) (by norm_num))
      have hkv : ‖propKernel v z‖ ≤ 2 * ‖z - v‖⁻¹ := norm_propKernel_le hv hzH hzv
      rw [wedgeDensity_eq_im_mul_conj, Real.norm_eq_abs]
      calc |(propKernel v z * starRingEnd ℂ (propKernel u z)).im|
          ≤ ‖propKernel v z * starRingEnd ℂ (propKernel u z)‖ := Complex.abs_im_le_norm _
        _ = ‖propKernel v z‖ * ‖propKernel u z‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ (2 * ‖z - v‖⁻¹) * (2 / r) :=
            mul_le_mul hkv hku (norm_nonneg _) (by positivity)
        _ = (4 / r) * ‖z - v‖⁻¹ := by ring
    have heq : wedgeDensity u v = -wedgeDensity v u := funext (wedgeDensity_swap u v)
    simpa [heq] using hswap.neg
  have hint_inf : IntegrableOn (wedgeDensity u v) (upperHalfPlaneSet ∩ {z : ℂ | R ≤ ‖z‖}) := by
    let C : ℝ := 8 * ‖v‖ + 8 * ‖u‖ + 16 * ‖u‖ * ‖v‖
    have hS : MeasurableSet (upperHalfPlaneSet ∩ {z : ℂ | R ≤ ‖z‖}) :=
      measurableSet_upperHalfPlaneSet.inter
        (isClosed_le continuous_const continuous_norm).measurableSet
    refine ((integrableOn_inv_norm_pow_three_compl hR).mono_set inter_subset_right |>.const_mul
      C).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS] with z ⟨_, hzR⟩
    simp only [mem_ofPred_eq] at hzR
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hzR; linarith
    have hz1 : 1 ≤ ‖z‖ := by
      have : 1 ≤ max (max ‖u‖ ‖v‖) 1 := le_max_right _ _
      dsimp only [R] at hzR
      linarith
    have hEu := norm_propKernel_add_two_div_le (hRu.trans hzR) hz0
    have hEv := norm_propKernel_add_two_div_le (hRv.trans hzR) hz0
    set eu := propKernel u z + 2 / z
    set ev := propKernel v z + 2 / z
    have hprod : propKernel u z * starRingEnd ℂ (propKernel v z) =
        ((4 / ‖z‖ ^ 2 : ℝ) : ℂ) + (-2 / z * starRingEnd ℂ ev +
          eu * starRingEnd ℂ (-2 / z) + eu * starRingEnd ℂ ev) := by
      have hpu : propKernel u z = -2 / z + eu := by dsimp only [eu]; ring
      have hpv : propKernel v z = -2 / z + ev := by dsimp only [ev]; ring
      have hreal : (-2 / z) * starRingEnd ℂ (-2 / z) = ((4 / ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_div₀, map_neg, map_ofNat, ← mul_div_mul_comm, Complex.mul_conj']
        push_cast; ring
      rw [hpu, hpv, map_add, mul_add, add_mul, add_mul, hreal]; ring
    have him : wedgeDensity u v z =
        (-2 / z * starRingEnd ℂ ev + eu * starRingEnd ℂ (-2 / z) + eu * starRingEnd ℂ ev).im := by
      rw [wedgeDensity_eq_im_mul_conj, hprod, Complex.add_im, Complex.ofReal_im, zero_add]
    rw [Real.norm_eq_abs, him]
    have h2z : ‖(-2 / z : ℂ)‖ = 2 / ‖z‖ := by simp
    calc |(-2 / z * starRingEnd ℂ ev + eu * starRingEnd ℂ (-2 / z) + eu * starRingEnd ℂ ev).im|
        ≤ ‖-2 / z * starRingEnd ℂ ev + eu * starRingEnd ℂ (-2 / z) + eu * starRingEnd ℂ ev‖ :=
          Complex.abs_im_le_norm _
      _ ≤ ‖-2 / z * starRingEnd ℂ ev‖ + ‖eu * starRingEnd ℂ (-2 / z)‖ + ‖eu * starRingEnd ℂ ev‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖-2 / z‖ * ‖ev‖ + ‖eu‖ * ‖-2 / z‖ + ‖eu‖ * ‖ev‖ := by
          simp only [norm_mul, Complex.norm_conj]
      _ ≤ (2 / ‖z‖) * (4 * ‖v‖ / ‖z‖ ^ 2) + (4 * ‖u‖ / ‖z‖ ^ 2) * (2 / ‖z‖) +
            (4 * ‖u‖ / ‖z‖ ^ 2) * (4 * ‖v‖ / ‖z‖ ^ 2) := by
          rw [h2z]
          refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hEv (by positivity))
            (mul_le_mul_of_nonneg_right hEu (by positivity)))
            (mul_le_mul hEu hEv (norm_nonneg _) (by positivity))
      _ ≤ C * (‖z‖ ^ 3)⁻¹ := by
          have hpow4 : (‖z‖ ^ 4)⁻¹ ≤ (‖z‖ ^ 3)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            calc ‖z‖ ^ 3 = ‖z‖ ^ 3 * 1 := (mul_one _).symm
              _ ≤ ‖z‖ ^ 3 * ‖z‖ := mul_le_mul_of_nonneg_left hz1 (by positivity)
              _ = ‖z‖ ^ 4 := by ring
          calc (2 / ‖z‖) * (4 * ‖v‖ / ‖z‖ ^ 2) + (4 * ‖u‖ / ‖z‖ ^ 2) * (2 / ‖z‖) +
                (4 * ‖u‖ / ‖z‖ ^ 2) * (4 * ‖v‖ / ‖z‖ ^ 2)
              = (8 * ‖v‖ + 8 * ‖u‖) * (‖z‖ ^ 3)⁻¹ + (16 * ‖u‖ * ‖v‖) * (‖z‖ ^ 4)⁻¹ := by ring
            _ ≤ (8 * ‖v‖ + 8 * ‖u‖) * (‖z‖ ^ 3)⁻¹ + (16 * ‖u‖ * ‖v‖) * (‖z‖ ^ 3)⁻¹ := by
                gcongr
            _ = C * (‖z‖ ^ 3)⁻¹ := by simp only [C]; ring
  have hint_mid : IntegrableOn (wedgeDensity u v)
      (upperHalfPlaneSet ∩ (closedBall 0 R \ (ball u r ∪ ball v r))) := by
    have hS : MeasurableSet (upperHalfPlaneSet ∩ (closedBall 0 R \ (ball u r ∪ ball v r))) :=
      measurableSet_upperHalfPlaneSet.inter
        (measurableSet_closedBall.diff (measurableSet_ball.union measurableSet_ball))
    have hfin : IntegrableOn (fun _ : ℂ ↦ (4 / r ^ 2 : ℝ))
        (upperHalfPlaneSet ∩ (closedBall 0 R \ (ball u r ∪ ball v r))) :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).mono_set
        (inter_subset_right.trans sdiff_subset)
    refine hfin.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS] with z ⟨hzH, hzR, hzuv⟩
    simp only [mem_union, mem_ball, dist_eq_norm, not_or, not_lt] at hzuv
    have hzu : z ≠ u := fun h ↦ by rw [h, sub_self, norm_zero] at hzuv; linarith
    have hzv : z ≠ v := fun h ↦ by rw [h, sub_self, norm_zero] at hzuv; linarith
    have hku : ‖propKernel u z‖ ≤ 2 / r := (norm_propKernel_le hu hzH hzu).trans (by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hzuv.1) (by norm_num))
    have hkv : ‖propKernel v z‖ ≤ 2 / r := (norm_propKernel_le hv hzH hzv).trans (by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hzuv.2) (by norm_num))
    rw [wedgeDensity_eq_im_mul_conj, Real.norm_eq_abs]
    calc |(propKernel u z * starRingEnd ℂ (propKernel v z)).im|
        ≤ ‖propKernel u z‖ * ‖propKernel v z‖ := by
          simpa [norm_mul, Complex.norm_conj] using
            Complex.abs_im_le_norm (propKernel u z * starRingEnd ℂ (propKernel v z))
      _ ≤ (2 / r) * (2 / r) := mul_le_mul hku hkv (norm_nonneg _) (by positivity)
      _ = 4 / r ^ 2 := by ring
  have hcov : upperHalfPlaneSet ⊆
      (upperHalfPlaneSet ∩ closedBall u r) ∪ (upperHalfPlaneSet ∩ closedBall v r) ∪
      (upperHalfPlaneSet ∩ {z : ℂ | R ≤ ‖z‖}) ∪
      (upperHalfPlaneSet ∩ (closedBall 0 R \ (ball u r ∪ ball v r))) := by
    intro z hz
    by_cases h1 : z ∈ closedBall u r
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h1⟩))
    · by_cases h2 : z ∈ closedBall v r
      · exact Or.inl (Or.inl (Or.inr ⟨hz, h2⟩))
      · by_cases h3 : R ≤ ‖z‖
        · exact Or.inl (Or.inr ⟨hz, h3⟩)
        · refine Or.inr ⟨hz, ?_, ?_⟩
          · rw [mem_closedBall, dist_zero_right]; linarith [not_le.mp h3]
          · simp only [mem_closedBall, dist_eq_norm, not_le] at h1 h2
            simp [mem_union, mem_ball, dist_eq_norm, h1.le, h2.le]
  exact ((hint_u.union hint_v).union hint_inf |>.union hint_mid).mono_set hcov

/-! ### Horizontal-Slice Rational Integration -/

private lemma integrable_inv_sub_mul_inv_sub {α β : ℂ} (hα : α.im ≠ 0) (hβ : β.im ≠ 0) :
    Integrable fun x : ℝ ↦ ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹ := by
  have hcont : Continuous fun x : ℝ ↦ ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹ := by
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun x ↦ ?_)
      (Continuous.inv₀ (by fun_prop) fun x ↦ ?_)
    · exact fun h ↦ hα (by simpa using congrArg Complex.im h)
    · exact fun h ↦ hβ (by simpa using congrArg Complex.im h)
  have hbd : ∀ γ : ℂ, γ.im ≠ 0 → ∃ C > 0, ∀ x : ℝ,
      ‖((x : ℂ) - γ)⁻¹‖ ≤ C / √(1 + x ^ 2) := fun γ hγ ↦ by
    let M : ℝ := max (|γ.im|⁻¹ * √(1 + (2 * (‖γ‖ + 1)) ^ 2)) 4
    refine ⟨M, by positivity, fun x ↦ ?_⟩
    have hge_im : |γ.im| ≤ ‖(x : ℂ) - γ‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) - γ)
    have him_pos : 0 < |γ.im| := abs_pos.mpr hγ
    by_cases hx : |x| ≤ 2 * (‖γ‖ + 1)
    · have hsq : √(1 + x ^ 2) ≤ √(1 + (2 * (‖γ‖ + 1)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_abs x, abs_nonneg x]
      calc ‖((x : ℂ) - γ)⁻¹‖ = ‖(x : ℂ) - γ‖⁻¹ := norm_inv _
        _ ≤ |γ.im|⁻¹ := inv_anti₀ him_pos hge_im
        _ = (|γ.im|⁻¹ * √(1 + x ^ 2)) / √(1 + x ^ 2) := by
            field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)).ne']
        _ ≤ (|γ.im|⁻¹ * √(1 + (2 * (‖γ‖ + 1)) ^ 2)) / √(1 + x ^ 2) := by
            gcongr
        _ ≤ M / √(1 + x ^ 2) := by
            gcongr; exact le_max_left _ _
    · rw [not_le] at hx
      have hnorm : |x| / 2 ≤ ‖(x : ℂ) - γ‖ := by
        have := norm_sub_norm_le (x : ℂ) γ
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hx1 : 1 ≤ |x| := by linarith [norm_nonneg γ]
      have hsq : √(1 + x ^ 2) ≤ 2 * |x| := by
        rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_abs x]
      calc ‖((x : ℂ) - γ)⁻¹‖ = ‖(x : ℂ) - γ‖⁻¹ := norm_inv _
        _ ≤ (|x| / 2)⁻¹ := inv_anti₀ (by positivity) hnorm
        _ = 2 / |x| := by ring
        _ = 4 / (2 * |x|) := by ring
        _ ≤ 4 / √(1 + x ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq
        _ ≤ M / √(1 + x ^ 2) := by gcongr; exact le_max_right _ _
  obtain ⟨Ca, hCa, ha⟩ := hbd α hα
  obtain ⟨Cb, hCb, hb⟩ := hbd β hβ
  refine (integrable_inv_one_add_sq.const_mul (Ca * Cb)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  calc ‖((x : ℂ) - α)⁻¹‖ * ‖((x : ℂ) - β)⁻¹‖
      ≤ (Ca / √(1 + x ^ 2)) * (Cb / √(1 + x ^ 2)) :=
        mul_le_mul (ha x) (hb x) (norm_nonneg _) (by positivity)
    _ = (Ca * Cb) * (1 + x ^ 2)⁻¹ := by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity)]; ring

private lemma inv_ofReal_sub_eq (γ : ℂ) (x : ℝ) :
    ((x : ℂ) - γ)⁻¹ =
      (((x - γ.re) / ((x - γ.re) ^ 2 + γ.im ^ 2) : ℝ) : ℂ) +
        ((γ.im / ((x - γ.re) ^ 2 + γ.im ^ 2) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.inv_def]
  apply Complex.ext <;> simp [Complex.normSq_apply, sq, div_eq_mul_inv]

private lemma hasDerivAt_half_log_quad (γ : ℂ) (hγ : γ.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((t - γ.re) ^ 2 + γ.im ^ 2))
      ((x - γ.re) / ((x - γ.re) ^ 2 + γ.im ^ 2)) x := by
  have hpos : (x - γ.re) ^ 2 + γ.im ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ (t - γ.re) ^ 2 + γ.im ^ 2) (2 * (x - γ.re)) x := by
    have hsub := (hasDerivAt_id x).sub_const γ.re
    simpa [mul_one] using (hsub.pow 2).add_const (γ.im ^ 2)
  have hlog := (hinner.log hpos).const_mul (1 / 2 : ℝ)
  convert hlog using 1; field_simp

private lemma hasDerivAt_arctan_shift (γ : ℂ) (hγ : γ.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - γ.re) / γ.im))
      (γ.im / ((x - γ.re) ^ 2 + γ.im ^ 2)) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (t - γ.re) / γ.im) (1 / γ.im) x := by
    simpa using ((hasDerivAt_id x).sub_const γ.re).div_const γ.im
  have harc := (Real.hasDerivAt_arctan ((x - γ.re) / γ.im)).comp x hinner
  dsimp only [Function.comp_def] at harc
  convert harc using 1
  field_simp; ring

private lemma tendsto_log_quad_ratio_atTop (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    Tendsto (fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.log ((t - a) ^ 2 + b ^ 2) -
          (1 / 2 : ℝ) * Real.log ((t - c) ^ 2 + d ^ 2)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun t : ℝ ↦ (1 - a / t) ^ 2 + (b / t) ^ 2) atTop (𝓝 1) := by
    have hb' : Tendsto (fun t : ℝ ↦ b / t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := b)).div_atTop tendsto_id
    have ha : Tendsto (fun t : ℝ ↦ 1 - a / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
    simpa using (ha.pow 2).add (hb'.pow 2)
  have hden : Tendsto (fun t : ℝ ↦ (1 - c / t) ^ 2 + (d / t) ^ 2) atTop (𝓝 1) := by
    have hd' : Tendsto (fun t : ℝ ↦ d / t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := d)).div_atTop tendsto_id
    have hc : Tendsto (fun t : ℝ ↦ 1 - c / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
    simpa using (hc.pow 2).add (hd'.pow 2)
  have hrat : Tendsto (fun t : ℝ ↦ ((t - a) ^ 2 + b ^ 2) / ((t - c) ^ 2 + d ^ 2))
      atTop (𝓝 1) := by
    refine (by simpa [Pi.div_def] using hnum.div hden one_ne_zero :
      Tendsto (fun t : ℝ ↦ ((1 - a / t) ^ 2 + (b / t) ^ 2) / ((1 - c / t) ^ 2 + (d / t) ^ 2))
        atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  have hlog : Tendsto (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.log (((t - a) ^ 2 + b ^ 2) / ((t - c) ^ 2 + d ^ 2))) atTop (𝓝 0) := by
    simpa [Real.log_one] using
      tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat)
  refine hlog.congr fun t ↦ ?_
  rw [Real.log_div (by positivity) (by positivity)]; ring

private lemma tendsto_arctan_shift_sub (γ : ℂ) (hγ : γ.im ≠ 0) :
    Tendsto (fun R : ℝ ↦
        Real.arctan ((R - γ.re) / γ.im) - Real.arctan ((-R - γ.re) / γ.im))
      atTop (𝓝 ((if 0 < γ.im then (1 : ℝ) else -1) * Real.pi)) := by
  have hlin : ∀ c : ℝ, Tendsto (fun R : ℝ ↦ R - c) atTop atTop := fun c ↦
    (tendsto_atTop_add_const_right atTop (-c) tendsto_id).congr fun R ↦ (sub_eq_add_neg R c).symm
  rcases lt_or_gt_of_ne hγ with hlt | hgt
  · rw [ite_eq_right hlt.not_gt]
    have h1 : Tendsto (fun R : ℝ ↦ (R - γ.re) / γ.im) atTop atBot :=
      (hlin γ.re).atTop_div_const_of_neg hlt
    have h2 : Tendsto (fun R : ℝ ↦ (-R - γ.re) / γ.im) atTop atTop :=
      ((hlin (-γ.re)).atTop_div_const (neg_pos.mpr hlt)).congr fun R ↦ by ring
    have ht1 : Tendsto (fun R : ℝ ↦ Real.arctan ((R - γ.re) / γ.im)) atTop (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp h1
    have ht2 : Tendsto (fun R : ℝ ↦ Real.arctan ((-R - γ.re) / γ.im)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h2
    simpa [show -(Real.pi / 2) - Real.pi / 2 = -1 * Real.pi by ring] using ht1.sub ht2
  · rw [ite_eq_left hgt]
    have h1 : Tendsto (fun R : ℝ ↦ (R - γ.re) / γ.im) atTop atTop :=
      (hlin γ.re).atTop_div_const hgt
    have h2 : Tendsto (fun R : ℝ ↦ (-R - γ.re) / γ.im) atTop atBot :=
      ((hlin (-γ.re)).atTop_div_const_of_neg (neg_neg_of_pos hgt)).congr fun R ↦ by ring
    have ht1 : Tendsto (fun R : ℝ ↦ Real.arctan ((R - γ.re) / γ.im)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1
    have ht2 : Tendsto (fun R : ℝ ↦ Real.arctan ((-R - γ.re) / γ.im))
        atTop (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp h2
    simpa [show Real.pi / 2 - -(Real.pi / 2) = 1 * Real.pi by ring] using ht1.sub ht2

private lemma integral_inv_sub_mul_inv_sub {α β : ℂ} (hα : α.im ≠ 0) (hβ : β.im ≠ 0) :
    ∫ x : ℝ, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹ =
      if 0 < α.im ∧ β.im < 0 then (2 * Real.pi * Complex.I) / (α - β)
      else if α.im < 0 ∧ 0 < β.im then (2 * Real.pi * Complex.I) / (β - α)
      else 0 := by
  have hint := integrable_inv_sub_mul_inv_sub hα hβ
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹) atTop
      (𝓝 (∫ x : ℝ, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  by_cases hab : α = β
  · subst hab
    have hneg : ∀ y : ℝ, (y : ℂ) - α ≠ 0 := fun y h ↦ hα (by simpa using congrArg Complex.im h)
    have hderiv : ∀ (R x : ℝ), x ∈ uIcc (-R) R →
        HasDerivAt (fun t : ℝ ↦ -((t : ℂ) - α)⁻¹) (((x : ℂ) - α)⁻¹ * ((x : ℂ) - α)⁻¹) x := by
      intro R x _
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - α) 1 x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).sub_const α
      convert (hd.inv (hneg x)).neg using 1
      have := hneg x; field_simp
    have hlim2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - α)⁻¹)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ -((R : ℂ) - α)⁻¹ - -(((-R : ℝ) : ℂ) - α)⁻¹) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun R : ℝ ↦ ((R : ℂ) - α)⁻¹) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp_rw [norm_inv]
          refine tendsto_inv_atTop_zero.comp ?_
          rw [tendsto_atTop_atTop]
          intro b
          refine ⟨max b 0 + ‖α‖, fun R hR ↦ ?_⟩
          have h1 := norm_sub_norm_le (R : ℂ) α
          rw [Complex.norm_real,
            Real.norm_of_nonneg (by linarith [le_max_right b 0, norm_nonneg α])] at h1
          linarith [le_max_left b 0]
        have ht2 : Tendsto (fun R : ℝ ↦ (((-R : ℝ) : ℂ) - α)⁻¹) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp_rw [norm_inv]
          refine tendsto_inv_atTop_zero.comp ?_
          rw [tendsto_atTop_atTop]
          intro b
          refine ⟨max b 0 + ‖α‖, fun R hR ↦ ?_⟩
          have h1 := norm_sub_norm_le ((-R : ℝ) : ℂ) α
          rw [Complex.norm_real, norm_neg,
            Real.norm_of_nonneg (by linarith [le_max_right b 0, norm_nonneg α])] at h1
          linarith [le_max_left b 0]
        simpa using ht1.neg.sub ht2.neg
      refine h0.congr fun R ↦ ?_
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv R)
        (hint.intervalIntegrable)).symm
    have hres : ∫ x : ℝ, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - α)⁻¹ = 0 := tendsto_nhds_unique hlim hlim2
    rw [hres]; split_ifs with h1 h2
    · exact absurd h1.1 h1.2.asymm
    · exact absurd h2.1 h2.2.asymm
    · rfl
  · have hsplit : ∀ x : ℝ, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹ =
        (α - β)⁻¹ * (((x : ℂ) - α)⁻¹ - ((x : ℂ) - β)⁻¹) := fun x ↦ by
      have ha0 : (x : ℂ) - α ≠ 0 := fun h ↦ hα (by simpa using congrArg Complex.im h)
      have hb0 : (x : ℂ) - β ≠ 0 := fun h ↦ hβ (by simpa using congrArg Complex.im h)
      have hab0 : α - β ≠ 0 := sub_ne_zero.mpr hab
      field_simp; ring
    let F_re : ℝ → ℝ := fun x ↦
      (1 / 2 : ℝ) * Real.log ((x - α.re) ^ 2 + α.im ^ 2) -
        (1 / 2 : ℝ) * Real.log ((x - β.re) ^ 2 + β.im ^ 2)
    let F_im : ℝ → ℝ := fun x ↦
      Real.arctan ((x - α.re) / α.im) - Real.arctan ((x - β.re) / β.im)
    let F : ℝ → ℂ := fun x ↦ (F_re x : ℂ) + (F_im x : ℂ) * Complex.I
    have hFderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) - α)⁻¹ - ((x : ℂ) - β)⁻¹) x := fun x ↦ by
      have hre := (hasDerivAt_half_log_quad α hα x).sub (hasDerivAt_half_log_quad β hβ x)
      have him := (hasDerivAt_arctan_shift α hα x).sub (hasDerivAt_arctan_shift β hβ x)
      have hreC : HasDerivAt (fun t : ℝ ↦ (F_re t : ℂ))
          (((x - α.re) / ((x - α.re) ^ 2 + α.im ^ 2) -
            (x - β.re) / ((x - β.re) ^ 2 + β.im ^ 2) : ℝ) : ℂ) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hre)
      have himC : HasDerivAt (fun t : ℝ ↦ (F_im t : ℂ) * Complex.I)
          ((((α.im / ((x - α.re) ^ 2 + α.im ^ 2) -
            β.im / ((x - β.re) ^ 2 + β.im ^ 2) : ℝ) : ℂ)) * Complex.I) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x him).mul_const Complex.I
      convert hreC.add himC using 1
      rw [inv_ofReal_sub_eq α x, inv_ofReal_sub_eq β x]; push_cast; ring
    have hF_re_top : Tendsto (fun R : ℝ ↦ F_re R - F_re (-R)) atTop (𝓝 0) := by
      have h1 : Tendsto F_re atTop (𝓝 0) :=
        tendsto_log_quad_ratio_atTop α.re α.im β.re β.im hα hβ
      have h2 := tendsto_log_quad_ratio_atTop (-α.re) α.im (-β.re) β.im hα hβ
      have h2' : Tendsto (fun R : ℝ ↦ F_re (-R)) atTop (𝓝 0) := by
        refine h2.congr fun R ↦ ?_
        simp only [F_re, show (-R : ℝ) - α.re = -(R - (-α.re)) by ring,
          show (-R : ℝ) - β.re = -(R - (-β.re)) by ring, neg_sq]
      simpa using h1.sub h2'
    have hF_im_top : Tendsto (fun R : ℝ ↦ F_im R - F_im (-R)) atTop
        (𝓝 (((if 0 < α.im then (1 : ℝ) else -1) -
          (if 0 < β.im then (1 : ℝ) else -1)) * Real.pi)) := by
      have h1 := tendsto_arctan_shift_sub α hα
      have h2 := tendsto_arctan_shift_sub β hβ
      simpa [F_im, sub_mul,
        show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
        using h1.sub h2
    have hdiff_lim : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (((x : ℂ) - α)⁻¹ - ((x : ℂ) - β)⁻¹))
        atTop (𝓝 (((((if 0 < α.im then (1 : ℝ) else -1) -
          (if 0 < β.im then (1 : ℝ) else -1)) * Real.pi : ℝ) : ℂ) * Complex.I)) := by
      have hF_lim : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop
          (𝓝 (((((if 0 < α.im then (1 : ℝ) else -1) -
            (if 0 < β.im then (1 : ℝ) else -1)) * Real.pi : ℝ) : ℂ) * Complex.I)) := by
        have hreC := (Complex.continuous_ofReal.tendsto 0).comp hF_re_top
        have himC := ((Complex.continuous_ofReal.tendsto _).comp hF_im_top).mul_const Complex.I
        simpa [F, show ∀ r₁ r₂ i₁ i₂ : ℂ, (r₁ + i₁ * Complex.I) - (r₂ + i₂ * Complex.I) =
          (r₁ - r₂) + (i₁ - i₂) * Complex.I by intros; ring] using hreC.add himC
      refine hF_lim.congr fun R ↦ ?_
      have hcont_diff : Continuous fun x : ℝ ↦ ((x : ℂ) - α)⁻¹ - ((x : ℂ) - β)⁻¹ :=
        (Continuous.inv₀ (by fun_prop) fun x h ↦ hα (by simpa using congrArg Complex.im h)).sub
          (Continuous.inv₀ (by fun_prop) fun x h ↦ hβ (by simpa using congrArg Complex.im h))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hFderiv x)
        (hcont_diff.intervalIntegrable (-R) R)).symm
    have hlim2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, ((x : ℂ) - α)⁻¹ * ((x : ℂ) - β)⁻¹)
        atTop (𝓝 ((α - β)⁻¹ * (((((if 0 < α.im then (1 : ℝ) else -1) -
          (if 0 < β.im then (1 : ℝ) else -1)) * Real.pi : ℝ) : ℂ) * Complex.I))) := by
      have hmul := (tendsto_const_nhds (x := (α - β)⁻¹)).mul hdiff_lim
      refine hmul.congr fun R ↦ ?_
      simp_rw [hsplit, intervalIntegral.integral_const_mul]
    have hres := tendsto_nhds_unique hlim hlim2
    rw [hres]
    rcases lt_or_gt_of_ne hα with ha | ha <;> rcases lt_or_gt_of_ne hβ with hb | hb
    · simp [ha, hb, ha.not_gt, hb.not_gt]
    · simp only [ha, hb, ha.not_gt, ↓reduceIte, and_true, false_and]
      push_cast; rw [show α - β = -(β - α) by ring, inv_neg]; ring
    · simp only [ha, hb, hb.not_gt, ↓reduceIte, and_true]
      push_cast; ring
    · simp [ha, hb, ha.not_gt, hb.not_gt]

/-- The Cauchy kernel `2 * π * Δ / (Δ ^ 2 + s ^ 2)`. -/
def cauchyKernel (Δ s : ℝ) : ℝ := 2 * Real.pi * Δ / (Δ ^ 2 + s ^ 2)

theorem cauchyKernel_def (Δ s : ℝ) : cauchyKernel Δ s = 2 * Real.pi * Δ / (Δ ^ 2 + s ^ 2) := rfl

@[simp]
theorem cauchyKernel_zero_left (s : ℝ) : cauchyKernel 0 s = 0 := by simp [cauchyKernel_def]

private lemma cauchyKernel_eq_im_mul (Δ s : ℝ) :
    ((2 * Real.pi * Complex.I) / (Δ + s * Complex.I)).im = cauchyKernel Δ s := by
  rw [div_eq_mul_inv, Complex.inv_def, cauchyKernel_def]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.normSq_apply, sq, div_eq_mul_inv,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma propKernel_sub_neg_sum (u : ℂ) (x y : ℝ) :
    propKernel u (x + y * Complex.I) =
      -(((x : ℂ) - (u - y * Complex.I))⁻¹ + ((x : ℂ) - (starRingEnd ℂ u - y * Complex.I))⁻¹) := by
  rw [propKernel_def]
  have h1 : u - (x + y * Complex.I) = -((x : ℂ) - (u - y * Complex.I)) := by ring
  have h2 : starRingEnd ℂ u - (x + y * Complex.I) =
      -((x : ℂ) - (starRingEnd ℂ u - y * Complex.I)) := by ring
  rw [h1, h2, inv_neg, inv_neg, ← neg_add]

private lemma conj_propKernel_sub_neg_sum (v : ℂ) (x y : ℝ) :
    starRingEnd ℂ (propKernel v (x + y * Complex.I)) =
      -(((x : ℂ) - (starRingEnd ℂ v + y * Complex.I))⁻¹ +
        ((x : ℂ) - (v + y * Complex.I))⁻¹) := by
  rw [propKernel_def, map_add, map_inv₀, map_inv₀]
  simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h1 : starRingEnd ℂ v - (x + y * -Complex.I) =
      -((x : ℂ) - (starRingEnd ℂ v + y * Complex.I)) := by ring
  have h2 : v - (x + y * -Complex.I) = -((x : ℂ) - (v + y * Complex.I)) := by ring
  rw [h1, h2, inv_neg, inv_neg, ← neg_add]

private lemma integral_wedgeDensity_re_slice {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    {y : ℝ} (hy : 0 < y) (hyu : y ≠ u.im) (hyv : y ≠ v.im) :
    Integrable (fun x : ℝ ↦ wedgeDensity u v (x + y * Complex.I)) ∧
      (∫ x : ℝ, wedgeDensity u v (x + y * Complex.I)) =
        cauchyKernel (v.re - u.re) (2 * y + u.im + v.im) +
        (if v.im < y then cauchyKernel (v.re - u.re) (2 * y + u.im - v.im) else 0) +
        (if u.im < y then cauchyKernel (v.re - u.re) (2 * y - u.im + v.im) else 0) +
        (if max u.im v.im < y then cauchyKernel (v.re - u.re) (2 * y - u.im - v.im)
          else if y < min u.im v.im then -cauchyKernel (v.re - u.re) (2 * y - u.im - v.im)
          else 0) := by
  set α₁ : ℂ := u - y * Complex.I
  set α₂ : ℂ := starRingEnd ℂ u - y * Complex.I
  set β₁ : ℂ := starRingEnd ℂ v + y * Complex.I
  set β₂ : ℂ := v + y * Complex.I
  have hα₁ : α₁.im ≠ 0 := by simp [α₁, sub_ne_zero.mpr hyu.symm]
  have hα₂ : α₂.im ≠ 0 := by intro h; simp [α₂] at h; linarith
  have hβ₁ : β₁.im ≠ 0 := by intro h; simp [β₁] at h; exact hyv (by linarith)
  have hβ₂ : β₂.im ≠ 0 := by intro h; simp [β₂] at h; linarith
  have h11 := integrable_inv_sub_mul_inv_sub hα₁ hβ₁
  have h12 := integrable_inv_sub_mul_inv_sub hα₁ hβ₂
  have h21 := integrable_inv_sub_mul_inv_sub hα₂ hβ₁
  have h22 := integrable_inv_sub_mul_inv_sub hα₂ hβ₂
  have h22_21 : Integrable fun x : ℝ ↦
      ((x : ℂ) - α₂)⁻¹ * ((x : ℂ) - β₂)⁻¹ + ((x : ℂ) - α₂)⁻¹ * ((x : ℂ) - β₁)⁻¹ :=
    h22.add h21
  have h22_21_12 : Integrable fun x : ℝ ↦
      ((x : ℂ) - α₂)⁻¹ * ((x : ℂ) - β₂)⁻¹ + ((x : ℂ) - α₂)⁻¹ * ((x : ℂ) - β₁)⁻¹ +
        ((x : ℂ) - α₁)⁻¹ * ((x : ℂ) - β₂)⁻¹ :=
    h22_21.add h12
  have hexp : ∀ x : ℝ,
      propKernel u (x + y * Complex.I) * starRingEnd ℂ (propKernel v (x + y * Complex.I)) =
        ((x : ℂ) - α₂)⁻¹ * ((x : ℂ) - β₂)⁻¹ + ((x : ℂ) - α₂)⁻¹ * ((x : ℂ) - β₁)⁻¹ +
        ((x : ℂ) - α₁)⁻¹ * ((x : ℂ) - β₂)⁻¹ + ((x : ℂ) - α₁)⁻¹ * ((x : ℂ) - β₁)⁻¹ := fun x ↦ by
    rw [propKernel_sub_neg_sum, conj_propKernel_sub_neg_sum, neg_mul_neg]
    dsimp only [α₁, α₂, β₁, β₂]; ring
  have hcint : Integrable fun x : ℝ ↦
      propKernel u (x + y * Complex.I) * starRingEnd ℂ (propKernel v (x + y * Complex.I)) := by
    simp_rw [hexp]; exact h22_21_12.add h11
  have hrint : Integrable fun x : ℝ ↦ wedgeDensity u v (x + y * Complex.I) := by
    simp_rw [wedgeDensity_eq_im_mul_conj]
    exact Complex.imCLM.integrable_comp hcint
  refine ⟨hrint, ?_⟩
  simp_rw [wedgeDensity_eq_im_mul_conj]
  rw [show (∫ x : ℝ, (propKernel u (x + y * Complex.I) *
      starRingEnd ℂ (propKernel v (x + y * Complex.I))).im) =
      (∫ x : ℝ, propKernel u (x + y * Complex.I) *
        starRingEnd ℂ (propKernel v (x + y * Complex.I))).im by
    simpa only [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm hcint]
  simp_rw [hexp]
  rw [integral_add h22_21_12 h11, integral_add h22_21 h12, integral_add h22 h21]
  rw [Complex.add_im, Complex.add_im, Complex.add_im]
  rw [integral_inv_sub_mul_inv_sub hα₂ hβ₂, integral_inv_sub_mul_inv_sub hα₂ hβ₁,
    integral_inv_sub_mul_inv_sub hα₁ hβ₂, integral_inv_sub_mul_inv_sub hα₁ hβ₁]
  have hα₂_neg : α₂.im < 0 := by simp [α₂]; linarith
  have hβ₂_pos : 0 < β₂.im := by simp [β₂]; linarith
  have ht22 : (((if 0 < α₂.im ∧ β₂.im < 0 then (2 * Real.pi * Complex.I) / (α₂ - β₂)
      else if α₂.im < 0 ∧ 0 < β₂.im then (2 * Real.pi * Complex.I) / (β₂ - α₂) else 0)).im) =
      cauchyKernel (v.re - u.re) (2 * y + u.im + v.im) := by
    rw [ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith), ite_eq_left ⟨hα₂_neg, hβ₂_pos⟩]
    rw [show β₂ - α₂ = ((v.re - u.re : ℝ) : ℂ) + ((2 * y + u.im + v.im : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [α₂, β₂]; ring]
    exact cauchyKernel_eq_im_mul _ _
  have ht21 : (((if 0 < α₂.im ∧ β₁.im < 0 then (2 * Real.pi * Complex.I) / (α₂ - β₁)
      else if α₂.im < 0 ∧ 0 < β₁.im then (2 * Real.pi * Complex.I) / (β₁ - α₂) else 0)).im) =
      if v.im < y then cauchyKernel (v.re - u.re) (2 * y + u.im - v.im) else 0 := by
    rw [ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith)]
    by_cases hvy : v.im < y
    · have hβ₁_pos : 0 < β₁.im := by simp [β₁]; linarith
      rw [ite_eq_left ⟨hα₂_neg, hβ₁_pos⟩, ite_eq_left hvy]
      rw [show β₁ - α₂ = ((v.re - u.re : ℝ) : ℂ) + ((2 * y + u.im - v.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [α₂, β₁]; ring]
      exact cauchyKernel_eq_im_mul _ _
    · have hβ₁_le : β₁.im ≤ 0 := by simp [β₁]; linarith [not_lt.mp hvy]
      rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith), ite_eq_right hvy, Complex.zero_im]
  have ht12 : (((if 0 < α₁.im ∧ β₂.im < 0 then (2 * Real.pi * Complex.I) / (α₁ - β₂)
      else if α₁.im < 0 ∧ 0 < β₂.im then (2 * Real.pi * Complex.I) / (β₂ - α₁) else 0)).im) =
      if u.im < y then cauchyKernel (v.re - u.re) (2 * y - u.im + v.im) else 0 := by
    rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
    by_cases huy : u.im < y
    · have hα₁_neg : α₁.im < 0 := by simp [α₁]; linarith
      rw [ite_eq_left ⟨hα₁_neg, hβ₂_pos⟩, ite_eq_left huy]
      rw [show β₂ - α₁ = ((v.re - u.re : ℝ) : ℂ) + ((2 * y - u.im + v.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [α₁, β₂]; ring]
      exact cauchyKernel_eq_im_mul _ _
    · have hα₁_ge : 0 ≤ α₁.im := by simp [α₁]; linarith [not_lt.mp huy]
      rw [ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith), ite_eq_right huy, Complex.zero_im]
  have ht11 : (((if 0 < α₁.im ∧ β₁.im < 0 then (2 * Real.pi * Complex.I) / (α₁ - β₁)
      else if α₁.im < 0 ∧ 0 < β₁.im then (2 * Real.pi * Complex.I) / (β₁ - α₁) else 0)).im) =
      if max u.im v.im < y then cauchyKernel (v.re - u.re) (2 * y - u.im - v.im)
      else if y < min u.im v.im then
        -cauchyKernel (v.re - u.re) (2 * y - u.im - v.im) else 0 := by
    by_cases hm1 : max u.im v.im < y
    · have huy : u.im < y := (le_max_left _ _).trans_lt hm1
      have hvy : v.im < y := (le_max_right _ _).trans_lt hm1
      have hα₁_neg : α₁.im < 0 := by simp [α₁]; linarith
      have hβ₁_pos : 0 < β₁.im := by simp [β₁]; linarith
      rw [ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith), ite_eq_left ⟨hα₁_neg, hβ₁_pos⟩,
        ite_eq_left hm1]
      rw [show β₁ - α₁ = ((v.re - u.re : ℝ) : ℂ) + ((2 * y - u.im - v.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [α₁, β₁]; ring]
      exact cauchyKernel_eq_im_mul _ _
    · by_cases hm2 : y < min u.im v.im
      · have huy : y < u.im := hm2.trans_le (min_le_left _ _)
        have hvy : y < v.im := hm2.trans_le (min_le_right _ _)
        have hα₁_pos : 0 < α₁.im := by simp [α₁]; linarith
        have hβ₁_neg : β₁.im < 0 := by simp [β₁]; linarith
        rw [ite_eq_left ⟨hα₁_pos, hβ₁_neg⟩, ite_eq_right hm1, ite_eq_left hm2]
        rw [show α₁ - β₁ = ((-(v.re - u.re) : ℝ) : ℂ) +
            ((u.im + v.im - 2 * y : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [α₁, β₁]; ring]
        rw [cauchyKernel_eq_im_mul _ _]
        simp [cauchyKernel_def,
          show (u.im + v.im - 2 * y) ^ 2 = (2 * y - u.im - v.im) ^ 2 by ring]
        ring
      · have hnot1 : ¬ (0 < α₁.im ∧ β₁.im < 0) := by
          intro ⟨h1, h2⟩; simp only [α₁, β₁, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
            add_zero, Complex.conj_im] at h1 h2
          exact hm2 (lt_min (by linarith) (by linarith))
        have hnot2 : ¬ (α₁.im < 0 ∧ 0 < β₁.im) := by
          intro ⟨h1, h2⟩; simp only [α₁, β₁, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
            add_zero, Complex.conj_im] at h1 h2
          exact hm1 (max_lt (by linarith) (by linarith))
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hm1, ite_eq_right hm2,
          Complex.zero_im]
  rw [ht22, ht21, ht12, ht11]

/-! ### Outer Integration over `y ∈ (0, ∞)` -/

private lemma hasDerivAt_pi_arctan_shift (Δ σ y : ℝ) (hΔ : Δ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * Real.arctan ((2 * t + σ) / Δ))
      (cauchyKernel Δ (2 * y + σ)) y := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (2 * t + σ) / Δ) (2 / Δ) y := by
    simpa using (((hasDerivAt_id y).const_mul 2).add_const σ).div_const Δ
  have harc := ((Real.hasDerivAt_arctan ((2 * y + σ) / Δ)).comp y hinner).const_mul Real.pi
  dsimp only [Function.comp_def] at harc
  convert harc using 1
  rw [cauchyKernel_def]; field_simp

private lemma integral_cauchyKernel_Ioi {Δ σ c : ℝ} (hΔ : Δ ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ cauchyKernel Δ (2 * y + σ)) (Set.Ioi c) ∧
      (∫ y in Set.Ioi c, cauchyKernel Δ (2 * y + σ)) =
        Real.pi * ((if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) -
          Real.arctan ((2 * c + σ) / Δ)) := by
  have hint_pos : ∀ Δ' > 0, IntegrableOn (fun y : ℝ ↦ cauchyKernel Δ' (2 * y + σ)) (Set.Ioi c) ∧
      (∫ y in Set.Ioi c, cauchyKernel Δ' (2 * y + σ)) =
        Real.pi * (Real.pi / 2 - Real.arctan ((2 * c + σ) / Δ')) := fun Δ' hΔ' ↦ by
    have ht : Tendsto (fun t : ℝ ↦ Real.pi * Real.arctan ((2 * t + σ) / Δ')) atTop
        (𝓝 (Real.pi * (Real.pi / 2))) := by
      have hl : Tendsto (fun t : ℝ ↦ (2 * t + σ) / Δ') atTop atTop :=
        ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds).atTop_div_const hΔ'
      exact tendsto_const_nhds.mul
        ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hl)
    have hint := integrableOn_Ioi_deriv_of_nonneg' (a := c)
      (fun y _ ↦ hasDerivAt_pi_arctan_shift Δ' σ y hΔ'.ne')
      (fun y _ ↦ by rw [cauchyKernel_def]; positivity) ht
    have hev := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun y _ ↦ hasDerivAt_pi_arctan_shift Δ' σ y hΔ'.ne') hint ht
    exact ⟨hint, by simpa [mul_sub] using hev⟩
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · rw [ite_eq_right hlt.not_gt]
    obtain ⟨hint', hev'⟩ := hint_pos (-Δ) (neg_pos.mpr hlt)
    have heq : (fun y : ℝ ↦ cauchyKernel Δ (2 * y + σ)) =
        fun y : ℝ ↦ -cauchyKernel (-Δ) (2 * y + σ) := funext fun y ↦ by
      simp [cauchyKernel_def]; ring
    refine ⟨by simpa [heq] using hint'.neg, ?_⟩
    rw [heq, integral_neg, hev', div_neg, Real.arctan_neg]; ring
  · rw [ite_eq_left hgt]
    exact hint_pos Δ hgt

private lemma integral_cauchyKernel_Ioo {Δ σ a b : ℝ} (hΔ : Δ ≠ 0) (hab : a ≤ b) :
    (∫ y in Set.Ioo a b, cauchyKernel Δ (2 * y + σ)) =
      Real.pi * (Real.arctan ((2 * b + σ) / Δ) - Real.arctan ((2 * a + σ) / Δ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_pi_arctan_shift Δ σ y hΔ)
    (Continuous.intervalIntegrable (by
      simp_rw [cauchyKernel_def]
      refine Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by
        have := sq_pos_of_ne_zero hΔ; linarith [sq_nonneg (2 * y + σ)]) a b)]
  ring

private lemma arg_ofReal_add_ofReal_mul_I {x y : ℝ} (hy : 0 < y) :
    Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) = Real.pi / 2 - Real.arctan (x / y) := by
  set θ : ℝ := Real.pi / 2 - Real.arctan (x / y)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := Real.neg_pi_div_two_lt_arctan (x / y)
    have h2 := Real.arctan_lt_pi_div_two (x / y)
    dsimp only [θ]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsq : 0 < √(x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq_eq : √(1 + (x / y) ^ 2) = √(x ^ 2 + y ^ 2) / y := by
    rw [show 1 + (x / y) ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
  have hcos : Real.cos θ = x / √(x ^ 2 + y ^ 2) := by
    rw [show θ = Real.pi / 2 - Real.arctan (x / y) from rfl, Real.cos_pi_div_two_sub,
      Real.sin_arctan, hsq_eq]
    field_simp
  have hsin : Real.sin θ = y / √(x ^ 2 + y ^ 2) := by
    rw [show θ = Real.pi / 2 - Real.arctan (x / y) from rfl, Real.sin_pi_div_two_sub,
      Real.cos_arctan, hsq_eq]
    field_simp
  have heq : (x : ℂ) + (y : ℂ) * Complex.I =
      (√(x ^ 2 + y ^ 2) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp <;> field_simp
  rw [heq, Complex.arg_mul_cos_add_sin_mul_I hsq hθ_mem]

/-! ### Master Wedge Integral and Specializations -/

/-- **Master Kontsevich wedge integral**: for any $u, v \in \overline{\mathbb{H}}$ (not both real
and equal),
$$\int_{z \in \mathbb{H}} d\varphi(z, u) \wedge d\varphi(z, v) =
  2\pi\big(\pi - 2\arg(v - \bar{u})\big).$$ -/
theorem integral_wedgeDensity {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (huv : 0 < u.im ∨ 0 < v.im ∨ u ≠ v) :
    ∫ z in upperHalfPlaneSet, wedgeDensity u v z =
      2 * Real.pi * (Real.pi - 2 * Complex.arg (v - starRingEnd ℂ u)) := by
  have hint := integrableOn_wedgeDensity u v hu hv
  have hpre :
      Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
        upperHalfPlaneSet := by
    ext z; simp [upperHalfPlaneSet]
  have hfub : (∫ z in upperHalfPlaneSet, wedgeDensity u v z) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x : ℝ, wedgeDensity u v (x + y * Complex.I) := by
    have h1 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ wedgeDensity u v (p.1 + p.2 * Complex.I))
      ((univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ))
    have hcomp : ∀ z : ℂ,
        wedgeDensity u v ((Complex.measurableEquivRealProd z).1 +
          (Complex.measurableEquivRealProd z).2 * Complex.I) = wedgeDensity u v z := by
      intro z; congr 1; exact Complex.re_add_im z
    simp_rw [hcomp, hpre] at h1
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ wedgeDensity u v (p.1 + p.2 * Complex.I))
        ((univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      have heq := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
        Complex.measurableEquivRealProd.measurableEmbedding (f := fun p : ℝ × ℝ ↦
          wedgeDensity u v (p.1 + p.2 * Complex.I)) (s := (univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ))).1
      rw [hpre] at heq
      exact heq (hint.congr_fun (fun z _ ↦ (hcomp z).symm) measurableSet_upperHalfPlaneSet)
    rw [Measure.volume_eq_prod] at hint_prod
    have hint_swap : IntegrableOn (fun p : ℝ × ℝ ↦ wedgeDensity u v (p.2 + p.1 * Complex.I))
        (Set.Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := hint_prod.swap
    rw [h1, Measure.volume_eq_prod, ← setIntegral_prod_swap]
    dsimp only [Prod.swap]
    rw [setIntegral_prod _ hint_swap]
    simp only [setIntegral_univ]
  rw [hfub]
  let Δ := v.re - u.re
  let b := u.im
  let d := v.im
  have hae : (fun y : ℝ ↦ ∫ x : ℝ, wedgeDensity u v (x + y * Complex.I))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun y : ℝ ↦ cauchyKernel Δ (2 * y + b + d) +
        (Set.Ioi d).indicator (fun y ↦ cauchyKernel Δ (2 * y + b - d)) y +
        (Set.Ioi b).indicator (fun y ↦ cauchyKernel Δ (2 * y - b + d)) y +
        ((Set.Ioi (max b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y -
          (Set.Ioo 0 (min b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y) := by
    have hne : ∀ a : ℝ, ∀ᵐ y ∂volume.restrict (Set.Ioi (0 : ℝ)), y ≠ a := fun a ↦
      ae_restrict_of_ae <| by
        rw [ae_iff]
        exact measure_mono_null (fun y hy ↦ by simpa [mem_singleton_iff] using hy)
          (Real.volume_singleton (a := a))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne b, hne d] with y hy0 hyb hyd
    rw [(integral_wedgeDensity_re_slice hu hv hy0 hyb hyd).2]
    have h4 : (if max b d < y then cauchyKernel Δ (2 * y - b - d)
        else if y < min b d then -cauchyKernel Δ (2 * y - b - d) else 0) =
        (Set.Ioi (max b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y -
        (Set.Ioo 0 (min b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y := by
      simp only [indicator_apply, mem_Ioi, mem_Ioo]
      by_cases h1 : max b d < y
      · have h2 : ¬ (0 < y ∧ y < min b d) := fun ⟨_, hy'⟩ ↦ by
          have := lt_of_le_of_lt (min_le_max : min b d ≤ max b d) h1; linarith
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, sub_zero]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : y < min b d
        · rw [ite_eq_left h2, ite_eq_left ⟨hy0, h2⟩, zero_sub]
        · have h2' : ¬ (0 < y ∧ y < min b d) := fun ⟨_, hy'⟩ ↦ h2 hy'
          rw [ite_eq_right h2, ite_eq_right h2', sub_self]
    dsimp only [Δ, b, d] at h4 ⊢
    rw [h4]
    simp only [indicator_apply, mem_Ioi]
  rw [integral_congr_ae hae]
  by_cases hΔ : Δ = 0
  · have hzero_fn : ∀ y : ℝ, cauchyKernel Δ (2 * y + b + d) +
        (Set.Ioi d).indicator (fun y ↦ cauchyKernel Δ (2 * y + b - d)) y +
        (Set.Ioi b).indicator (fun y ↦ cauchyKernel Δ (2 * y - b + d)) y +
        ((Set.Ioi (max b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y -
          (Set.Ioo 0 (min b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y) = 0 := by
      intro y; simp [hΔ, cauchyKernel_zero_left]
    simp_rw [hzero_fn, integral_zero]
    have hbd_pos : 0 < b + d := by
      by_contra hle
      have hb0 : u.im = 0 := by dsimp only [b, d] at hle; linarith
      have hd0 : v.im = 0 := by dsimp only [b, d] at hle; linarith
      rcases huv with hu' | hv' | hne
      · linarith
      · linarith
      · exact hne (Complex.ext (by dsimp only [Δ] at hΔ; linarith) (hb0.trans hd0.symm))
    have hvcu : v - starRingEnd ℂ u = ((0 : ℝ) : ℂ) + ((b + d : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Δ, b, d, hΔ]; ring
    rw [hvcu, arg_ofReal_add_ofReal_mul_I hbd_pos, zero_div, Real.arctan_zero, sub_zero]
    ring
  · obtain ⟨hint1, hev1⟩ := integral_cauchyKernel_Ioi (σ := b + d) (c := 0) hΔ
    obtain ⟨hint2, hev2⟩ := integral_cauchyKernel_Ioi (σ := b - d) (c := d) hΔ
    obtain ⟨hint3, hev3⟩ := integral_cauchyKernel_Ioi (σ := -b + d) (c := b) hΔ
    obtain ⟨hint4, hev4⟩ := integral_cauchyKernel_Ioi (σ := -b - d) (c := max b d) hΔ
    have hint1' : IntegrableOn (fun y : ℝ ↦ cauchyKernel Δ (2 * y + b + d)) (Set.Ioi 0) :=
      hint1.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi
    have hint2_ind : IntegrableOn
        ((Set.Ioi d).indicator (fun y ↦ cauchyKernel Δ (2 * y + b - d))) (Set.Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr
        (hint2.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi)).integrableOn
    have hint3_ind : IntegrableOn
        ((Set.Ioi b).indicator (fun y ↦ cauchyKernel Δ (2 * y - b + d))) (Set.Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr
        (hint3.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi)).integrableOn
    have hint4a_ind : IntegrableOn
        ((Set.Ioi (max b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d))) (Set.Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr
        (hint4.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi)).integrableOn
    have hcont4b : Continuous fun y : ℝ ↦ cauchyKernel Δ (2 * y - b - d) := by
      simp_rw [cauchyKernel_def]
      refine Continuous.div (by fun_prop) (by fun_prop) fun y ↦ ?_
      have := sq_pos_of_ne_zero hΔ; linarith [sq_nonneg (2 * y - b - d)]
    have hint4b_Ioo : IntegrableOn (fun y : ℝ ↦ cauchyKernel Δ (2 * y - b - d))
        (Set.Ioo 0 (min b d)) :=
      (hcont4b.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint4b_ind : IntegrableOn
        ((Set.Ioo 0 (min b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d))) (Set.Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hint4b_Ioo).integrableOn
    have h12_ind : IntegrableOn
        (fun y : ℝ ↦ cauchyKernel Δ (2 * y + b + d) +
          (Set.Ioi d).indicator (fun y ↦ cauchyKernel Δ (2 * y + b - d)) y) (Set.Ioi 0) :=
      hint1'.add hint2_ind
    have h123_ind : IntegrableOn
        (fun y : ℝ ↦ cauchyKernel Δ (2 * y + b + d) +
          (Set.Ioi d).indicator (fun y ↦ cauchyKernel Δ (2 * y + b - d)) y +
          (Set.Ioi b).indicator (fun y ↦ cauchyKernel Δ (2 * y - b + d)) y) (Set.Ioi 0) :=
      h12_ind.add hint3_ind
    have h4_ind : IntegrableOn
        (fun y : ℝ ↦ (Set.Ioi (max b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y -
          (Set.Ioo 0 (min b d)).indicator (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y) (Set.Ioi 0) :=
      hint4a_ind.sub hint4b_ind
    rw [integral_add h123_ind h4_ind, integral_add h12_ind hint3_ind,
      integral_add hint1' hint2_ind, integral_sub hint4a_ind hint4b_ind]
    have hI2 : (∫ y in Set.Ioi (0 : ℝ), (Set.Ioi d).indicator
        (fun y ↦ cauchyKernel Δ (2 * y + b - d)) y) =
        ∫ y in Set.Ioi d, cauchyKernel Δ (2 * y + (b - d)) := by
      rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.mpr hv]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf
    have hI3 : (∫ y in Set.Ioi (0 : ℝ), (Set.Ioi b).indicator
        (fun y ↦ cauchyKernel Δ (2 * y - b + d)) y) =
        ∫ y in Set.Ioi b, cauchyKernel Δ (2 * y + (-b + d)) := by
      rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.mpr hu]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf
    have hI4a : (∫ y in Set.Ioi (0 : ℝ), (Set.Ioi (max b d)).indicator
        (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y) =
        ∫ y in Set.Ioi (max b d), cauchyKernel Δ (2 * y + (-b - d)) := by
      rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
        sup_eq_right.mpr (le_max_of_le_left hu)]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf
    have hI4b : (∫ y in Set.Ioi (0 : ℝ), (Set.Ioo 0 (min b d)).indicator
        (fun y ↦ cauchyKernel Δ (2 * y - b - d)) y) =
        ∫ y in Set.Ioo 0 (min b d), cauchyKernel Δ (2 * y + (-b - d)) := by
      rw [setIntegral_indicator measurableSet_Ioo,
        show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 (min b d) = Set.Ioo 0 (min b d) from
          inter_eq_right.mpr Ioo_subset_Ioi_self]
      exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring_nf
    have hI1 : (∫ y in Set.Ioi (0 : ℝ), cauchyKernel Δ (2 * y + b + d)) =
        ∫ y in Set.Ioi (0 : ℝ), cauchyKernel Δ (2 * y + (b + d)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf
    rw [hI1, hI2, hI3, hI4a, hI4b, hev1, hev2, hev3, hev4,
      integral_cauchyKernel_Ioo hΔ (le_min (show 0 ≤ b from hu) (show 0 ≤ d from hv))]
    have hmax_min : (2 * max b d + (-b - d)) = -(2 * min b d + (-b - d)) ∧
        ((2 * d + (b - d)) = b + d) ∧ ((2 * b + (-b + d)) = b + d) := by
      refine ⟨?_, by ring, by ring⟩
      rcases le_total b d with hbd | hdb
      · rw [max_eq_right hbd, min_eq_left hbd]; ring
      · rw [max_eq_left hdb, min_eq_right hdb]; ring
    rw [show 2 * (0 : ℝ) + (b + d) = b + d by ring,
      show 2 * (0 : ℝ) + (-b - d) = -(b + d) by ring,
      hmax_min.1, hmax_min.2.1, hmax_min.2.2, neg_div, Real.arctan_neg, neg_div, Real.arctan_neg]
    have hsum :
        Real.pi * ((if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) - Real.arctan ((b + d) / Δ)) +
          Real.pi * ((if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) -
            Real.arctan ((b + d) / Δ)) +
          Real.pi * ((if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) -
            Real.arctan ((b + d) / Δ)) +
          (Real.pi * ((if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) -
            (-Real.arctan ((2 * min b d + (-b - d)) / Δ))) -
            Real.pi * (Real.arctan ((2 * min b d + (-b - d)) / Δ) -
              (-Real.arctan ((b + d) / Δ)))) =
          4 * Real.pi * ((if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) -
            Real.arctan ((b + d) / Δ)) := by ring
    rw [hsum]
    have hvcu : v - starRingEnd ℂ u = (Δ : ℂ) + ((b + d : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Δ, b, d]; ring
    rw [hvcu]
    rcases eq_or_lt_of_le (add_nonneg hu hv) with hbd0 | hbd_pos
    · rw [show b + d = 0 by linarith, zero_div, Real.arctan_zero, sub_zero,
        Complex.ofReal_zero, zero_mul, add_zero]
      rcases lt_or_gt_of_ne hΔ with hlt | hgt
      · rw [ite_eq_right hlt.not_gt, Complex.arg_ofReal_of_neg hlt]; ring
      · rw [ite_eq_left hgt, Complex.arg_ofReal_of_nonneg hgt.le]; ring
    · rw [arg_ofReal_add_ofReal_mul_I hbd_pos]
      have harc : (if 0 < Δ then Real.pi / 2 else -(Real.pi / 2)) - Real.arctan ((b + d) / Δ) =
          Real.arctan (Δ / (b + d)) := by
        have hpos_div : (b + d) / Δ = (Δ / (b + d))⁻¹ := by rw [inv_div]
        rcases lt_or_gt_of_ne hΔ with hlt | hgt
        · rw [ite_eq_right hlt.not_gt, hpos_div,
            Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hlt hbd_pos)]
          ring
        · rw [ite_eq_left hgt, hpos_div,
            Real.arctan_inv_of_pos (div_pos hgt hbd_pos)]
          ring
      rw [harc]; ring

/-- Bulk-bulk Kontsevich wedge integral: for $x, y \in \mathbb{H}$ with
$\mathrm{Re}(x) \neq \mathrm{Re}(y)$,
$$\int_{z \in \mathbb{H}} d\varphi(z, x) \wedge d\varphi(z, y) =
  2\pi\big(\varphi(x, y) - \varphi(y, x) + [x; y]\pi\big).$$ -/
theorem integral_wedgeDensity_bulk {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (hxy : x.re ≠ y.re) :
    ∫ z in upperHalfPlaneSet, wedgeDensity x y z =
      2 * Real.pi * (harmonicAngle x y - harmonicAngle y x + reSign x y * Real.pi) := by
  rw [integral_wedgeDensity hx.le hy.le (Or.inl hx), harmonicAngle_sub_swap_add_reSign hx hy hxy]

/-- Normalized bulk-bulk Kontsevich wedge integral:
$$\frac{1}{(2\pi)^2} \int_{z \in \mathbb{H}} d\varphi(z, x) \wedge d\varphi(z, y) =
  \frac{1}{2\pi}\big(\varphi(x, y) - \varphi(y, x)\big) + \frac{1}{2}[x; y].$$ -/
theorem integral_wedgeDensity_bulk_normalized {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im)
    (hxy : x.re ≠ y.re) :
    (1 / (2 * Real.pi) ^ 2) * ∫ z in upperHalfPlaneSet, wedgeDensity x y z =
      (harmonicAngle x y - harmonicAngle y x) / (2 * Real.pi) + reSign x y / 2 := by
  rw [integral_wedgeDensity_bulk hx hy hxy]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- On the measure-zero diagonal $\mathrm{Re}(x) = \mathrm{Re}(y)$ ($x, y \in \mathbb{H}$), the
wedge integral vanishes. -/
theorem integral_wedgeDensity_bulk_re_eq {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im)
    (hxy : x.re = y.re) :
    ∫ z in upperHalfPlaneSet, wedgeDensity x y z = 0 := by
  rw [integral_wedgeDensity hx.le hy.le (Or.inl hx)]
  have hdiff : y - starRingEnd ℂ x = ((0 : ℝ) : ℂ) + ((y.im + x.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hxy]
  rw [hdiff, arg_ofReal_add_ofReal_mul_I (add_pos hy hx), zero_div, Real.arctan_zero, sub_zero]
  ring

/-- Bulk-boundary Kontsevich wedge integral: for $x \in \mathbb{H}$ and $q \in \mathbb{R}$ with
$\mathrm{Re}(x) \neq q$,
$$\int_{z \in \mathbb{H}} d\varphi(z, x) \wedge d\varphi(z, q) =
  2\pi\big(\varphi(x, q) - \varphi_\partial(q, x) + [x; q]\pi\big).$$ -/
theorem integral_wedgeDensity_boundary {x : ℂ} (hx : 0 < x.im) {q : ℝ} (hxq : x.re ≠ q) :
    ∫ z in upperHalfPlaneSet, wedgeDensity x q z =
      2 * Real.pi * (harmonicAngle x q - boundaryHarmonicAngle q x + reSign x q * Real.pi) := by
  rw [integral_wedgeDensity hx.le (by simp) (Or.inl hx),
    harmonicAngle_sub_boundary_add_reSign hx hxq]

/-- Step-indicator form of the bulk-boundary Kontsevich wedge integral:
$$\int_{z \in \mathbb{H}} d\varphi(z, x) \wedge d\varphi(z, q) =
  2\pi\big(\varphi(x, q) - \varphi_\partial(q, x) - \pi + 2\pi(x; q)\big).$$ -/
theorem integral_wedgeDensity_boundary_reStep {x : ℂ} (hx : 0 < x.im) {q : ℝ} (hxq : x.re ≠ q) :
    ∫ z in upperHalfPlaneSet, wedgeDensity x q z =
      2 * Real.pi *
        (harmonicAngle x q - boundaryHarmonicAngle q x - Real.pi + 2 * Real.pi * reStep x q) := by
  rw [integral_wedgeDensity_boundary hx hxq, reSign_eq_two_mul_reStep_sub_one hxq]
  ring_nf

/-- Normalized bulk-boundary Kontsevich wedge integral:
$$\frac{1}{(2\pi)^2} \int_{z \in \mathbb{H}} d\varphi(z, x) \wedge d\varphi(z, q) =
  \frac{1}{2\pi}\big(\varphi(x, q) - \varphi_\partial(q, x)\big) + \frac{1}{2}[x; q].$$ -/
theorem integral_wedgeDensity_boundary_normalized {x : ℂ} (hx : 0 < x.im) {q : ℝ}
    (hxq : x.re ≠ q) :
    (1 / (2 * Real.pi) ^ 2) * ∫ z in upperHalfPlaneSet, wedgeDensity x q z =
      (harmonicAngle x q - boundaryHarmonicAngle q x) / (2 * Real.pi) + reSign x q / 2 := by
  rw [integral_wedgeDensity_boundary hx hxq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Boundary limit $y \to q \in \mathbb{R}$ recovering the bulk-boundary wedge integral from the
bulk-bulk wedge integral. -/
theorem tendsto_integral_wedgeDensity_boundary {x : ℂ} (hx : 0 < x.im) (q : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ z in upperHalfPlaneSet, wedgeDensity x (q + ε * Complex.I) z)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ z in upperHalfPlaneSet, wedgeDensity x q z)) := by
  have htarget :
      Tendsto (fun ε : ℝ ↦ (q : ℂ) + ε * Complex.I - starRingEnd ℂ x) (𝓝[Set.Ioi 0] 0)
        (𝓝 ((q : ℂ) - starRingEnd ℂ x)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (q : ℂ) + ε * Complex.I) (𝓝[Set.Ioi 0] 0) (𝓝 (q : ℂ)) := by
      simpa using (tendsto_const_nhds.add
        (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul
          tendsto_const_nhds))
    exact h0.sub tendsto_const_nhds
  have hslit : (q : ℂ) - starRingEnd ℂ x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hx.ne'))
  have hlim :
      Tendsto (fun ε : ℝ ↦ 2 * Real.pi *
          (Real.pi - 2 * Complex.arg ((q : ℂ) + ε * Complex.I - starRingEnd ℂ x)))
        (𝓝[Set.Ioi 0] 0)
        (𝓝 (2 * Real.pi * (Real.pi - 2 * Complex.arg ((q : ℂ) - starRingEnd ℂ x)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul ((Complex.continuousAt_arg hslit).tendsto.comp htarget)))
  rw [integral_wedgeDensity hx.le (by simp) (Or.inl hx)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_wedgeDensity hx.le (by simpa using hε.le) (Or.inl hx)).symm

/-- Boundary-boundary Kontsevich wedge integral: for $p < q$ in $\mathbb{R}$,
$$\int_{z \in \mathbb{H}} d\varphi(z, p) \wedge d\varphi(z, q) = 2\pi^2.$$ -/
theorem integral_wedgeDensity_real {p q : ℝ} (hpq : p < q) :
    ∫ z in upperHalfPlaneSet, wedgeDensity p q z = 2 * Real.pi ^ 2 := by
  have hne : (p : ℂ) ≠ (q : ℂ) := by exact_mod_cast hpq.ne
  rw [integral_wedgeDensity (by simp) (by simp) (Or.inr (Or.inr hne)),
    show (q : ℂ) - starRingEnd ℂ (p : ℂ) = ((q - p : ℝ) : ℂ) by simp,
    Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr hpq.le), mul_zero, sub_zero]
  ring

/-- Normalized boundary-boundary Kontsevich wedge integral:
$$\frac{1}{(2\pi)^2} \int_{z \in \mathbb{H}} d\varphi(z, p) \wedge d\varphi(z, q) =
  \frac{1}{2}.$$ -/
theorem integral_wedgeDensity_real_normalized {p q : ℝ} (hpq : p < q) :
    (1 / (2 * Real.pi) ^ 2) * ∫ z in upperHalfPlaneSet, wedgeDensity p q z = 1 / 2 := by
  rw [integral_wedgeDensity_real hpq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Boundary limit $(x, y) \to (p, q)$ ($p < q$ in $\mathbb{R}$) recovering the $1/2$ boundary wedge
weight from bulk-bulk wedge integrals. -/
theorem tendsto_integral_wedgeDensity_real {p q : ℝ} (hpq : p < q) :
    Tendsto (fun ε : ℝ ↦ (1 / (2 * Real.pi) ^ 2) *
        ∫ z in upperHalfPlaneSet, wedgeDensity (p + ε * Complex.I) (q + ε * Complex.I) z)
      (𝓝[Set.Ioi 0] 0) (𝓝 (1 / 2)) := by
  have htarget :
      Tendsto (fun ε : ℝ ↦ ((q : ℂ) + ε * Complex.I) - starRingEnd ℂ ((p : ℂ) + ε * Complex.I))
        (𝓝[Set.Ioi 0] 0) (𝓝 ((q - p : ℝ) : ℂ)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ((q - p : ℝ) : ℂ) + (2 : ℂ) * (ε : ℂ) * Complex.I)
        (𝓝[Set.Ioi 0] 0) (𝓝 ((q - p : ℝ) : ℂ)) := by
      simpa using tendsto_const_nhds.add
        (((tendsto_const_nhds (x := (2 : ℂ))).mul
          ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)).mul
            tendsto_const_nhds)
    refine h0.congr fun ε ↦ ?_
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
    ring
  have hslit : ((q - p : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hpq))
  have hlim :
      Tendsto (fun ε : ℝ ↦ (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (Real.pi -
          2 * Complex.arg (((q : ℂ) + ε * Complex.I) - starRingEnd ℂ ((p : ℂ) + ε * Complex.I)))))
        (𝓝[Set.Ioi 0] 0)
        (𝓝 ((1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (Real.pi -
          2 * Complex.arg ((q - p : ℝ) : ℂ))))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul ((Complex.continuousAt_arg hslit).tendsto.comp htarget))))
  have hval : (1 / (2 * Real.pi) ^ 2) *
      (2 * Real.pi * (Real.pi - 2 * Complex.arg ((q - p : ℝ) : ℂ))) = 1 / 2 := by
    rw [Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr hpq.le), mul_zero, sub_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_wedgeDensity (by simpa using hε.le) (by simpa using hε.le)
    (Or.inl (by simpa using hε))]

end KontsevichWeights
