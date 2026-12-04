module

public import PaperLib.Geometry.Convex.LpProjectionBody.Basic
public import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
public import PaperLib.Geometry.Convex.LpProjectionBody.Polytope
public import PaperLib.Probability.Distributions.GaussianMixture.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Probabilistic Formula for $L_p$-Projection Bodies of $\ell_q^n$-Balls

This module establishes the Barthe--Naor / Lutwak--Yang--Zhang probabilistic representation for the
support functions of the $L_p$-projection bodies $\Pi_p B_q^n$ ($1 \le p < \infty$,
$1 < q < \infty$, $n \ge 1$), expressed via the canonical symmetric generalized-Gamma law
`ProbabilityTheory.symGenGammaLaw` (`PaperLib.Probability.Distributions.GaussianMixture.Basic`),
together with the normalized ratio formula and $p = 2$ isotropy:

- **Normalizing constant**: `ConvexBody.lpProjectionNormConst`, the normalizing integral
  $Z_q = \frac{2 (q - 1)}{q} \Gamma(1 / q)$ of the unnormalized Barthe--Naor projection density.
- **Probabilistic representation of $h_{\Pi_p B_q^n}^p$**:
  - `ConvexBody.lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw`: explicit constant
    $C_{p, q, n} > 0$ (expressed in terms of $\Gamma$) such that for all $a \in \mathbb{R}^n$,
    $$h_{\Pi_p B_q^n}^p(a)
      = C_{p, q, n} \int_{\mathbb{R}^n} \left|\sum_{i = 1}^n a_i x_i\right|^p
        \mathrm{d}\mu_q^{\otimes n}(x).$$
  - `ConvexBody.exists_pos_lpProjectionSupport_rpow_lpUnitBall_eq`: general version valid for *any*
    measure $\mu$ on $\mathbb{R}$ with Lebesgue density proportional to
    $|t|^{(2 - q)/(q - 1)} \exp(-|t|^{q/(q - 1)})$ with a positive proportionality factor $c > 0$.
  - `ConvexBody.lpProjectionSupport_rpow_lpUnitBall_div_basis`: normalized moment ratio
    $$\frac{h_{\Pi_p B_q^n}^p(a)}{h_{\Pi_p B_q^n}^p(e_j)}
      = \frac{\mathbb{E}\left|\sum_{i = 1}^n a_i X_i\right|^p}{\mathbb{E}|X_1|^p}.$$
- **$p = 2$ isotropy**: `ConvexBody.lpProjectionSupport_two_lpUnitBall_div_eq_one`,
  `ConvexBody.lpProjectionSupport_two_linfUnitBall_div_eq_one`, and
  `ConvexBody.lpProjectionSupport_two_l1UnitBall_div_eq_one`, proving
  $h_{\Pi_2 B_q^n}(a) / h_{\Pi_2 B_q^n}(e_j) = 1$ for every unit vector $a \in \mathbb{S}^{n - 1}$
  across the entire range $1 \le q \le \infty$.

## Main declarations

- `ConvexBody.lpProjectionNormConst`, `ConvexBody.lpProjectionNormConst_eq`,
  `ConvexBody.lpProjectionNormConst_pos`
- `ConvexBody.lpProjectionFactor`, `ConvexBody.lpProjectionFactor_pos`,
  `ConvexBody.integrable_abs_sum_rpow_pi_symGenGammaLaw`
- `ConvexBody.lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw`,
  `ConvexBody.exists_pos_lpProjectionSupport_rpow_lpUnitBall_eq`,
  `ConvexBody.lpProjectionSupport_rpow_lpUnitBall_div_basis`
- `ConvexBody.integral_sq_sum_pi_symGenGammaLaw`,
  `ConvexBody.lpProjectionSupport_two_lpUnitBall_div_eq_one`,
  `ConvexBody.lpProjectionSupport_two_linfUnitBall_div_eq_one`,
  `ConvexBody.lpProjectionSupport_two_l1UnitBall_div_eq_one`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Pointwise symmDiff Topology

namespace ConvexBody

/-! ### Normalizing constant for the 1D $\ell_q$-ball projection law -/

section LpProjectionLaw

/-- The normalizing integral
$$Z_q = \int_{\mathbb{R}} |t|^{\frac{2 - q}{q - 1}} \exp\!\left(-|t|^{\frac{q}{q - 1}}\right)
  \mathrm{d}t = \frac{2 (q - 1)}{q} \, \Gamma\!\left(\frac{1}{q}\right)$$
for the 1D Barthe--Naor projection density ($q > 1$). -/
def lpProjectionNormConst (q : ℝ) : ℝ :=
  ∫ t : ℝ, |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1)))

/-- Explicit unfolding of `ConvexBody.lpProjectionNormConst`. -/
theorem lpProjectionNormConst_def (q : ℝ) :
    lpProjectionNormConst q =
      ∫ t : ℝ, |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1))) := by
  rfl

/-- Explicit Gamma-function formula for `ConvexBody.lpProjectionNormConst` when $q > 1$. -/
theorem lpProjectionNormConst_eq {q : ℝ} (hq : 1 < q) :
    lpProjectionNormConst q = 2 * (q - 1) / q * Real.Gamma (1 / q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr : 0 < q / (q - 1) := div_pos hq0 hq1
  have ha : -1 < (2 - q) / (q - 1) := by
    rw [lt_div_iff₀ hq1]
    linarith
  rw [lpProjectionNormConst_def, TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow hr ha]
  have hexp : ((2 - q) / (q - 1) + 1) / (q / (q - 1)) = 1 / q := by
    field_simp [hq1.ne', hq0.ne']
    ring
  rw [hexp]
  field_simp [hq1.ne', hq0.ne']

/-- Positivity of `ConvexBody.lpProjectionNormConst` for $q > 1$. -/
theorem lpProjectionNormConst_pos {q : ℝ} (hq : 1 < q) : 0 < lpProjectionNormConst q := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [lpProjectionNormConst_eq hq]
  exact mul_pos (div_pos (mul_pos two_pos hq1) hq0) (Real.Gamma_pos_of_pos (one_div_pos.mpr hq0))

private lemma measurable_lpProjectionDensity (q : ℝ) :
    Measurable fun t : ℝ ↦
      ENNReal.ofReal ((lpProjectionNormConst q)⁻¹ *
        |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1)))) := by
  refine Measurable.ennreal_ofReal ?_
  exact ((measurable_const.mul (continuous_abs.measurable.pow_const _)).mul
    (Real.measurable_exp.comp (continuous_abs.measurable.pow_const _).neg))

private lemma symGenGammaLaw_eq_withDensity_normConst {q : ℝ} (hq : 1 < q) :
    ProbabilityTheory.symGenGammaLaw q =
      volume.withDensity fun t ↦
        ENNReal.ofReal ((lpProjectionNormConst q)⁻¹ *
          |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1)))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hG : Real.Gamma (1 / q) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hq0)).ne'
  rw [ProbabilityTheory.symGenGammaLaw_def]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht
  rw [ProbabilityTheory.symGenGammaPDFReal_def, ite_eq_left ⟨hq, ht⟩, lpProjectionNormConst_eq hq]
  congr 1
  field_simp [hq0.ne', hq1.ne', hG]

end LpProjectionLaw

/-! ### Coarea, 1D transport, probabilistic representation, and $p = 2$ isotropy -/

section ProbabilisticFormula

/-- One-dimensional monotone change of variables
$y \mapsto |y|^{q - 1} \mathrm{sign}(y)$, pushing forward the exponential-power weight
$e^{-|y|^q} \mathrm{d}y$ to $\frac{Z_q}{q - 1} \, \mu_q$: for every measurable
$g : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$ and $q > 1$,
$$\int_{\mathbb{R}} g(|y|^{q - 1} \mathrm{sign}(y)) \, e^{-|y|^q} \, \mathrm{d}y
  = \frac{Z_q}{q - 1} \int_{\mathbb{R}} g(t) \, \mathrm{d}\mu_q(t).$$ -/
private lemma lintegral_comp_abs_rpow_sign_exp {q : ℝ} (hq : 1 < q) (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y| ^ q)) *
        g (|y| ^ (q - 1) * Real.sign y)) =
      ENNReal.ofReal (lpProjectionNormConst q / (q - 1)) *
        ∫⁻ t : ℝ, g t ∂(ProbabilityTheory.symGenGammaLaw q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hZ := lpProjectionNormConst_pos hq
  let ψ : ℝ → ℝ := fun y ↦ |y| ^ (q - 1) * Real.sign y
  let w : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (|t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1))))
  -- Positive half-line change of variables `t ↦ t ^ ((q - 1)⁻¹)` on `Ioi 0`:
  let φ : ℝ → ℝ := fun t ↦ t ^ ((q - 1)⁻¹)
  let φ' : ℝ → ℝ := fun t ↦ (q - 1)⁻¹ * t ^ ((q - 1)⁻¹ - 1)
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioi (0 : ℝ)) := fun a ha b _ hab ↦
    Real.rpow_le_rpow ha.le hab (inv_nonneg.mpr hq1.le)
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, hy⟩ ↦ hy ▸ Real.rpow_pos_of_pos ht _, fun hy ↦ ⟨y ^ (q - 1),
      Real.rpow_pos_of_pos hy _, ?_⟩⟩
    dsimp only [φ]
    rw [← Real.rpow_mul hy.le, mul_inv_cancel₀ hq1.ne', Real.rpow_one]
  have hpos_half : ∀ u : ℝ → ℝ≥0∞,
      (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-|y| ^ q)) * u (ψ y)) =
        ENNReal.ofReal ((q - 1)⁻¹) * ∫⁻ t in Ioi (0 : ℝ), w t * u t := fun u ↦ by
    have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
      hφ_deriv hφ_mono (fun y ↦ ENNReal.ofReal (Real.exp (-|y| ^ q)) * u (ψ y))
    rw [hφ_img] at hcov
    rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hφ_pos : 0 < φ t := Real.rpow_pos_of_pos ht _
    have hψ_φ : ψ (φ t) = t := by
      dsimp only [ψ, φ]
      rw [abs_of_pos hφ_pos, Real.sign_of_pos hφ_pos, mul_one, ← Real.rpow_mul ht.le,
        inv_mul_cancel₀ hq1.ne', Real.rpow_one]
    have hφ_q : |φ t| ^ q = t ^ (q / (q - 1)) := by
      dsimp only [φ]
      rw [abs_of_pos hφ_pos, ← Real.rpow_mul ht.le, inv_mul_eq_div]
    have hexp_t : (q - 1)⁻¹ - 1 = (2 - q) / (q - 1) := by
      field_simp [hq1.ne']; ring
    rw [hψ_φ, hφ_q]
    dsimp only [φ', w]
    rw [abs_of_pos ht, hexp_t, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hq1.le) (Real.rpow_nonneg ht.le _)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hq1.le)]
    congr 2
    ring
  have huniv : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
    ext y; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    exact lt_trichotomy y 0
  have hdisj1 : Disjoint (Iio (0 : ℝ)) ({0} ∪ Ioi 0) :=
    Set.disjoint_left.mpr fun y hy h ↦ by
      rcases h with rfl | hp
      · exact lt_irrefl 0 (mem_Iio.mp hy)
      · exact lt_asymm (mem_Iio.mp hy) (mem_Ioi.mp hp)
  have hdisj2 : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioi 0) :=
    Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl 0 h
  have hneg_half :
      (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-|y| ^ q)) * g (ψ y)) =
        ENNReal.ofReal ((q - 1)⁻¹) * ∫⁻ t in Iio (0 : ℝ), w t * g t := by
    have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext y; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ by linarith, fun hy ↦ ⟨-y, neg_pos.mpr hy, neg_neg y⟩⟩
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x _ ↦ hasDerivWithinAt_neg x (Ioi 0)) neg_injective.injOn
      (fun y ↦ ENNReal.ofReal (Real.exp (-|y| ^ q)) * g (ψ y))
    have h2 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x _ ↦ hasDerivWithinAt_neg x (Ioi 0)) neg_injective.injOn
      (fun t ↦ w t * g t)
    rw [himg] at h1 h2
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h1 h2
    have hψ_neg : ∀ x : ℝ, ψ (-x) = -ψ x := fun x ↦ by
      simp only [ψ, abs_neg, Real.sign_neg, mul_neg]
    have hw_neg : ∀ x : ℝ, w (-x) = w x := fun x ↦ by
      change ENNReal.ofReal (|-x| ^ ((2 - q) / (q - 1)) * Real.exp (-|-x| ^ (q / (q - 1)))) = _
      rw [abs_neg]
    simp_rw [hψ_neg] at h1
    simp_rw [hw_neg] at h2
    rw [h1, hpos_half (fun t ↦ g (-t)), h2]
  have hzero_lhs : (∫⁻ y in ({(0 : ℝ)} : Set ℝ),
      ENNReal.ofReal (Real.exp (-|y| ^ q)) * g (ψ y)) = 0 :=
    setLIntegral_measure_zero _ _ (measure_singleton 0)
  have hzero_rhs : (∫⁻ t in ({(0 : ℝ)} : Set ℝ), w t * g t) = 0 :=
    setLIntegral_measure_zero _ _ (measure_singleton 0)
  have hlhs : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y| ^ q)) * g (ψ y)) =
      ENNReal.ofReal ((q - 1)⁻¹) * ∫⁻ t : ℝ, w t * g t := by
    rw [← setLIntegral_univ, ← setLIntegral_univ (f := fun t ↦ w t * g t), huniv,
      lintegral_union (measurableSet_singleton 0 |>.union measurableSet_Ioi) hdisj1,
      lintegral_union measurableSet_Ioi hdisj2,
      lintegral_union (measurableSet_singleton 0 |>.union measurableSet_Ioi) hdisj1,
      lintegral_union measurableSet_Ioi hdisj2,
      hzero_lhs, hzero_rhs, zero_add, zero_add, hneg_half, hpos_half g, ← mul_add]
  rw [hlhs, symGenGammaLaw_eq_withDensity_normConst hq,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_lpProjectionDensity q) hg]
  simp only [Pi.mul_apply]
  have hfactor : ∀ t : ℝ, w t * g t =
      ENNReal.ofReal (lpProjectionNormConst q) *
        (ENNReal.ofReal ((lpProjectionNormConst q)⁻¹ * |t| ^ ((2 - q) / (q - 1)) *
          Real.exp (-|t| ^ (q / (q - 1)))) * g t) := fun t ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hZ.le]
    congr 2
    dsimp only [w]
    congr 1
    field_simp [hZ.ne']
  simp_rw [hfactor]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hq1.le), inv_mul_eq_div]

/-- Coordinatewise $n$-dimensional change of variables pushing forward
$\exp(-\Phi(y)) \, \mathrm{d}y$ to $(Z_q / (q - 1))^n \, \mu_q^{\otimes n}$. -/
private lemma lintegral_pi_comp_abs_rpow_sign_exp (n : ℕ) {q : ℝ} (hq : 1 < q)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : Fin n → ℝ, (∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q))) *
        F (fun i ↦ |y i| ^ (q - 1) * Real.sign (y i))) =
      ENNReal.ofReal ((lpProjectionNormConst q / (q - 1)) ^ n) *
        ∫⁻ x : Fin n → ℝ, F x ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hZ := lpProjectionNormConst_pos hq
  have : IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q) :=
    ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw hq
  let ψ : ℝ → ℝ := fun s ↦ |s| ^ (q - 1) * Real.sign s
  have hψ_meas : Measurable ψ := by
    have hcont : Continuous fun s : ℝ ↦ q * |s| ^ (q - 1) * Real.sign s :=
      continuous_abs_rpow_sub_one_sign hq
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have heq : ψ = fun s ↦ q⁻¹ * (q * |s| ^ (q - 1) * Real.sign s) := by
      ext s; dsimp only [ψ]; field_simp [hq0]
    rw [heq]
    exact (continuous_const.mul hcont).measurable
  let ν : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (Real.exp (-|s| ^ q))
  have hν_meas : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-|s| ^ q)) :=
    Measurable.ennreal_ofReal (Real.measurable_exp.comp (continuous_abs.measurable.pow_const q).neg)
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable fun s : ℝ ↦ |s| ^ (0 : ℝ) * Real.exp (-|s| ^ q) :=
      (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (zero_lt_one.trans hq)).mpr
        neg_one_lt_zero
    simp only [Real.rpow_zero, one_mul] at hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hmap_1d : ν.map ψ =
      ENNReal.ofReal (lpProjectionNormConst q / (q - 1)) • ProbabilityTheory.symGenGammaLaw q := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hψ_meas hs, smul_apply, smul_eq_mul,
      withDensity_apply _ (hs.preimage hψ_meas), ← lintegral_indicator (hs.preimage hψ_meas),
      ← lintegral_indicator_one hs]
    have h1 := lintegral_comp_abs_rpow_sign_exp hq (s.indicator 1) (measurable_one.indicator hs)
    convert h1 using 1
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : ψ y ∈ s <;> simp [hy, ψ]
  have hsmul_fin : IsFiniteMeasure
      (ENNReal.ofReal (lpProjectionNormConst q / (q - 1)) • ProbabilityTheory.symGenGammaLaw q) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ ψ (y i)
  have hΨ_meas : Measurable Ψ :=
    Measurable.of_eval fun i ↦ hψ_meas.comp (measurable_pi_apply i)
  have hpi_map : (Measure.pi fun _ : Fin n ↦ ν).map Ψ =
      Measure.pi fun _ : Fin n ↦ (ν.map ψ) := by
    have : IsFiniteMeasure (ν.map ψ) := hmap_1d ▸ hsmul_fin
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hΨ_meas (MeasurableSet.univ_pi hs)]
    have hpre : Ψ ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ ψ ⁻¹' s i := by
      ext y; simp [Ψ]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hψ_meas (hs i)).symm
  have hpi_smul : (Measure.pi fun _ : Fin n ↦
      (ENNReal.ofReal (lpProjectionNormConst q / (q - 1)) • ProbabilityTheory.symGenGammaLaw q)) =
      ENNReal.ofReal ((lpProjectionNormConst q / (q - 1)) ^ n) •
        Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (div_nonneg hZ.le hq1.le)]
  have hpi_dens : (Measure.pi fun _ : Fin n ↦ ν) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        fun y ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q)) :=
    TauCeti.pi_withDensity (fun _ ↦ volume) (fun _ ↦ hν_meas)
  have hlhs : (∫⁻ y : Fin n → ℝ, (∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q))) *
        F (Ψ y)) = ∫⁻ x : Fin n → ℝ, F x ∂((Measure.pi fun _ : Fin n ↦ ν).map Ψ) := by
    rw [lintegral_map hF hΨ_meas, hpi_dens, ← volume_pi]
    have hwd := lintegral_withDensity_eq_lintegral_mul
      (volume : Measure (Fin n → ℝ))
      (f := fun y : Fin n → ℝ ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q)))
      (Finset.measurable_prod _ fun i _ ↦ hν_meas.comp (measurable_pi_apply i))
      (hF.comp hΨ_meas)
    exact hwd.symm
  rw [hlhs, hpi_map]
  simp_rw [hmap_1d]
  rw [hpi_smul, lintegral_smul_measure, smul_eq_mul]

/-- Integrability of $|\sum_i a_i x_i|^p$ under `Measure.pi (fun _ ↦ symGenGammaLaw q)` for all
$q > 1$ and $p \ge 0$. -/
theorem integrable_abs_sum_rpow_pi_symGenGammaLaw (n : ℕ) {q : ℝ} (hq : 1 < q) {p : ℝ}
    (hp : 0 ≤ p) (a : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ |∑ i : Fin n, a i * x i| ^ p)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) := by
  have : IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q) :=
    ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp' : -(1 / (q - 1)) < p := by linarith [one_div_pos.mpr hq1]
  have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ |∑ i : Fin n, a i * x i| ^ p)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) := by
    have hcont : Continuous fun x : Fin n → ℝ ↦ |∑ i : Fin n, a i * x i| ^ p := by
      fun_prop (disch := positivity)
    exact hcont.aestronglyMeasurable
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [Real.rpow_zero]
  · let B : (Fin n → ℝ) → ℝ := fun x ↦
      ((n : ℝ) ^ p) * ∑ i : Fin n, |a i| ^ p * |x i| ^ p
    have hB_int : Integrable B (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
      have hi : Integrable (fun x : Fin n → ℝ ↦ |x i| ^ p)
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)
          i).integrable_comp_of_integrable
          (ProbabilityTheory.integrable_rpow_abs_symGenGammaLaw hq hp')
      exact hi.const_mul (|a i| ^ p)
    refine hB_int.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hn0 : n = 0
    · subst hn0; simp [B, Real.zero_rpow hp_pos.ne']
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn0)
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin n ↦ |a i * x i|)
      have hsum_le : |∑ i : Fin n, a i * x i| ≤ (n : ℝ) * |a j * x j| := by
        calc |∑ i : Fin n, a i * x i|
            ≤ ∑ i : Fin n, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, |a j * x j| := Finset.sum_le_sum fun i _ ↦ by
              rw [← hj]; exact Finset.le_sup' (fun k : Fin n ↦ |a k * x k|) (Finset.mem_univ i)
          _ = (n : ℝ) * |a j * x j| := by simp
      calc |∑ i : Fin n, a i * x i| ^ p
          ≤ ((n : ℝ) * |a j * x j|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hsum_le hp
        _ = ((n : ℝ) ^ p) * (|a j| ^ p * |x j| ^ p) := by
            rw [abs_mul,
              Real.mul_rpow (Nat.cast_nonneg n) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
              Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        _ ≤ B x := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) p)
            exact Finset.single_le_sum
              (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _))
              (Finset.mem_univ j)

/-- Evaluation of the radial coarea integral
$\int_0^1 (-\log t)^\beta \, \mathrm{d}t = \Gamma(\beta + 1)$ for $\beta \ge 0$. -/
private lemma lintegral_Ioo_neg_log_rpow {β : ℝ} (hβ : 0 ≤ β) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ β)) =
      ENNReal.ofReal (Real.Gamma (β + 1)) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let φ' : ℝ → ℝ := fun s ↦ -Real.exp (-s)
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s := fun s _ ↦ by
    have hd : HasDerivAt φ (φ' s) s := by
      have h1 := HasDerivAt.exp (hasDerivAt_neg s)
      simpa only [φ, φ', mul_neg_one] using h1
    exact hd.hasDerivWithinAt
  have hφ_anti : AntitoneOn φ (Ioi (0 : ℝ)) := fun a _ b _ hab ↦
    Real.exp_le_exp.mpr (neg_le_neg hab)
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    refine ⟨fun ⟨s, hs, ht⟩ ↦ ⟨ht ▸ Real.exp_pos _,
      ht ▸ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), ?_⟩⟩
    rw [neg_neg, Real.exp_log ht0]
  have hcov := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
    hφ_deriv hφ_anti (fun t ↦ ENNReal.ofReal ((-Real.log t) ^ β))
  rw [hφ_img] at hcov
  rw [hcov]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (-φ' s) * ENNReal.ofReal ((-Real.log (φ s)) ^ β) =
        ENNReal.ofReal (Real.exp (-s) * s ^ ((β + 1) - 1)) := fun s _ ↦ by
    dsimp only [φ, φ']
    rw [neg_neg, Real.log_exp, neg_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      add_sub_cancel_right]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hs_pos : 0 < β + 1 := by linarith
  have hint := Real.GammaIntegral_convergent hs_pos
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))]
      fun s : ℝ ↦ Real.exp (-s) * s ^ ((β + 1) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← Real.Gamma_eq_integral hs_pos]

/-- Explicit constant
$$C_{p, q, n} = \frac{q \left(Z_q / (q - 1)\right)^n}{2 \,
  \Gamma\!\left(\frac{n - 1 + (p - 1)(q - 1)}{q} + 1\right)} > 0$$
appearing in the canonical probabilistic formula for $h_{\Pi_p B_q^n}^p$. -/
def lpProjectionFactor (n : ℕ) (p q : ℝ) : ℝ :=
  (q * (lpProjectionNormConst q / (q - 1)) ^ n) /
    (2 * Real.Gamma (((n : ℝ) - 1 + (p - 1) * (q - 1)) / q + 1))

/-- Explicit unfolding of `ConvexBody.lpProjectionFactor`. -/
theorem lpProjectionFactor_def (n : ℕ) (p q : ℝ) :
    lpProjectionFactor n p q =
      (q * (lpProjectionNormConst q / (q - 1)) ^ n) /
        (2 * Real.Gamma (((n : ℝ) - 1 + (p - 1) * (q - 1)) / q + 1)) := by
  rfl

/-- Strict positivity of `ConvexBody.lpProjectionFactor` for $n \ge 1$, $p \ge 1$, $q > 1$. -/
theorem lpProjectionFactor_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q) :
    0 < lpProjectionFactor n p q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hZ := lpProjectionNormConst_pos hq
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hβ_nn : 0 ≤ ((n : ℝ) - 1 + (p - 1) * (q - 1)) / q :=
    div_nonneg (add_nonneg (sub_nonneg.mpr hn_cast)
      (mul_nonneg (sub_nonneg.mpr hp) hq1.le)) hq0.le
  rw [lpProjectionFactor_def]
  exact div_pos (mul_pos hq0 (pow_pos (div_pos hZ hq1) n))
    (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith)))

/-- **Explicit probabilistic formula for $h_{\Pi_p B_q^n}^p$**
(`\label{thm:lp-projection-probabilistic}`): for $n \ge 1$, $1 \le p < \infty$,
$1 < q < \infty$, and every vector $a \in \mathbb{R}^n$,
$$h_{\Pi_p B_q^n}^p(a)
  = C_{p, q, n} \int_{\mathbb{R}^n} \left|\sum_{i = 1}^n a_i x_i\right|^p
    \mathrm{d}\mu_q^{\otimes n}(x)$$
where $\mu_q$ is `ProbabilityTheory.symGenGammaLaw q` and $C_{p, q, n} > 0$ is
`ConvexBody.lpProjectionFactor n p q`. -/
theorem lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q) (a : EuclideanSpace ℝ (Fin n)) :
    (lpUnitBall n q hq.le).lpProjectionSupport p a ^ p =
      lpProjectionFactor n p q *
        ∫ x : Fin n → ℝ, |∑ i : Fin n, a i * x i| ^ p
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hZ := lpProjectionNormConst_pos hq
  have : IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q) :=
    ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw hq
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · -- Case `n = 1`: `B_q^1 = [-1, 1] = B_∞^1`
    subst hn1
    have hbody_eq : lpUnitBall 1 q hq.le = linfUnitBall 1 := by
      apply ConvexBody.ext
      ext x
      simp only [coe_lpUnitBall, coe_linfUnitBall, mem_ofPred_eq, Fin.sum_univ_one]
      refine ⟨fun h i ↦ ?_, fun h ↦ Real.rpow_le_one (abs_nonneg _) (h 0) hq0.le⟩
      rw [Subsingleton.elim i 0]
      by_contra hgt
      push Not at hgt
      linarith [Real.one_lt_rpow hgt hq0]
    rw [hbody_eq, lpProjectionSupport_rpow_linfUnitBall 1 hp0 a]
    simp only [Nat.sub_self, pow_zero, one_mul, Fin.sum_univ_one]
    have hint1 : ∫ x : Fin 1 → ℝ, |a 0 * x 0| ^ p
        ∂(Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.symGenGammaLaw q) =
        |a 0| ^ p * ∫ t : ℝ, |t| ^ p ∂(ProbabilityTheory.symGenGammaLaw q) := by
      simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [integral_const_mul]
      congr 1
      have hmp := (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 ↦ ProbabilityTheory.symGenGammaLaw q) 0).map_eq
      conv_rhs => rw [← hmp]
      rw [integral_map (measurable_pi_apply 0).aemeasurable
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)]
    have hp' : -(1 / (q - 1)) < p := by linarith [one_div_pos.mpr hq1]
    rw [hint1, ProbabilityTheory.integral_rpow_abs_symGenGammaLaw hq hp', lpProjectionFactor_def,
      lpProjectionNormConst_eq hq]
    simp only [Nat.cast_one, sub_self, zero_add, pow_one]
    have hexp_eq : (p - 1) * (q - 1) / q + 1 = 1 / q + p * (q - 1) / q := by
      field_simp [hq0.ne']; ring
    have hG1 : Real.Gamma (1 / q) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hq0)).ne'
    have hG2 : Real.Gamma (1 / q + p * (q - 1) / q) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hexp_eq]
    field_simp [hq0.ne', hq1.ne', hG1, hG2]
  · -- Case `n ≥ 2`: apply BV coarea to `u(x) = exp(-Φ(x))`
    have hn_ge2 : 2 ≤ n := hn2
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    let E := EuclideanSpace ℝ (Fin n)
    let K : ConvexBody E := lpUnitBall n q hq.le
    let u : E → ℝ := fun x ↦ Real.exp (-lqPotential n q x)
    let g_u : E → E := fun x ↦ (-u x) • lqGrad n q x
    have hu_fderiv : ∀ x : E, HasFDerivAt u (innerSL ℝ (g_u x)) x := fun x ↦ by
      have hd := HasFDerivAt.exp ((hasFDerivAt_lqPotential hq x).neg)
      convert hd using 1
      ext v
      change ⟪(-u x) • lqGrad n q x, v⟫_ℝ = u x * -⟪lqGrad n q x, v⟫_ℝ
      rw [real_inner_smul_left]
      ring
    have hu_diff : ∀ x ∈ ((⊤ : Opens E) : Set E), DifferentiableAt ℝ u x :=
      fun x _ ↦ (hu_fderiv x).differentiableAt
    have hfderiv_eq : fderiv ℝ u = fun x ↦ innerSL ℝ (g_u x) :=
      funext fun x ↦ (hu_fderiv x).fderiv
    have hgu_cont : Continuous g_u :=
      ((Real.continuous_exp.comp (continuous_lqPotential n hq).neg).neg).smul
        (continuous_lqGrad n hq)
    have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) u
        (fun x ↦ innerSL ℝ (g_u x)) := by
      rw [← hfderiv_eq]
      refine TauCeti.hasWeakFDerivOn_of_differentiableOn ?_ hu_diff
      rw [hfderiv_eq]
      exact ((innerSL ℝ).continuous.comp hgu_cont).locallyIntegrable.locallyIntegrableOn _
    let f_raw : E → ℝ := fun y ↦
      if lqPotential n q y = 0 then 0
      else |⟪a, lqGrad n q y⟫_ℝ| ^ p * (K.innerSupportFun (lqGrad n q y)) ^ (1 - p) *
        (lqPotential n q y) ^ ((p - 1) * (q - 1) / q) * ‖lqGrad n q y‖⁻¹
    have hf_raw_meas : Measurable f_raw := by
      refine Measurable.ite (measurableSet_eq_fun (continuous_lqPotential n hq).measurable
        measurable_const) measurable_const ?_
      have h1 : Measurable fun y : E ↦ |⟪a, lqGrad n q y⟫_ℝ| ^ p :=
        ((continuous_abs.comp
          (continuous_const.inner (continuous_lqGrad n hq))).measurable).pow_const p
      have h2 : Measurable fun y : E ↦ (K.innerSupportFun (lqGrad n q y)) ^ (1 - p) := by
        rw [show (fun y : E ↦ (K.innerSupportFun (lqGrad n q y)) ^ (1 - p)) =
            fun y : E ↦ (q * (lqPotential n q y) ^ ((q - 1) / q)) ^ (1 - p) by
          ext y; rw [innerSupportFun_lqGrad hq]]
        exact (measurable_const.mul
          ((continuous_lqPotential n hq).measurable.pow_const _)).pow_const (1 - p)
      have h3 : Measurable fun y : E ↦ (lqPotential n q y) ^ ((p - 1) * (q - 1) / q) :=
        (continuous_lqPotential n hq).measurable.pow_const _
      have h4 : Measurable fun y : E ↦ ‖lqGrad n q y‖⁻¹ :=
        (continuous_norm.comp (continuous_lqGrad n hq)).measurable.inv
      exact ((h1.mul h2).mul h3).mul h4
    let f_top : (⊤ : Opens E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f_raw x)
    have hf_top_meas : Measurable f_top := hf_raw_meas.comp measurable_subtype_coe |>.ennreal_ofReal
    -- Evaluate LHS of coarea `∫⁻ x, f_top x ∂|Du|`
    have hlhs_coarea : ∫⁻ x : (⊤ : Opens E), f_top x ∂(TauCeti.variationMeasure volume ⊤ u) =
        ENNReal.ofReal (q * ((lpProjectionNormConst q / (q - 1)) ^ n) *
          ∫ z : Fin n → ℝ, |∑ i : Fin n, a i * z i| ^ p
            ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)) := by
      have hw_meas : Measurable (fun x : (⊤ : Opens E) ↦ ‖innerSL ℝ (g_u x)‖ₑ) :=
        (((innerSL ℝ).continuous.comp (hgu_cont.comp continuous_subtype_val)).measurable).eNorm
      rw [hweak.variationMeasure_eq_withDensity,
        lintegral_withDensity_eq_lintegral_mul _ hw_meas hf_top_meas]
      simp only [Pi.mul_apply]
      have hsub := lintegral_subtype_comap (μ := (volume : Measure E))
        (⊤ : Opens E).isOpen.measurableSet
        (fun y : E ↦ ‖innerSL ℝ (g_u y)‖ₑ * ENNReal.ofReal (f_raw y))
      rw [Measure.restrict_eq_self_of_ae_mem (Filter.Eventually.of_forall fun _ ↦ trivial)] at hsub
      have hsub_top : (∫⁻ a : (⊤ : Opens E), ‖innerSL ℝ (g_u a)‖ₑ * f_top a
          ∂Measure.comap Subtype.val volume) =
          ∫⁻ x : E, ‖innerSL ℝ (g_u x)‖ₑ * ENNReal.ofReal (f_raw x) := hsub
      rw [hsub_top]
      have hcongr_E : (fun y : E ↦ ‖innerSL ℝ (g_u y)‖ₑ * ENNReal.ofReal (f_raw y)) =
          fun y : E ↦ (∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q))) *
            ENNReal.ofReal (q * |∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i))| ^ p) := by
        ext y
        have hexp_prod : ∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q)) =
            ENNReal.ofReal (u y) := by
          dsimp only [u]
          rw [lqPotential_def, ← Finset.sum_neg_distrib, Real.exp_sum]
          exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le).symm
        rw [hexp_prod]
        have hgu_norm : ‖g_u y‖ = u y * ‖lqGrad n q y‖ := by
          rw [show g_u y = (-u y) • lqGrad n q y from rfl, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (Real.exp_pos _)]
        have henorm_gu : ‖innerSL ℝ (g_u y)‖ₑ = ENNReal.ofReal (u y * ‖lqGrad n q y‖) := by
          rw [← ofReal_norm, innerSL_apply_norm, hgu_norm]
        rw [henorm_gu]
        by_cases hy0 : lqPotential n q y = 0
        · have hall0 : ∀ i : Fin n, y i = 0 := fun i ↦ by
            have hle := Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (y j)) q)
              (Finset.mem_univ i)
            rw [← lqPotential_def, hy0] at hle
            by_contra hne
            linarith [Real.rpow_pos_of_pos (abs_pos.mpr hne) q]
          have hg0 : lqGrad n q y = 0 := by
            ext i; simp [lqGrad_def, hall0 i, Real.zero_rpow hq1.ne']
          have hsum0 : ∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i)) = 0 := by
            simp [hall0]
          simp [f_raw, hy0, hg0, hsum0, Real.zero_rpow hp0.ne']
        · have hPhi_pos : 0 < lqPotential n q y :=
            lt_of_le_of_ne (by rw [lqPotential_def]; exact
              Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Ne.symm hy0)
          have hgnorm_ne : ‖lqGrad n q y‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (lqGrad_ne_zero_of_lqPotential_pos hq hPhi_pos)
          have hinner_grad : ⟪a, lqGrad n q y⟫_ℝ =
              q * ∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i)) := by
            rw [lqGrad_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [star_trivial]
            ring
          dsimp only [f_raw]
          rw [ite_eq_right hy0, innerSupportFun_lqGrad hq, hinner_grad,
            abs_mul, abs_of_pos hq0,
            Real.mul_rpow hq0.le (abs_nonneg _),
            Real.mul_rpow hq0.le (Real.rpow_nonneg hPhi_pos.le _),
            ← Real.rpow_mul hPhi_pos.le]
          have hPhi_cancel : (lqPotential n q y) ^ ((q - 1) / q * (1 - p)) *
              (lqPotential n q y) ^ ((p - 1) * (q - 1) / q) = 1 := by
            rw [← Real.rpow_add hPhi_pos]
            have hexp0 : (q - 1) / q * (1 - p) + (p - 1) * (q - 1) / q = 0 := by ring
            rw [hexp0, Real.rpow_zero]
          have hq_cancel : q ^ p * q ^ (1 - p) = q := by
            rw [← Real.rpow_add hq0, show p + (1 - p) = 1 by ring, Real.rpow_one]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          calc u y * ‖lqGrad n q y‖ *
                (q ^ p * |∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i))| ^ p *
                  (q ^ (1 - p) * (lqPotential n q y) ^ ((q - 1) / q * (1 - p))) *
                  (lqPotential n q y) ^ ((p - 1) * (q - 1) / q) * ‖lqGrad n q y‖⁻¹)
              = u y * (‖lqGrad n q y‖ * ‖lqGrad n q y‖⁻¹) * (q ^ p * q ^ (1 - p)) *
                  ((lqPotential n q y) ^ ((q - 1) / q * (1 - p)) *
                    (lqPotential n q y) ^ ((p - 1) * (q - 1) / q)) *
                  |∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i))| ^ p := by ring
            _ = u y * (q * |∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i))| ^ p) := by
                rw [mul_inv_cancel₀ hgnorm_ne, hq_cancel, hPhi_cancel]; ring
      rw [hcongr_E]
      have htoLp := (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp
        (f := fun y : E ↦ (∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q))) *
          ENNReal.ofReal (q * |∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i))| ^ p))
        (by
          refine (Finset.measurable_prod _ fun i _ ↦ ?_).mul ?_
          · exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
              (((continuous_abs.comp
                (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous).measurable).pow_const q).neg)
          · refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
            have hterm : ∀ i : Fin n, Measurable fun y : E ↦
                a i * (|y i| ^ (q - 1) * Real.sign (y i)) := fun i ↦ by
              have hc := ((continuous_abs_rpow_sub_one_sign hq).comp
                (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous).measurable
              have heq : (fun y : E ↦ a i * (|y i| ^ (q - 1) * Real.sign (y i))) =
                  fun y : E ↦ (a i * q⁻¹) * (q * |y i| ^ (q - 1) * Real.sign (y i)) := by
                ext y; field_simp [hq0.ne']
              rw [heq]; exact measurable_const.mul hc
            exact (continuous_abs.measurable.comp
              (Finset.measurable_sum _ fun i _ ↦ hterm i)).pow_const p)
      rw [← htoLp]
      have hF_meas : Measurable (fun z : Fin n → ℝ ↦
          ENNReal.ofReal (q * |∑ i : Fin n, a i * z i| ^ p)) := by
        have hcont : Continuous fun z : Fin n → ℝ ↦ q * |∑ i : Fin n, a i * z i| ^ p := by
          fun_prop (disch := positivity)
        exact hcont.measurable.ennreal_ofReal
      have hpi := lintegral_pi_comp_abs_rpow_sign_exp n hq
        (fun z : Fin n → ℝ ↦ ENNReal.ofReal (q * |∑ i : Fin n, a i * z i| ^ p)) hF_meas
      change (∫⁻ y : Fin n → ℝ, (∏ i : Fin n, ENNReal.ofReal (Real.exp (-|y i| ^ q))) *
          ENNReal.ofReal (q * |∑ i : Fin n, a i * (|y i| ^ (q - 1) * Real.sign (y i))| ^ p)) = _
      rw [hpi]
      have hint_pi :=
        (integrable_abs_sum_rpow_pi_symGenGammaLaw n hq hp0.le (fun i ↦ a i)).const_mul q
      have hnn_pi : 0 ≤ᶠ[ae (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)]
          fun z : Fin n → ℝ ↦ q * |∑ i : Fin n, a i * z i| ^ p :=
        ae_of_all _ fun z ↦ mul_nonneg hq0.le (Real.rpow_nonneg (abs_nonneg _) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pi hnn_pi, integral_const_mul,
        ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hZ.le hq1.le) n)]
      congr 1
      ring
    -- Evaluate RHS of coarea `∫⁻ t, ∫⁻ x, f_top x ∂|D 1_{u > t}|`
    have h0K := zero_mem_interior_lpUnitBall n q hq.le
    let J_K : ℝ := 2 * K.lpProjectionSupport p a ^ p
    have hcoarea_eq := TauCeti.lintegral_variationMeasure_eq_lintegral_lintegral
      hweak.locallyIntegrableOn (fun C hC hCΩ ↦ hweak.exists_totalVariationOn_ne_top hC hCΩ)
      hf_top_meas.aemeasurable
    have hout : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 →
        (∫⁻ x : (⊤ : Opens E), f_top x
          ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) = 0 := by
      intro t ht
      rw [mem_Ioo, not_and_or] at ht
      rcases ht with ht0 | ht1
      · push Not at ht0
        have hset : {y : E | t < u y} = univ :=
          eq_univ_of_forall fun y ↦ lt_of_le_of_lt ht0 (Real.exp_pos _)
        have hconst : ({y : E | t < u y}.indicator (1 : E → ℝ)) = fun _ ↦ 1 := by
          rw [hset]; ext y; simp
        have hvar0 : TauCeti.variationMeasure volume (⊤ : Opens E) (fun _ : E ↦ (1 : ℝ)) = 0 := by
          have hw0 : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (fun _ : E ↦ (1 : ℝ))
              (fun _ ↦ (0 : E →L[ℝ] ℝ)) := by
            have hd0 : fderiv ℝ (fun _ : E ↦ (1 : ℝ)) = fun _ ↦ 0 :=
              funext fun x ↦ (hasFDerivAt_const (1 : ℝ) x).fderiv
            rw [← hd0]
            refine TauCeti.hasWeakFDerivOn_of_differentiableOn ?_
              (fun x _ ↦ differentiableAt_const 1)
            rw [hd0]; exact locallyIntegrableOn_const 0
          rw [hw0.variationMeasure_eq_withDensity]
          simp
        rw [hconst, hvar0, lintegral_zero_measure]
      · push Not at ht1
        have hset : {y : E | t < u y} = ∅ := by
          ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          have hle1 : u y ≤ 1 := by
            dsimp only [u]
            rw [lqPotential_def]
            exact Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
          exact hle1.trans ht1
        have hconst : ({y : E | t < u y}.indicator (1 : E → ℝ)) = fun _ ↦ 0 := by
          rw [hset]; ext y; simp
        have hvar0 : TauCeti.variationMeasure volume (⊤ : Opens E) (fun _ : E ↦ (0 : ℝ)) = 0 := by
          have hw0 : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (fun _ : E ↦ (0 : ℝ))
              (fun _ ↦ (0 : E →L[ℝ] ℝ)) := by
            have hd0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 :=
              funext fun x ↦ (hasFDerivAt_const (0 : ℝ) x).fderiv
            rw [← hd0]
            refine TauCeti.hasWeakFDerivOn_of_differentiableOn ?_
              (fun x _ ↦ differentiableAt_const 0)
            rw [hd0]; exact locallyIntegrableOn_const 0
          rw [hw0.variationMeasure_eq_withDensity]
          simp
        rw [hconst, hvar0, lintegral_zero_measure]
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∫⁻ x : (⊤ : Opens E), f_top x
          ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) =
          ENNReal.ofReal ((-Real.log t) ^ (((n : ℝ) - 1 + (p - 1) * (q - 1)) / q)) *
            ENNReal.ofReal J_K := by
      intro t ⟨ht0, ht1⟩
      set s_t : ℝ := -Real.log t
      have hst_pos : 0 < s_t := neg_pos.mpr (Real.log_neg ht0 ht1)
      set r : ℝ := s_t ^ (1 / q)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hst_pos _
      have hr_q : r ^ q = s_t := by
        dsimp only [r]
        rw [← Real.rpow_mul hst_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hPhi_smul : ∀ (c : ℝ) (y : E), 0 ≤ c →
          lqPotential n q (c • y) = c ^ q * lqPotential n q y := fun c y hc ↦ by
        rw [lqPotential_def, lqPotential_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
          Real.mul_rpow hc (abs_nonneg _)]
      have hae_ind : ({y : E | t < u y}.indicator (1 : E → ℝ)) =ᵐ[volume.restrict (⊤ : Opens E)]
          (((r • K : ConvexBody E) : Set E).indicator 1) := by
        rw [Opens.coe_top, Measure.restrict_univ]
        have hsub_open : {y : E | t < u y} = {y : E | lqPotential n q y < s_t} := by
          ext y
          change t < Real.exp (-lqPotential n q y) ↔ lqPotential n q y < -Real.log t
          rw [← Real.log_lt_iff_lt_exp ht0]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        have hsmul_set : ((r • K : ConvexBody E) : Set E) = {y : E | lqPotential n q y ≤ s_t} := by
          have hK_set : (K : Set E) = {z : E | lqPotential n q z ≤ 1} := by
            ext z; change z ∈ lpUnitBall n q hq.le ↔ lqPotential n q z ≤ 1
            rw [mem_lpUnitBall, lqPotential_def]
          rw [ConvexBody.coe_smul, hK_set]
          ext y
          simp only [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', mem_ofPred_eq,
            hPhi_smul r⁻¹ y (inv_nonneg.mpr hr_pos.le), Real.inv_rpow hr_pos.le, hr_q,
            inv_mul_le_iff₀ hst_pos, mul_one]
        have hdiff_sub : ({y : E | t < u y} ∆ ((r • K : ConvexBody E) : Set E)) ⊆
            frontier ((r • K : ConvexBody E) : Set E) := by
          intro y hy
          rw [hsub_open, hsmul_set] at hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [mem_ofPred_eq] at h1 h2
            exact absurd (le_of_lt h1) h2
          · rw [mem_ofPred_eq] at h1 h2
            have heq_s : lqPotential n q y = s_t := le_antisymm h1 (not_lt.mp h2)
            refine ⟨subset_closure (by rwa [hsmul_set, mem_ofPred_eq]), fun hint ↦ ?_⟩
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
            have hy_ne : y ≠ 0 := by
              intro hy0; simp [hy0, lqPotential_def, Real.zero_rpow hq0.ne'] at heq_s
              linarith
            let z : E := (1 + δ / (2 * ‖y‖)) • y
            have hz_ball : z ∈ Metric.ball y δ := by
              have hpos_c : 0 < δ / (2 * ‖y‖) :=
                div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hy_ne))
              have hprod : δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by
                have hy_n0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
                field_simp [hy_n0]
              rw [Metric.mem_ball, dist_eq_norm, show z - y = (δ / (2 * ‖y‖)) • y by
                dsimp only [z]; module, norm_smul, Real.norm_of_nonneg hpos_c.le, hprod]
              linarith
            have hz_mem := hball hz_ball
            rw [hsmul_set, mem_ofPred_eq] at hz_mem
            have hc_gt1 : 1 < 1 + δ / (2 * ‖y‖) := by
              have : 0 < δ / (2 * ‖y‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hy_ne))
              linarith
            have hz_Phi : lqPotential n q z = (1 + δ / (2 * ‖y‖)) ^ q * s_t := by
              change lqPotential n q ((1 + δ / (2 * ‖y‖)) • y) = _
              rw [hPhi_smul _ _ (zero_lt_one.trans hc_gt1).le, heq_s]
            have hgt_s : s_t < lqPotential n q z := by
              rw [hz_Phi]
              exact lt_mul_of_one_lt_left hst_pos (Real.one_lt_rpow hc_gt1 hq0)
            linarith
        have hconv_rK : Convex ℝ ((r • K : ConvexBody E) : Set E) := (r • K : ConvexBody E).convex
        have hnull : volume ({y : E | t < u y} ∆ ((r • K : ConvexBody E) : Set E)) = 0 :=
          measure_mono_null hdiff_sub (hconv_rK.addHaar_frontier volume)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
        by_cases h1 : y ∈ {z : E | t < u z}
        · have h2 : y ∈ ((r • K : ConvexBody E) : Set E) := by
            by_contra hnot; exact hy (Or.inl ⟨h1, hnot⟩)
          rw [indicator_of_mem h1, indicator_of_mem h2]
        · have h2 : y ∉ ((r • K : ConvexBody E) : Set E) := by
            intro hmem; exact hy (Or.inr ⟨hmem, h1⟩)
          rw [indicator_of_notMem h1, indicator_of_notMem h2]
      rw [TauCeti.variationMeasure_congr_ae hae_ind]
      let φ_r : (⊤ : Opens E) → (⊤ : Opens E) := fun x ↦ ⟨r⁻¹ • (x : E), trivial⟩
      let ψ_r : (⊤ : Opens E) → (⊤ : Opens E) := fun x ↦ ⟨r • (x : E), trivial⟩
      have hφ_meas : Measurable φ_r :=
        (Continuous.subtype_mk
          ((continuous_const_smul r⁻¹).comp continuous_subtype_val) _).measurable
      have hψ_meas : Measurable ψ_r :=
        (Continuous.subtype_mk
          ((continuous_const_smul r).comp continuous_subtype_val) _).measurable
      have hmap_int :
          (∫⁻ x : (⊤ : Opens E), f_top x
            ∂TauCeti.variationMeasure volume ⊤ (((r • K : ConvexBody E) : Set E).indicator 1)) =
          ∫⁻ x : (⊤ : Opens E), (f_top ∘ ψ_r) x
            ∂(TauCeti.variationMeasure volume ⊤
              (((r • K : ConvexBody E) : Set E).indicator 1)).map φ_r := by
        rw [lintegral_map (hf_top_meas.comp hψ_meas) hφ_meas]
        refine lintegral_congr fun x ↦ ?_
        change f_top x = f_top ⟨r • (r⁻¹ • (x : E)), trivial⟩
        simp [smul_inv_smul₀ hr_pos.ne']
      rw [hmap_int, K.map_inv_smul_variationMeasure_smul hr_pos, lintegral_smul_measure,
        smul_eq_mul]
      have hae_K : (f_top ∘ ψ_r) =ᵐ[
          TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)]
          fun x : (⊤ : Opens E) ↦ ENNReal.ofReal (r ^ ((p - 1) * (q - 1))) *
            ENNReal.ofReal (|⟪a, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
              (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)) := by
        filter_upwards [TauCeti.ae_mem_reducedBoundary] with x hx
        have hν_eq := outerNormal_lpUnitBall_eq_normalize_lqGrad hn_ge2 hq hx
        have hfront : (x : E) ∈ frontier (K : Set E) := by
          simpa using TauCeti.reducedBoundary_subset_frontier hx
        have hPhi1 : lqPotential n q (x : E) = 1 := lqPotential_eq_one_of_mem_frontier hq hfront
        have hg_ne : lqGrad n q (x : E) ≠ 0 :=
          lqGrad_ne_zero_of_lqPotential_pos hq (by rw [hPhi1]; exact zero_lt_one)
        have hgnorm_pos : 0 < ‖lqGrad n q (x : E)‖ := norm_pos_iff.mpr hg_ne
        have hPhi_rx : lqPotential n q (r • (x : E)) = r ^ q := by
          rw [hPhi_smul r (x : E) hr_pos.le, hPhi1, mul_one]
        have hPhi_rx_ne : lqPotential n q (r • (x : E)) ≠ 0 := by
          rw [hPhi_rx]; exact (Real.rpow_pos_of_pos hr_pos q).ne'
        change ENNReal.ofReal (f_raw (r • (x : E))) = _
        dsimp only [f_raw]
        rw [ite_eq_right hPhi_rx_ne, lqGrad_smul hr_pos, hPhi_rx]
        have hrq1_pos : 0 < r ^ (q - 1) := Real.rpow_pos_of_pos hr_pos (q - 1)
        have hnorm_smul : ‖r ^ (q - 1) • lqGrad n q (x : E)‖⁻¹ =
            (r ^ (q - 1))⁻¹ * ‖lqGrad n q (x : E)‖⁻¹ := by
          rw [norm_smul, Real.norm_of_nonneg hrq1_pos.le, mul_inv]
        have hinner_smul : |⟪a, r ^ (q - 1) • lqGrad n q (x : E)⟫_ℝ| ^ p =
            (r ^ (q - 1)) ^ p * |⟪a, lqGrad n q (x : E)⟫_ℝ| ^ p := by
          rw [real_inner_smul_right, abs_mul, abs_of_pos hrq1_pos,
            Real.mul_rpow hrq1_pos.le (abs_nonneg _)]
        have hsupp_smul : (K.innerSupportFun (r ^ (q - 1) • lqGrad n q (x : E))) ^ (1 - p) =
            (r ^ (q - 1)) ^ (1 - p) * (K.innerSupportFun (lqGrad n q (x : E))) ^ (1 - p) := by
          have hhom : K.innerSupportFun (r ^ (q - 1) • lqGrad n q (x : E)) =
              r ^ (q - 1) * K.innerSupportFun (lqGrad n q (x : E)) := by
            rw [K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual,
              map_smul, K.supportFun_smul_of_nonneg _ hrq1_pos.le]
          have hsupp_nn : 0 ≤ K.innerSupportFun (lqGrad n q (x : E)) := by
            rw [innerSupportFun_lqGrad hq, hPhi1, Real.one_rpow, mul_one]; exact hq0.le
          rw [hhom, Real.mul_rpow hrq1_pos.le hsupp_nn]
        have hpow_r_cancel :
            (r ^ (q - 1)) ^ p * (r ^ (q - 1)) ^ (1 - p) * (r ^ (q - 1))⁻¹ = 1 := by
          rw [← Real.rpow_add hrq1_pos, show p + (1 - p) = 1 by ring, Real.rpow_one,
            mul_inv_cancel₀ hrq1_pos.ne']
        have hpow_rq : (r ^ q) ^ ((p - 1) * (q - 1) / q) = r ^ ((p - 1) * (q - 1)) := by
          rw [← Real.rpow_mul hr_pos.le, mul_div_cancel₀ _ hq0.ne']
        have hnorm_cancel : ‖lqGrad n q (x : E)‖ ^ p * ‖lqGrad n q (x : E)‖ ^ (1 - p) *
            ‖lqGrad n q (x : E)‖⁻¹ = 1 := by
          rw [← Real.rpow_add hgnorm_pos, show p + (1 - p) = 1 by ring, Real.rpow_one,
            mul_inv_cancel₀ hgnorm_pos.ne']
        have hinner_ν : |⟪a, lqGrad n q (x : E)⟫_ℝ| ^ p =
            ‖lqGrad n q (x : E)‖ ^ p *
              |⟪a, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p := by
          rw [hν_eq, real_inner_smul_right, abs_mul,
            abs_of_pos (inv_pos.mpr hgnorm_pos),
            Real.mul_rpow (inv_nonneg.mpr hgnorm_pos.le) (abs_nonneg _),
            Real.inv_rpow hgnorm_pos.le, ← mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hgnorm_pos p).ne', one_mul]
        have hsupp_ν : (K.innerSupportFun (lqGrad n q (x : E))) ^ (1 - p) =
            ‖lqGrad n q (x : E)‖ ^ (1 - p) *
              (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p) := by
          have hhom : K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x) =
              ‖lqGrad n q (x : E)‖⁻¹ * K.innerSupportFun (lqGrad n q (x : E)) := by
            rw [hν_eq, K.innerSupportFun_eq_supportFun_toDual,
              K.innerSupportFun_eq_supportFun_toDual, map_smul,
              K.supportFun_smul_of_nonneg _ (inv_nonneg.mpr hgnorm_pos.le)]
          have hsupp_pos : 0 < K.innerSupportFun (lqGrad n q (x : E)) := by
            rw [innerSupportFun_lqGrad hq, hPhi1, Real.one_rpow, mul_one]; exact hq0
          rw [hhom, Real.mul_rpow (inv_nonneg.mpr hgnorm_pos.le) hsupp_pos.le,
            Real.inv_rpow hgnorm_pos.le, ← mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hgnorm_pos (1 - p)).ne', one_mul]
        rw [hinner_smul, hsupp_smul, hpow_rq, hnorm_smul, hinner_ν, hsupp_ν,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
        congr 1
        calc (r ^ (q - 1)) ^ p *
              (‖lqGrad n q (x : E)‖ ^ p *
                |⟪a, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p) *
              ((r ^ (q - 1)) ^ (1 - p) *
                (‖lqGrad n q (x : E)‖ ^ (1 - p) *
                  (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p))) *
              r ^ ((p - 1) * (q - 1)) *
              ((r ^ (q - 1))⁻¹ * ‖lqGrad n q (x : E)‖⁻¹)
            = ((r ^ (q - 1)) ^ p * (r ^ (q - 1)) ^ (1 - p) * (r ^ (q - 1))⁻¹) *
                (‖lqGrad n q (x : E)‖ ^ p * ‖lqGrad n q (x : E)‖ ^ (1 - p) *
                  ‖lqGrad n q (x : E)‖⁻¹) *
                (r ^ ((p - 1) * (q - 1)) *
                  (|⟪a, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
                    (K.innerSupportFun
                      (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p))) := by
              ring
          _ = r ^ ((p - 1) * (q - 1)) *
                (|⟪a, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫_ℝ| ^ p *
                  (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - p)) := by
              rw [hpow_r_cancel, hnorm_cancel, one_mul, one_mul]
      rw [lintegral_congr_ae hae_K, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        K.lintegral_lpProjectionIntegrand_eq h0K hp0 a, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
      congr 2
      have hfin_n : finrank ℝ E - 1 = n - 1 := by simp [E]
      rw [hfin_n, ← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_add hr_pos]
      dsimp only [r]
      rw [← Real.rpow_mul hst_pos.le]
      congr 1
      field_simp [hq0.ne']
    have hJ_K_nn : 0 ≤ J_K :=
      mul_nonneg two_pos.le (Real.rpow_nonneg (K.lpProjectionSupport_nonneg h0K p a) p)
    have hβ_nn : 0 ≤ ((n : ℝ) - 1 + (p - 1) * (q - 1)) / q := by
      have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      exact div_nonneg (add_nonneg (sub_nonneg.mpr hn_cast)
        (mul_nonneg (sub_nonneg.mpr hp) hq1.le)) hq0.le
    set G := Real.Gamma (((n : ℝ) - 1 + (p - 1) * (q - 1)) / q + 1) with hG_def
    have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by linarith)
    have hrhs_coarea :
        (∫⁻ t : ℝ, ∫⁻ x : (⊤ : Opens E), f_top x
          ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) =
        ENNReal.ofReal (G * J_K) := by
      have hcongr_t : ∀ t : ℝ,
          (∫⁻ x : (⊤ : Opens E), f_top x
            ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) =
            (Ioo (0 : ℝ) 1).indicator
              (fun s ↦ ENNReal.ofReal ((-Real.log s) ^ (((n : ℝ) - 1 + (p - 1) * (q - 1)) / q)) *
                ENNReal.ofReal J_K) t := fun t ↦ by
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem ht, hin t ht]
        · rw [indicator_of_notMem ht, hout t ht]
      rw [lintegral_congr hcongr_t, lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_neg_log_rpow hβ_nn,
        ← hG_def, ← ENNReal.ofReal_mul hG_pos.le]
    have hboth : ENNReal.ofReal (q * ((lpProjectionNormConst q / (q - 1)) ^ n) *
          ∫ z : Fin n → ℝ, |∑ i : Fin n, a i * z i| ^ p
            ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)) =
        ENNReal.ofReal (G * J_K) := by
      rw [← hlhs_coarea, ← hrhs_coarea]
      exact hcoarea_eq
    have hlhs_nn : 0 ≤ q * ((lpProjectionNormConst q / (q - 1)) ^ n) *
        ∫ z : Fin n → ℝ, |∑ i : Fin n, a i * z i| ^ p
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) :=
      mul_nonneg (mul_nonneg hq0.le (pow_nonneg (div_nonneg hZ.le hq1.le) n))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hreal_eq : q * ((lpProjectionNormConst q / (q - 1)) ^ n) *
          (∫ z : Fin n → ℝ, |∑ i : Fin n, a i * z i| ^ p
            ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)) =
        G * (2 * K.lpProjectionSupport p a ^ p) := by
      have := congrArg ENNReal.toReal hboth
      rwa [ENNReal.toReal_ofReal hlhs_nn,
        ENNReal.toReal_ofReal (mul_nonneg hG_pos.le hJ_K_nn)] at this
    rw [lpProjectionFactor_def, ← hG_def]
    have hG_ne : G ≠ 0 := hG_pos.ne'
    field_simp [hG_ne]
    linarith [hreal_eq]

/-- **General proportional-density probabilistic formula for $h_{\Pi_p B_q^n}^p$**
(`\label{thm:lp-projection-probabilistic}`): for $n \ge 1$, $1 \le p < \infty$, $1 < q < \infty$,
and *any* measure $\mu$ on $\mathbb{R}$ with Lebesgue density
$t \mapsto c \, |t|^{(2 - q)/(q - 1)} \exp(-|t|^{q/(q - 1)})$ ($c > 0$), there exists a constant
$C > 0$ (depending only on $n, p, q, c$) such that for every vector $a \in \mathbb{R}^n$,
$$h_{\Pi_p B_q^n}^p(a)
  = C \int_{\mathbb{R}^n} \left|\sum_{i = 1}^n a_i x_i\right|^p \mathrm{d}\mu^{\otimes n}(x).$$ -/
theorem exists_pos_lpProjectionSupport_rpow_lpUnitBall_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q) (μ : Measure ℝ)
    (hμ : ∃ c : ℝ, 0 < c ∧ μ = volume.withDensity fun t ↦
      ENNReal.ofReal (c * |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : EuclideanSpace ℝ (Fin n),
      (lpUnitBall n q hq.le).lpProjectionSupport p a ^ p =
        C * ∫ x : Fin n → ℝ, |∑ i : Fin n, a i * x i| ^ p ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨c, hc, hμ_eq⟩ := hμ
  have hZ := lpProjectionNormConst_pos hq
  have : IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q) :=
    ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw hq
  have hμ_smul : μ =
      ENNReal.ofReal (c * lpProjectionNormConst q) • ProbabilityTheory.symGenGammaLaw q := by
    rw [hμ_eq, symGenGammaLaw_eq_withDensity_normConst hq,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1 with t
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (mul_nonneg hc.le hZ.le)]
    congr 1
    field_simp [hZ.ne']
  have : IsFiniteMeasure
      (ENNReal.ofReal (c * lpProjectionNormConst q) • ProbabilityTheory.symGenGammaLaw q) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hpi_smul : (Measure.pi fun _ : Fin n ↦ μ) =
      ENNReal.ofReal ((c * lpProjectionNormConst q) ^ n) •
        Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q := by
    simp_rw [hμ_smul]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (mul_nonneg hc.le hZ.le)]
  have hscale_pos : 0 < (c * lpProjectionNormConst q) ^ n := pow_pos (mul_pos hc hZ) n
  refine ⟨lpProjectionFactor n p q / (c * lpProjectionNormConst q) ^ n,
    div_pos (lpProjectionFactor_pos hn hp hq) hscale_pos, fun a ↦ ?_⟩
  rw [lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw hn hp hq a, hpi_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hscale_pos.le, smul_eq_mul]
  field_simp [hscale_pos.ne']

/-- **Normalized basis-ratio formula for $h_{\Pi_p B_q^n}^p$**
(`\label{thm:lp-projection-probabilistic}`): for $n \ge 1$, $1 \le p < \infty$, $1 < q < \infty$,
any coordinate index $j \in \{1, \ldots, n\}$, and every vector $a \in \mathbb{R}^n$,
$$\frac{h_{\Pi_p B_q^n}^p(a)}{h_{\Pi_p B_q^n}^p(e_j)}
  = \frac{\int_{\mathbb{R}^n} \left|\sum_{i = 1}^n a_i x_i\right|^p \mathrm{d}\mu_q^{\otimes n}(x)}
      {\int_{\mathbb{R}} |t|^p \, \mathrm{d}\mu_q(t)}.$$ -/
theorem lpProjectionSupport_rpow_lpUnitBall_div_basis {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {q : ℝ} (hq : 1 < q) (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) :
    (lpUnitBall n q hq.le).lpProjectionSupport p a ^ p /
        (lpUnitBall n q hq.le).lpProjectionSupport p (EuclideanSpace.single j 1) ^ p =
      (∫ x : Fin n → ℝ, |∑ i : Fin n, a i * x i| ^ p
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)) /
        ∫ t : ℝ, |t| ^ p ∂(ProbabilityTheory.symGenGammaLaw q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q) :=
    ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw hq
  rw [lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw hn hp hq a,
    lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw hn hp hq (EuclideanSpace.single j 1)]
  have hbasis : (∫ x : Fin n → ℝ,
      |∑ i : Fin n, (EuclideanSpace.single j (1 : ℝ)) i * x i| ^ p
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)) =
      ∫ t : ℝ, |t| ^ p ∂(ProbabilityTheory.symGenGammaLaw q) := by
    have hsum : ∀ x : Fin n → ℝ,
        ∑ i : Fin n, (EuclideanSpace.single j (1 : ℝ)) i * x i = x j := fun x ↦ by
      rw [Finset.sum_eq_single j] <;> simp +contextual
    simp_rw [hsum]
    have hmp := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) j).map_eq
    conv_rhs => rw [← hmp]
    rw [integral_map (measurable_pi_apply j).aemeasurable
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)]
  rw [hbasis, mul_div_mul_left _ _ (lpProjectionFactor_pos hn hp hq).ne']

/-! ### $p = 2$ isotropy of $L_2$-projection bodies of $\ell_q^n$-balls ($1 \le q \le \infty$) -/

private lemma measurePreserving_update_neg (n : ℕ) (q : ℝ)
    [IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q)] (i : Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ Function.update x i (-x i))
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) := by
  let flip : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x i (-x i)
  have hmeas : Measurable flip := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      have heq : (fun x : Fin n → ℝ ↦ flip x k) = fun x ↦ -(x k) := by ext x; simp [flip]
      rw [heq]; exact (measurable_pi_apply k).neg
    · have heq : (fun x : Fin n → ℝ ↦ flip x k) = fun x ↦ x k := by ext x; simp [flip, hki]
      rw [heq]; exact measurable_pi_apply k
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : flip ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k ↦ if k = i then Neg.neg ⁻¹' s k else s k := by
    ext x
    simp only [mem_preimage, mem_univ_pi, flip]
    refine forall_congr' fun k ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp only [ite_true]
    have hneg := congrArg (fun ν : Measure ℝ ↦ ν (s k))
      (ProbabilityTheory.symGenGammaLaw_map_neg q)
    rwa [Measure.map_apply measurable_neg (hs k)] at hneg
  · simp [hki]

/-- Second moment of linear forms under `Measure.pi (fun _ ↦ symGenGammaLaw q)` ($q > 1$):
$$\int_{\mathbb{R}^n} \left|\sum_{i = 1}^n a_i x_i\right|^2 \mathrm{d}\mu_q^{\otimes n}(x)
  = \|a\|_2^2 \int_{\mathbb{R}} |t|^2 \, \mathrm{d}\mu_q(t).$$ -/
theorem integral_sq_sum_pi_symGenGammaLaw (n : ℕ) {q : ℝ} (hq : 1 < q)
    (a : EuclideanSpace ℝ (Fin n)) :
    ∫ x : Fin n → ℝ, |∑ i : Fin n, a i * x i| ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) =
      ‖a‖ ^ 2 * ∫ t : ℝ, |t| ^ (2 : ℝ) ∂(ProbabilityTheory.symGenGammaLaw q) := by
  have : IsProbabilityMeasure (ProbabilityTheory.symGenGammaLaw q) :=
    ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have h2' : -(1 / (q - 1)) < (2 : ℝ) := by linarith [one_div_pos.mpr hq1]
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q
  have hexpand : ∀ x : Fin n → ℝ,
      |∑ i : Fin n, a i * x i| ^ (2 : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (x i * x j) := fun x ↦ by
    rw [Real.rpow_two, sq_abs, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  have hint_ij : ∀ i j : Fin n, Integrable (fun x : Fin n → ℝ ↦ (a i * a j) * (x i * x j)) P := by
    intro i j
    have hi2 : Integrable (fun x : Fin n → ℝ ↦ |x i| ^ (2 : ℝ)) P :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)
        i).integrable_comp_of_integrable
        (ProbabilityTheory.integrable_rpow_abs_symGenGammaLaw hq h2')
    have hj2 : Integrable (fun x : Fin n → ℝ ↦ |x j| ^ (2 : ℝ)) P :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q)
        j).integrable_comp_of_integrable
        (ProbabilityTheory.integrable_rpow_abs_symGenGammaLaw hq h2')
    refine Integrable.const_mul ?_ (a i * a j)
    refine (hi2.add hj2).mono'
      (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply, Real.rpow_two, sq_abs]
    nlinarith [sq_nonneg (|x i| - |x j|), abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i),
      sq_abs (x j)]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint_ij i j]
  have hinner_sum : ∀ i : Fin n,
      (∫ x : Fin n → ℝ, (∑ j : Fin n, (a i * a j) * (x i * x j)) ∂P) =
        a i ^ 2 * ∫ t : ℝ, |t| ^ (2 : ℝ) ∂(ProbabilityTheory.symGenGammaLaw q) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j, Finset.sum_eq_single i]
    · rw [integral_const_mul, ← sq]
      congr 1
      have hsq : ∀ x : Fin n → ℝ, x i * x i = |x i| ^ (2 : ℝ) := fun x ↦ by
        rw [Real.rpow_two, sq_abs, sq]
      simp_rw [hsq]
      have hmp := (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ ProbabilityTheory.symGenGammaLaw q) i).map_eq
      conv_rhs => rw [← hmp]
      rw [integral_map (measurable_pi_apply i).aemeasurable
        ((continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable)]
    · intro j _ hji
      rw [integral_const_mul]
      suffices h0 : (∫ x : Fin n → ℝ, x i * x j ∂P) = 0 by rw [h0, mul_zero]
      have hmp := (measurePreserving_update_neg n q i).map_eq
      have hself : (∫ x : Fin n → ℝ, x i * x j ∂P) = -∫ x : Fin n → ℝ, x i * x j ∂P := by
        conv_lhs =>
          change ∫ x : Fin n → ℝ, x i * x j
            ∂(Measure.pi fun _ ↦ ProbabilityTheory.symGenGammaLaw q)
          rw [← hmp]
        rw [integral_map (f := fun y : Fin n → ℝ ↦ y i * y j)
          (measurePreserving_update_neg n q i).measurable.aemeasurable
          (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)]
        simp only [Function.update_self, Function.update_of_ne hji, neg_mul, integral_neg]
        rfl
      linarith
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- **$p = 2$ isotropy for $\ell_q^n$-balls ($1 < q < \infty$)**
(`\label{cor:lp-projection-two-isotropic}`): for $n \ge 1$, $1 < q < \infty$, any coordinate index
$j \in \{1, \ldots, n\}$, and every unit vector $a \in \mathbb{S}^{n - 1}$,
$$\frac{h_{\Pi_2 B_q^n}(a)}{h_{\Pi_2 B_q^n}(e_j)} = 1.$$ -/
theorem lpProjectionSupport_two_lpUnitBall_div_eq_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q)
    (j : Fin n) {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1) :
    (lpUnitBall n q hq.le).lpProjectionSupport 2 a /
        (lpUnitBall n q hq.le).lpProjectionSupport 2 (EuclideanSpace.single j 1) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have h0K := zero_mem_interior_lpUnitBall n q hq.le
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have h2' : -(1 / (q - 1)) < (2 : ℝ) := by linarith [one_div_pos.mpr hq1]
  have hmom2_pos : 0 < ∫ t : ℝ, |t| ^ (2 : ℝ) ∂(ProbabilityTheory.symGenGammaLaw q) := by
    rw [ProbabilityTheory.integral_rpow_abs_symGenGammaLaw hq h2']
    exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
  have hej_ne : (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
    intro h0
    have : (EuclideanSpace.single j (1 : ℝ)) j = 0 := by rw [h0]; simp
    simp at this
  have hden_pos : 0 < (lpUnitBall n q hq.le).lpProjectionSupport 2 (EuclideanSpace.single j 1) :=
    (lpUnitBall n q hq.le).lpProjectionSupport_pos_of_ne_zero h0K one_le_two hej_ne
  have hnum_nn : 0 ≤ (lpUnitBall n q hq.le).lpProjectionSupport 2 a :=
    (lpUnitBall n q hq.le).lpProjectionSupport_nonneg h0K 2 a
  have hratio_sq := lpProjectionSupport_rpow_lpUnitBall_div_basis hn one_le_two hq j a
  rw [integral_sq_sum_pi_symGenGammaLaw n hq a, ha, one_pow, one_mul,
    div_self hmom2_pos.ne', Real.rpow_two, Real.rpow_two, ← div_pow] at hratio_sq
  have hdiv_nn : 0 ≤ (lpUnitBall n q hq.le).lpProjectionSupport 2 a /
      (lpUnitBall n q hq.le).lpProjectionSupport 2 (EuclideanSpace.single j 1) :=
    div_nonneg hnum_nn hden_pos.le
  nlinarith [sq_nonneg ((lpUnitBall n q hq.le).lpProjectionSupport 2 a /
    (lpUnitBall n q hq.le).lpProjectionSupport 2 (EuclideanSpace.single j 1) - 1)]

/-- **$p = 2$ isotropy for the $\ell_\infty^n$-cube**
(`\label{cor:lp-projection-two-isotropic}`): for $n \ge 1$, any coordinate index $j$, and every
unit vector $a \in \mathbb{S}^{n - 1}$,
$h_{\Pi_2 B_\infty^n}(a) / h_{\Pi_2 B_\infty^n}(e_j) = 1$. -/
theorem lpProjectionSupport_two_linfUnitBall_div_eq_one {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1) :
    (linfUnitBall n).lpProjectionSupport 2 a /
        (linfUnitBall n).lpProjectionSupport 2 (EuclideanSpace.single j 1) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have h0K := zero_mem_interior_linfUnitBall n
  have hej_ne : (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
    intro h0
    have : (EuclideanSpace.single j (1 : ℝ)) j = 0 := by rw [h0]; simp
    simp at this
  have hden_pos : 0 < (linfUnitBall n).lpProjectionSupport 2 (EuclideanSpace.single j 1) :=
    (linfUnitBall n).lpProjectionSupport_pos_of_ne_zero h0K one_le_two hej_ne
  have hnum_nn : 0 ≤ (linfUnitBall n).lpProjectionSupport 2 a :=
    (linfUnitBall n).lpProjectionSupport_nonneg h0K 2 a
  have hnum_sq := lpProjectionSupport_rpow_linfUnitBall n two_pos a
  have hden_sq := lpProjectionSupport_rpow_linfUnitBall n two_pos (EuclideanSpace.single j 1)
  simp only [Real.rpow_two, sq_abs] at hnum_sq hden_sq
  have hsum_a : ∑ i : Fin n, a i ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq a
    simp only [Real.norm_eq_abs, sq_abs, ha, one_pow] at hnorm
    exact hnorm.symm
  have hsum_ej : ∑ i : Fin n, ((EuclideanSpace.single j (1 : ℝ)) i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  rw [hsum_a, mul_one] at hnum_sq
  rw [hsum_ej, mul_one] at hden_sq
  have heq : (linfUnitBall n).lpProjectionSupport 2 a =
      (linfUnitBall n).lpProjectionSupport 2 (EuclideanSpace.single j 1) := by
    nlinarith
  rw [heq, div_self hden_pos.ne']

/-- **$p = 2$ isotropy for the $\ell_1^n$-cross-polytope**
(`\label{cor:lp-projection-two-isotropic}`): for $n \ge 1$, any coordinate index $j$, and every
unit vector $a \in \mathbb{S}^{n - 1}$, $h_{\Pi_2 B_1^n}(a) / h_{\Pi_2 B_1^n}(e_j) = 1$. -/
theorem lpProjectionSupport_two_l1UnitBall_div_eq_one {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1) :
    (l1UnitBall n).lpProjectionSupport 2 a /
        (l1UnitBall n).lpProjectionSupport 2 (EuclideanSpace.single j 1) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have h0K := zero_mem_interior_l1UnitBall n
  have hej_ne : (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
    intro h0
    have : (EuclideanSpace.single j (1 : ℝ)) j = 0 := by rw [h0]; simp
    simp at this
  have hden_pos : 0 < (l1UnitBall n).lpProjectionSupport 2 (EuclideanSpace.single j 1) :=
    (l1UnitBall n).lpProjectionSupport_pos_of_ne_zero h0K one_le_two hej_ne
  have hnum_nn : 0 ≤ (l1UnitBall n).lpProjectionSupport 2 a :=
    (l1UnitBall n).lpProjectionSupport_nonneg h0K 2 a
  have hrad_sq : ∀ v : EuclideanSpace ℝ (Fin n),
      (∑ b : Fin n → Bool, |∑ i : Fin n, (if b i then (1 : ℝ) else -1) * v i| ^ (2 : ℝ)) =
        (2 : ℝ) ^ n * ‖v‖ ^ 2 := fun v ↦ by
    have hexp : ∀ b : Fin n → Bool,
        |∑ i : Fin n, (if b i then (1 : ℝ) else -1) * v i| ^ (2 : ℝ) =
          ∑ i : Fin n, ∑ k : Fin n, (v i * v k) *
            ((if b i then (1 : ℝ) else -1) * (if b k then (1 : ℝ) else -1)) := fun b ↦ by
      rw [Real.rpow_two, sq_abs, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin n,
        (∑ x : Fin n → Bool, ∑ k : Fin n, (v i * v k) *
          ((if x i then (1 : ℝ) else -1) * (if x k then (1 : ℝ) else -1))) =
        (2 : ℝ) ^ n * v i ^ 2 := fun i ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have hdiag : ∀ x : Fin n → Bool,
            (if x i then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1) = 1 := fun x ↦ by
          cases x i <;> norm_num
        simp only [hdiag, mul_one, ← sq, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
      · intro k _ hki
        simp_rw [← Finset.mul_sum]
        suffices h0 : (∑ x : Fin n → Bool,
            (if x i then (1 : ℝ) else -1) * (if x k then (1 : ℝ) else -1)) = 0 by
          rw [h0, mul_zero]
        let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun x ↦ Function.update x i (!x i)
            invFun := fun x ↦ Function.update x i (!x i)
            left_inv := fun x ↦ by ext m; by_cases hm : m = i <;> simp [hm]
            right_inv := fun x ↦ by ext m; by_cases hm : m = i <;> simp [hm] }
        have hneg_sum : (∑ x : Fin n → Bool,
            (if x i then (1 : ℝ) else -1) * (if x k then (1 : ℝ) else -1)) =
            -(∑ x : Fin n → Bool,
              (if x i then (1 : ℝ) else -1) * (if x k then (1 : ℝ) else -1)) := by
          conv_lhs => rw [← Equiv.sum_comp e]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hki]
          cases x i <;> cases x k <;> norm_num
        linarith
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hswap, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hnum_sq := lpProjectionSupport_rpow_l1UnitBall hn two_pos a
  have hden_sq := lpProjectionSupport_rpow_l1UnitBall hn two_pos (EuclideanSpace.single j 1)
  have hej_norm : ‖(EuclideanSpace.single j (1 : ℝ))‖ = 1 := by simp
  rw [hrad_sq a, ha, one_pow, mul_one, Real.rpow_two] at hnum_sq
  rw [hrad_sq (EuclideanSpace.single j 1), hej_norm, one_pow, mul_one, Real.rpow_two] at hden_sq
  have heq : (l1UnitBall n).lpProjectionSupport 2 a =
      (l1UnitBall n).lpProjectionSupport 2 (EuclideanSpace.single j 1) := by
    nlinarith
  rw [heq, div_self hden_pos.ne']

end ProbabilisticFormula

end ConvexBody

end
end
