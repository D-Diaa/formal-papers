module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hilbert's Integral Inequality on `(0, ∞)`

This module establishes Hilbert's integral inequality on $(0, \infty)$ with sharp constant $\pi$,
in product, iterated, and convolution forms for functions in $L^2((0, \infty))$:

1. Exact evaluation of the Hilbert weight integral
   $\int_0^\infty \frac{\sqrt{u/v}}{u + v}\,\mathrm{d}v = \pi$ for $u > 0$.
2. Product integrability and sharp bound
   $\iint_{(0,\infty)^2} \frac{\|f(u)\| \|g(v)\|}{u + v}\,\mathrm{d}u\,\mathrm{d}v \le
   \pi \|f\|_{L^2(0,\infty)} \|g\|_{L^2(0,\infty)}$ via weighted Cauchy–Schwarz / AM–GM scaling.
3. Convolution integrability and sharp bound
   $\int_0^\infty \frac{1}{x} \left(\int_0^x \|f(u)\| \|g(x - u)\|\,\mathrm{d}u\right)\mathrm{d}x
   \le \pi \|f\|_{L^2(0,\infty)} \|g\|_{L^2(0,\infty)}$ via the measure-preserving change of
   variables $(u, v) \mapsto (u + v, u)$.

## Main declarations

* `MeasureTheory.hilbertKernel_integral_Ioi_zero`:
  exact evaluation $\int_0^\infty \frac{\sqrt{u/v}}{u + v}\,\mathrm{d}v = \pi$ for $u > 0$.
* `MeasureTheory.integrable_hilbertKernel_mul_of_memLp`:
  product integrability of $(u, v) \mapsto \|f(u)\| \|g(v)\| / (u + v)$ on $(0, \infty)^2$.
* `MeasureTheory.integral_hilbertKernel_mul_le`:
  product form of Hilbert's integral inequality with sharp constant $\pi$.
* `MeasureTheory.integral_integral_hilbertKernel_mul_le`:
  iterated form of Hilbert's integral inequality with sharp constant $\pi$.
* `MeasureTheory.integrableOn_convolution_div_Ioi_zero`:
  integrability of $x \mapsto \frac{1}{x} \int_0^x \|f(u)\| \|g(x - u)\|\,\mathrm{d}u$ on
  $(0, \infty)$.
* `MeasureTheory.integral_convolution_div_Ioi_zero_le`:
  convolution form of Hilbert's integral inequality on $(0, \infty)$ with sharp constant $\pi$.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

section HilbertInequality

private lemma integrable_hilbert_weight_Ioi_zero {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v : ℝ ↦ Real.sqrt (u / v) / (u + v)) (Ioi 0) volume ∧
      ∫ v in Ioi 0, Real.sqrt (u / v) / (u + v) = Real.pi := by
  let φ : ℝ → ℝ := fun t ↦ u * t ^ 2
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * u * t) (Ioi 0) t := fun t _ ↦
    ((hasDerivAt_pow 2 t).const_mul u).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ (Ioi 0) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ hu.ne' h
    simpa [Real.sqrt_sq ht₁.out.le, Real.sqrt_sq ht₂.out.le] using congrArg Real.sqrt hsq
  have himg : φ '' Ioi 0 = Ioi 0 := by
    ext v; refine ⟨fun ⟨t, ht, htv⟩ ↦ htv ▸ mul_pos hu (sq_pos_of_pos ht.out), fun hv ↦ ?_⟩
    refine ⟨Real.sqrt (v / u), Real.sqrt_pos.mpr (div_pos hv.out hu), ?_⟩
    dsimp only [φ]; rw [Real.sq_sqrt (div_pos hv.out hu).le, mul_div_cancel₀ _ hu.ne']
  have hsimpl : EqOn (fun t : ℝ ↦ |2 * u * t| • (Real.sqrt (u / φ t) / (u + φ t)))
      (fun t : ℝ ↦ 2 * (1 + t ^ 2)⁻¹) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := ht.out
    dsimp only [φ]; rw [smul_eq_mul, abs_of_pos (by positivity)]
    have hsqrt : Real.sqrt (u / (u * t ^ 2)) = t⁻¹ := by
      rw [div_mul_eq_div_div, div_self hu.ne', one_div, Real.sqrt_inv, Real.sqrt_sq ht0.le]
    rw [hsqrt, show u + u * t ^ 2 = u * (1 + t ^ 2) by ring]
    field_simp [hu.ne', ht0.ne', (by positivity : 1 + t ^ 2 ≠ 0)]
  have hint_eq : IntegrableOn (fun t : ℝ ↦ |2 * u * t| • (Real.sqrt (u / φ t) / (u + φ t)))
      (Ioi 0) volume :=
    (integrable_inv_one_add_sq.const_mul 2).integrableOn.congr_fun
      (fun t ht ↦ (hsimpl ht).symm) measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj _).mpr
      hint_eq
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj _,
      setIntegral_congr_fun measurableSet_Ioi hsimpl, integral_const_mul,
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]; ring

/-- Exact evaluation of the Hilbert kernel weight integral on `(0, ∞)` for `u > 0`. -/
theorem hilbertKernel_integral_Ioi_zero {u : ℝ} (hu : 0 < u) :
    ∫ v in Ioi 0, Real.sqrt (u / v) / (u + v) = Real.pi :=
  (integrable_hilbert_weight_Ioi_zero hu).2

private lemma ae_Ioi_prod_Ioi :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      0 < p.1 ∧ 0 < p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))

private lemma lintegral_hilbert_weight_const {u : ℝ} (hu : 0 < u) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ v in Ioi 0, ENNReal.ofReal (c * (Real.sqrt (u / v) / (u + v))) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal c := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hw := integrable_hilbert_weight_Ioi_zero hu
  have hnn : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ Real.sqrt (u / v) / (u + v) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
      div_nonneg (Real.sqrt_nonneg _) (add_pos hu hv.out).le
  rw [← ofReal_integral_eq_lintegral_ofReal hw.1 hnn, hw.2, mul_comm]

private lemma hilbert_lintegral_bound {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    {c : ℝ} (hc : 0 < c) :
    2 * (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2))
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) ≤
      ENNReal.ofReal (Real.pi * c) * (∫⁻ u in Ioi 0, ENNReal.ofReal (‖f u‖ ^ 2)) +
        ENNReal.ofReal (Real.pi * c⁻¹) * (∫⁻ v in Ioi 0, ENNReal.ofReal (‖g v‖ ^ 2)) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hmeas1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖f p.1‖ ^ 2 *
      (Real.sqrt (p.1 / p.2) / (p.1 + p.2)))) (μ.prod μ) :=
    (((hf.norm.pow 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (((measurable_fst.div measurable_snd).sqrt).div
        (measurable_fst.add measurable_snd)).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hmeas2 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖g p.2‖ ^ 2 *
      (Real.sqrt (p.2 / p.1) / (p.1 + p.2)))) (μ.prod μ) :=
    (((hg.norm.pow 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (((measurable_snd.div measurable_fst).sqrt).div
        (measurable_fst.add measurable_snd)).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hpt : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
      (2 : ℝ≥0∞) * ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)) ≤
        ENNReal.ofReal c * ENNReal.ofReal (‖f p.1‖ ^ 2 * (Real.sqrt (p.1 / p.2) / (p.1 + p.2))) +
        ENNReal.ofReal c⁻¹ *
          ENNReal.ofReal (‖g p.2‖ ^ 2 * (Real.sqrt (p.2 / p.1) / (p.1 + p.2))) := by
    filter_upwards [ae_Ioi_prod_Ioi] with ⟨u, v⟩ ⟨hu0, hv0⟩
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_sqrt : Real.sqrt (u / v) * Real.sqrt (v / u) = 1 := by
      rw [← Real.sqrt_mul (div_pos hu0 hv0).le,
        show (u / v) * (v / u) = 1 by field_simp [hu0.ne', hv0.ne'], Real.sqrt_one]
    have hab : Real.sqrt (c * Real.sqrt (u / v)) * Real.sqrt (c⁻¹ * Real.sqrt (v / u)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (c * Real.sqrt (u / v)) * (c⁻¹ * Real.sqrt (v / u)) =
          (c * c⁻¹) * (Real.sqrt (u / v) * Real.sqrt (v / u)) by ring,
        mul_inv_cancel₀ hc.ne', hprod_sqrt, mul_one, Real.sqrt_one]
    have hsq : 0 ≤ (Real.sqrt (c * Real.sqrt (u / v)) * ‖f u‖ -
        Real.sqrt (c⁻¹ * Real.sqrt (v / u)) * ‖g v‖) ^ 2 := sq_nonneg _
    have h1 : 2 * (‖f u‖ * ‖g v‖) ≤
        c * (‖f u‖ ^ 2 * Real.sqrt (u / v)) + c⁻¹ * (‖g v‖ ^ 2 * Real.sqrt (v / u)) := by
      calc 2 * (‖f u‖ * ‖g v‖)
          ≤ (Real.sqrt (c * Real.sqrt (u / v)) * ‖f u‖) ^ 2 +
              (Real.sqrt (c⁻¹ * Real.sqrt (v / u)) * ‖g v‖) ^ 2 := by
              nlinarith [hsq, hab,
                show (Real.sqrt (c * Real.sqrt (u / v)) * ‖f u‖) *
                    (Real.sqrt (c⁻¹ * Real.sqrt (v / u)) * ‖g v‖) =
                  (Real.sqrt (c * Real.sqrt (u / v)) * Real.sqrt (c⁻¹ * Real.sqrt (v / u))) *
                    (‖f u‖ * ‖g v‖) by ring]
        _ = c * (‖f u‖ ^ 2 * Real.sqrt (u / v)) + c⁻¹ * (‖g v‖ ^ 2 * Real.sqrt (v / u)) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              ring
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ u + v)
    linarith [hdiv,
      show 2 * (‖f u‖ * ‖g v‖) / (u + v) = 2 * (‖f u‖ * ‖g v‖ / (u + v)) by ring,
      show (c * (‖f u‖ ^ 2 * Real.sqrt (u / v)) +
        c⁻¹ * (‖g v‖ ^ 2 * Real.sqrt (v / u))) / (u + v) =
        c * (‖f u‖ ^ 2 * (Real.sqrt (u / v) / (u + v))) +
        c⁻¹ * (‖g v‖ ^ 2 * (Real.sqrt (v / u) / (u + v))) by ring]
  have hterm1 : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (‖f p.1‖ ^ 2 * (Real.sqrt (p.1 / p.2) / (p.1 + p.2))) ∂(μ.prod μ) =
      ENNReal.ofReal Real.pi * ∫⁻ u in Ioi 0, ENNReal.ofReal (‖f u‖ ^ 2) := by
    rw [lintegral_prod _ hmeas1]; dsimp only
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun u hu ↦ lintegral_hilbert_weight_const hu.out (sq_nonneg _)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hterm2 : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (‖g p.2‖ ^ 2 * (Real.sqrt (p.2 / p.1) / (p.1 + p.2))) ∂(μ.prod μ) =
      ENNReal.ofReal Real.pi * ∫⁻ v in Ioi 0, ENNReal.ofReal (‖g v‖ ^ 2) := by
    rw [lintegral_prod_symm _ hmeas2]
    have hin : ∀ v ∈ Ioi (0 : ℝ),
        (∫⁻ u in Ioi 0, ENNReal.ofReal (‖g v‖ ^ 2 * (Real.sqrt (v / u) / (u + v)))) =
          ENNReal.ofReal Real.pi * ENNReal.ofReal (‖g v‖ ^ 2) := fun v hv ↦ by
      simp_rw [add_comm _ v]
      exact lintegral_hilbert_weight_const hv.out (sq_nonneg _)
    rw [setLIntegral_congr_fun measurableSet_Ioi hin,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc 2 * (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)) ∂(μ.prod μ))
      = ∫⁻ p : ℝ × ℝ, 2 * ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)) ∂(μ.prod μ) :=
        (lintegral_const_mul' _ _ (by simp)).symm
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal c *
          ENNReal.ofReal (‖f p.1‖ ^ 2 * (Real.sqrt (p.1 / p.2) / (p.1 + p.2))) +
          ENNReal.ofReal c⁻¹ *
            ENNReal.ofReal (‖g p.2‖ ^ 2 * (Real.sqrt (p.2 / p.1) / (p.1 + p.2))) ∂(μ.prod μ) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal c * (∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (‖f p.1‖ ^ 2 * (Real.sqrt (p.1 / p.2) / (p.1 + p.2))) ∂(μ.prod μ)) +
        ENNReal.ofReal c⁻¹ * (∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (‖g p.2‖ ^ 2 * (Real.sqrt (p.2 / p.1) / (p.1 + p.2))) ∂(μ.prod μ)) := by
        rw [lintegral_add_left' (hmeas1.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (Real.pi * c) * (∫⁻ u in Ioi 0, ENNReal.ofReal (‖f u‖ ^ 2)) +
        ENNReal.ofReal (Real.pi * c⁻¹) * (∫⁻ v in Ioi 0, ENNReal.ofReal (‖g v‖ ^ 2)) := by
        rw [hterm1, hterm2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_comm c,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), mul_comm c⁻¹]

/-- **Integrability in Hilbert's integral inequality.** For `f, g ∈ L²((0, ∞))`, the Hilbert
kernel product `(u, v) ↦ ‖f u‖ * ‖g v‖ / (u + v)` is integrable on `(0, ∞) × (0, ∞)`. -/
theorem integrable_hilbertKernel_mul_of_memLp {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    Integrable (fun p : ℝ × ℝ ↦ ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)) (μ.prod μ) :=
    (((hf.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).aemeasurable.mul
      (hg.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aemeasurable).div
      (continuous_fst.add continuous_snd).measurable.aemeasurable).aestronglyMeasurable
  refine ⟨haes, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_Ioi_prod_Ioi.mono fun _ ⟨h1, h2⟩ ↦ div_nonneg (by positivity) (add_pos h1 h2).le)]
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfin : 2 * (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)) ∂(μ.prod μ)) <
      ⊤ := by
    refine lt_of_le_of_lt (hilbert_lintegral_bound hf.aestronglyMeasurable
      hg.aestronglyMeasurable one_pos) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · rw [← ofReal_integral_eq_lintegral_ofReal hf2 (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · rw [← ofReal_integral_eq_lintegral_ofReal hg2 (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact (ENNReal.mul_lt_top_iff.mp hfin).elim (fun h ↦ h.2)
    (fun h ↦ h.elim (fun h0 ↦ absurd h0 (by norm_num)) (fun h0 ↦ h0.symm ▸ ENNReal.zero_lt_top))

/-- **Hilbert's integral inequality (product form, sharp constant `π`).** For `f, g ∈ L²((0, ∞))`,
`∫_{(0, ∞) × (0, ∞)} ‖f u‖ * ‖g v‖ / (u + v) ≤ π * ‖f‖_{L²(0, ∞)} * ‖g‖_{L²(0, ∞)}`. -/
theorem integral_hilbertKernel_mul_le {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∫ p : ℝ × ℝ, ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ≤
      Real.pi * Real.sqrt (∫ u in Ioi 0, ‖f u‖ ^ 2) *
        Real.sqrt (∫ v in Ioi 0, ‖g v‖ ^ 2) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hint := integrable_hilbertKernel_mul_of_memLp hf hg
  have hnonneg : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2) :=
    ae_Ioi_prod_Ioi.mono fun _ ⟨h1, h2⟩ ↦ div_nonneg (by positivity) (add_pos h1 h2).le
  set A : ℝ := ∫ u in Ioi 0, ‖f u‖ ^ 2
  set B : ℝ := ∫ v in Ioi 0, ‖g v‖ ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hreal_c : ∀ c : ℝ, 0 < c →
      2 * (∫ p : ℝ × ℝ, ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2) ∂(μ.prod μ)) ≤
        Real.pi * c * A + Real.pi * c⁻¹ * B := fun c hc ↦ by
    have hbd := hilbert_lintegral_bound hf.aestronglyMeasurable hg.aestronglyMeasurable hc
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      ← ofReal_integral_eq_lintegral_ofReal hf2 (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hg2 (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbd
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd
  by_cases hA : A = 0
  · rw [hA, Real.sqrt_zero, mul_zero, zero_mul]
    have hlim : Tendsto (fun c : ℝ ↦ Real.pi * c⁻¹ * B) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (tendsto_inv_atTop_zero.const_mul Real.pi).mul_const B
    have hle0 := ge_of_tendsto hlim
      (eventually_atTop.mpr ⟨1, fun c hc ↦ by simpa [hA] using hreal_c c (by positivity)⟩)
    linarith
  · by_cases hB : B = 0
    · rw [hB, Real.sqrt_zero, mul_zero]
      have hlim : Tendsto (fun c : ℝ ↦ Real.pi * c * A) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_id.continuousAt (x := (0 : ℝ)))).const_mul Real.pi).mul_const A
      have hle0 := ge_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun c (hc : 0 < c) ↦ by simpa [hB] using hreal_c c hc)
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      have hopt := hreal_c (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBp hAp))
      have hsqrtA : Real.sqrt A ≠ 0 := Real.sqrt_ne_zero'.mpr hAp
      have hsqrtB : Real.sqrt B ≠ 0 := Real.sqrt_ne_zero'.mpr hBp
      have heq1 : Real.pi * Real.sqrt (B / A) * A = Real.pi * Real.sqrt A * Real.sqrt B := by
        rw [Real.sqrt_div hB0]
        calc Real.pi * (Real.sqrt B / Real.sqrt A) * A
            = Real.pi * Real.sqrt B * (A / Real.sqrt A) := by ring
          _ = Real.pi * Real.sqrt B * Real.sqrt A := by
              rw [show A / Real.sqrt A = Real.sqrt A from
                (div_eq_iff hsqrtA).mpr (Real.mul_self_sqrt hA0).symm]
          _ = Real.pi * Real.sqrt A * Real.sqrt B := by ring
      have heq2 : Real.pi * (Real.sqrt (B / A))⁻¹ * B = Real.pi * Real.sqrt A * Real.sqrt B := by
        rw [Real.sqrt_div hB0, inv_div]
        calc Real.pi * (Real.sqrt A / Real.sqrt B) * B
            = Real.pi * Real.sqrt A * (B / Real.sqrt B) := by ring
          _ = Real.pi * Real.sqrt A * Real.sqrt B := by
              rw [show B / Real.sqrt B = Real.sqrt B from
                (div_eq_iff hsqrtB).mpr (Real.mul_self_sqrt hB0).symm]
      rw [heq1, heq2] at hopt; linarith

/-- **Hilbert's integral inequality (iterated form, sharp constant `π`).** -/
theorem integral_integral_hilbertKernel_mul_le {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∫ u in Ioi 0, ∫ v in Ioi 0, ‖f u‖ * ‖g v‖ / (u + v) ≤
      Real.pi * Real.sqrt (∫ u in Ioi 0, ‖f u‖ ^ 2) *
        Real.sqrt (∫ v in Ioi 0, ‖g v‖ ^ 2) := by
  rw [← integral_prod _ (integrable_hilbertKernel_mul_of_memLp hf hg)]
  exact integral_hilbertKernel_mul_le hf hg

private def sumFirstMeasEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)

private lemma measurePreserving_sumFirstMeasEquiv :
    MeasurePreserving sumFirstMeasEquiv (volume : Measure (ℝ × ℝ)) volume := by
  refine ⟨sumFirstMeasEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply sumFirstMeasEquiv.measurable hs]
  have h1 : volume (sumFirstMeasEquiv ⁻¹' s) =
      ∫⁻ u : ℝ, ∫⁻ v : ℝ, (sumFirstMeasEquiv ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v) := by
    rw [← setLIntegral_one (sumFirstMeasEquiv ⁻¹' s),
      ← lintegral_indicator (sumFirstMeasEquiv.measurable hs),
      Measure.volume_eq_prod, lintegral_prod]
    exact (measurable_one.indicator (sumFirstMeasEquiv.measurable hs)).aemeasurable
  have h2 : volume s = ∫⁻ u : ℝ, ∫⁻ x : ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, u) := by
    rw [← setLIntegral_one s, ← lintegral_indicator hs, Measure.volume_eq_prod, lintegral_prod_symm]
    exact (measurable_one.indicator hs).aemeasurable
  rw [h1, h2]; congr 1; ext u
  rw [← lintegral_add_left_eq_self (fun x : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, u)) u]; rfl

private lemma sumFirst_preimage_Ioi :
    sumFirstMeasEquiv.symm ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) =
      {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1} := by
  ext ⟨x, u⟩
  change (u ∈ Ioi 0 ∧ x - u ∈ Ioi 0) ↔ 0 < x ∧ u ∈ Ioo 0 x
  simp only [mem_Ioi, mem_Ioo, sub_pos]
  exact ⟨fun ⟨hu, hux⟩ ↦ ⟨hu.trans hux, hu, hux⟩, fun ⟨_, hu, hux⟩ ↦ ⟨hu, hux⟩⟩

private lemma measurableSet_sumFirst_region :
    MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))

private lemma integrable_sumFirst_indicator {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    Integrable ({q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1}.indicator
      (fun q ↦ ‖f q.2‖ * ‖g (q.1 - q.2)‖ / q.1)) (volume.prod volume) := by
  have hint_set : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integrable_hilbertKernel_mul_of_memLp hf hg
  have h1 := (measurePreserving_sumFirstMeasEquiv.symm.integrableOn_comp_preimage
    sumFirstMeasEquiv.symm.measurableEmbedding).mpr hint_set
  rw [sumFirst_preimage_Ioi] at h1
  rw [← Measure.volume_eq_prod]
  exact (integrable_indicator_iff measurableSet_sumFirst_region).mpr (h1.congr_fun (fun q _ ↦ by
    change ‖f q.2‖ * ‖g (q.1 - q.2)‖ / (q.2 + (q.1 - q.2)) = _
    rw [add_sub_cancel]) measurableSet_sumFirst_region)

/-- **Convolution integrability on `(0, ∞)` in Hilbert's inequality.** -/
theorem integrableOn_convolution_div_Ioi_zero {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x : ℝ ↦ (∫ u in Ioo 0 x, ‖f u‖ * ‖g (x - u)‖) / x) (Ioi 0) volume := by
  refine (integrable_sumFirst_indicator hf hg).integral_prod_left.integrableOn.congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hslice : (fun u ↦ {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1}.indicator
      (fun q ↦ ‖f q.2‖ * ‖g (q.1 - q.2)‖ / q.1) (x, u)) =
      (Ioo 0 x).indicator (fun u ↦ ‖f u‖ * ‖g (x - u)‖ / x) := by
    ext u; by_cases hu : u ∈ Ioo 0 x
    · rw [indicator_of_mem (mem_ofPred_eq.mpr ⟨hx.out, hu⟩), indicator_of_mem hu]
    · rw [indicator_of_notMem (fun h ↦ hu (mem_ofPred_eq.mp h).2), indicator_of_notMem hu]
  dsimp only
  rw [hslice, integral_indicator measurableSet_Ioo,
    show (fun u ↦ ‖f u‖ * ‖g (x - u)‖ / x) = fun u ↦ (‖f u‖ * ‖g (x - u)‖) * x⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _, integral_mul_const, ← div_eq_mul_inv]

/-- **Hilbert's integral inequality (convolution form, sharp constant `π`).** -/
theorem integral_convolution_div_Ioi_zero_le {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∫ x in Ioi 0, (∫ u in Ioo 0 x, ‖f u‖ * ‖g (x - u)‖) / x ≤
      Real.pi * Real.sqrt (∫ u in Ioi 0, ‖f u‖ ^ 2) *
        Real.sqrt (∫ v in Ioi 0, ‖g v‖ ^ 2) := by
  have hle := integral_hilbertKernel_mul_le hf hg
  have hcov := measurePreserving_sumFirstMeasEquiv.symm.setIntegral_preimage_emb
    sumFirstMeasEquiv.symm.measurableEmbedding
    (fun p : ℝ × ℝ ↦ ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)) (Ioi 0 ×ˢ Ioi 0)
  rw [sumFirst_preimage_Ioi] at hcov
  have hsimpl : (∫ q in {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1},
      ‖f (sumFirstMeasEquiv.symm q).1‖ * ‖g (sumFirstMeasEquiv.symm q).2‖ /
        ((sumFirstMeasEquiv.symm q).1 + (sumFirstMeasEquiv.symm q).2)) =
      ∫ q in {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1}, ‖f q.2‖ * ‖g (q.1 - q.2)‖ / q.1 :=
    setIntegral_congr_fun measurableSet_sumFirst_region fun q _ ↦ by
      change ‖f q.2‖ * ‖g (q.1 - q.2)‖ / (q.2 + (q.1 - q.2)) = _; rw [add_sub_cancel]
  rw [hsimpl] at hcov
  have hprod_eq : (∫ p : ℝ × ℝ, ‖f p.1‖ * ‖g p.2‖ / (p.1 + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) =
      ∫ x in Ioi 0, (∫ u in Ioo 0 x, ‖f u‖ * ‖g (x - u)‖) / x := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hcov,
      ← integral_indicator measurableSet_sumFirst_region, Measure.volume_eq_prod,
      integral_prod _ (integrable_sumFirst_indicator hf hg), ← integral_indicator measurableSet_Ioi]
    congr 1; ext x; by_cases hx : 0 < x
    · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo, ← integral_div]
      congr 1; ext u; by_cases hu : u ∈ Ioo 0 x
      · rw [indicator_of_mem (mem_ofPred_eq.mpr ⟨hx, hu⟩), indicator_of_mem hu]
      · rw [indicator_of_notMem (fun h ↦ hu (mem_ofPred_eq.mp h).2),
          indicator_of_notMem hu, zero_div]
    · rw [indicator_of_notMem hx]
      refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
      exact indicator_of_notMem (f := fun q : ℝ × ℝ ↦ ‖f q.2‖ * ‖g (q.1 - q.2)‖ / q.1)
        (show (x, u) ∉ {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Ioo 0 q.1} from fun h ↦ hx h.1)
  rwa [hprod_eq] at hle

end HilbertInequality

end MeasureTheory
