module

public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.PDF

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Continuity
import TauCeti.Probability.Distributions.Stable.DensityConvolution
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.Measurability
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.Support

/-!
# One-Sided Stable Subordinator Law and Density

This module constructs the canonical one-sided $(\alpha / 2)$-stable subordinator law
`ProbabilityTheory.stableSubMeasure` and its continuous density
`ProbabilityTheory.stableSubDensity` for $\alpha \in (0, 2)$, normalized so that the Laplace
transform satisfies
$$\int_0^\infty e^{-u s}\,\eta_\alpha(t, s)\,ds = e^{-t u^{\alpha / 2}} \qquad (t > 0,\ u \ge 0).$$

## Main declarations

* `ProbabilityTheory.stableSubScale`, `ProbabilityTheory.stableSubLoc`: Nolan $S_0$ scale and
  location parameters making the $S_1$-location vanish.
* `ProbabilityTheory.stableSubMeasure`: probability measure of the $(\alpha / 2)$-stable
  subordinator at time $t$, with convolution semigroup (`stableSubMeasure_conv`), scaling
  transport (`stableSubMeasure_map_scale`), support on $[0, \infty)$ (`stableSubMeasure_Iio_zero`),
  and continuous characteristic function (`continuous_charFun_stableSubMeasure`).
* `ProbabilityTheory.stableSubDensity`: continuous density on $\mathbb{R}$, supported on
  $(0, \infty)$ for $t > 0$, with exact Laplace transform (`laplace_stableSubDensity`),
  convolution semigroup (`stableSubDensity_convolution`), and negative-moment integrability
  (`integrableOn_rpow_neg_mul_stableSubDensity`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal NNReal Real

namespace ProbabilityTheory

section StableSubordinator

/-- Scale parameter $\sigma_\alpha(t) = (t \cos(\pi \alpha / 4))^{2 / \alpha}$ for $t > 0$ (and $0$
for $t \le 0$) realizing the one-sided $(\alpha / 2)$-stable subordinator with Laplace exponent
$u \mapsto t u^{\alpha / 2}$ in Nolan's $S_0$ parameterization. -/
noncomputable def stableSubScale (α t : ℝ) : ℝ≥0 :=
  if 0 < t then Real.toNNReal ((t * Real.cos (Real.pi * (α / 2) / 2)) ^ (2 / α)) else 0

/-- Location parameter $m_\alpha(t) = \sigma_\alpha(t) \tan(\pi \alpha / 4)$ making the Nolan
$S_1$-location vanish so that the one-sided $(\alpha / 2)$-stable law is supported on
$[0, \infty)$. -/
noncomputable def stableSubLoc (α t : ℝ) : ℝ :=
  (stableSubScale α t : ℝ) * Real.tan (Real.pi * (α / 2) / 2)

/-- Probability measure of the one-sided $(\alpha / 2)$-stable subordinator at time $t$ (Dirac mass
at $0$ for $t \le 0$ when $0 < \alpha < 2$). -/
noncomputable def stableSubMeasure (α t : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure (α / 2) 1 (stableSubScale α t) (stableSubLoc α t)

/-- Continuous Lebesgue density $\eta_\alpha(t, s)$ of the one-sided $(\alpha / 2)$-stable
subordinator for $t > 0$, extended by $0$ for $t \le 0$. -/
noncomputable def stableSubDensity (α t s : ℝ) : ℝ :=
  if 0 < t then
    TauCeti.Probability.stablePDFReal (α / 2) 1 (stableSubScale α t) (stableSubLoc α t) s
  else 0

lemma stableSubScale_def (α t : ℝ) :
    stableSubScale α t =
      if 0 < t then Real.toNNReal ((t * Real.cos (Real.pi * (α / 2) / 2)) ^ (2 / α)) else 0 := rfl

lemma stableSubLoc_def (α t : ℝ) :
    stableSubLoc α t = (stableSubScale α t : ℝ) * Real.tan (Real.pi * (α / 2) / 2) := rfl

lemma stableSubMeasure_def (α t : ℝ) :
    stableSubMeasure α t =
      TauCeti.Probability.stableMeasure (α / 2) 1 (stableSubScale α t) (stableSubLoc α t) := rfl

lemma stableSubDensity_def (α t s : ℝ) :
    stableSubDensity α t s =
      if 0 < t then
        TauCeti.Probability.stablePDFReal (α / 2) 1 (stableSubScale α t) (stableSubLoc α t) s
      else 0 := rfl

private lemma cos_pi_half_alpha_div_two_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < Real.cos (Real.pi * (α / 2) / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma stableSubScale_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) : stableSubScale α t = 0 := by
  simp [stableSubScale, not_lt.mpr ht]

@[simp]
lemma stableSubScale_zero (α : ℝ) : stableSubScale α 0 = 0 :=
  stableSubScale_of_nonpos α le_rfl

lemma stableSubScale_of_pos {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    (stableSubScale α t : ℝ) = (t * Real.cos (Real.pi * (α / 2) / 2)) ^ (2 / α) := by
  have hcos : 0 < Real.cos (Real.pi * (α / 2) / 2) := cos_pi_half_alpha_div_two_pos hα0 hα2
  have hnn : 0 ≤ (t * Real.cos (Real.pi * (α / 2) / 2)) ^ (2 / α) := by positivity
  simp [stableSubScale, ht, Real.coe_toNNReal _ hnn]

lemma stableSubScale_pos {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    0 < stableSubScale α t := by
  rw [← NNReal.coe_pos, stableSubScale_of_pos hα0 hα2 ht]
  have hcos : 0 < Real.cos (Real.pi * (α / 2) / 2) := cos_pi_half_alpha_div_two_pos hα0 hα2
  positivity

lemma stableSubScale_rpow {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 ≤ t) :
    (stableSubScale α t : ℝ) ^ (α / 2) = t * Real.cos (Real.pi * (α / 2) / 2) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp [Real.zero_rpow (by linarith : α / 2 ≠ 0)]
  · rw [stableSubScale_of_pos hα0 hα2 htpos]
    have hcos : 0 < Real.cos (Real.pi * (α / 2) / 2) := cos_pi_half_alpha_div_two_pos hα0 hα2
    rw [← Real.rpow_mul (by positivity)]
    have hexp : 2 / α * (α / 2) = 1 := by field_simp [hα0.ne']
    rw [hexp, Real.rpow_one]

lemma stableSubScale_mul {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    (stableSubScale α t : ℝ) = t ^ (2 / α) * (stableSubScale α 1 : ℝ) := by
  have hcos : 0 < Real.cos (Real.pi * (α / 2) / 2) := cos_pi_half_alpha_div_two_pos hα0 hα2
  rw [stableSubScale_of_pos hα0 hα2 ht, stableSubScale_of_pos hα0 hα2 one_pos, one_mul,
    Real.mul_rpow ht.le hcos.le]

lemma stableSubLoc_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) : stableSubLoc α t = 0 := by
  simp [stableSubLoc, stableSubScale_of_nonpos α ht]

@[simp]
lemma stableSubLoc_zero (α : ℝ) : stableSubLoc α 0 = 0 :=
  stableSubLoc_of_nonpos α le_rfl

lemma stableS1Location_stableSub {α : ℝ} (hα2 : α < 2) (t : ℝ) :
    TauCeti.Probability.stableS1Location (α / 2) 1 (stableSubScale α t) (stableSubLoc α t) = 0 := by
  rw [TauCeti.Probability.stableS1Location_of_ne_one (by linarith), stableSubLoc]
  ring

theorem continuous_stableSubScale {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Continuous (stableSubScale α) := by
  have hcos : 0 < Real.cos (Real.pi * (α / 2) / 2) := cos_pi_half_alpha_div_two_pos hα0 hα2
  have hreal : Continuous (fun t : ℝ ↦ (max t 0 * Real.cos (Real.pi * (α / 2) / 2)) ^ (2 / α)) :=
    ((continuous_id.max continuous_const).mul continuous_const).rpow_const fun _ ↦
      Or.inr (by positivity)
  have hnn : Continuous (fun t : ℝ ↦
      Real.toNNReal ((max t 0 * Real.cos (Real.pi * (α / 2) / 2)) ^ (2 / α))) :=
    continuous_real_toNNReal.comp hreal
  refine hnn.congr fun t ↦ ?_
  by_cases ht : 0 < t
  · simp [stableSubScale, ht, max_eq_left ht.le]
  · have ht' : t ≤ 0 := not_lt.mp ht
    simp [stableSubScale, ht, max_eq_right ht', Real.zero_rpow (by positivity : (2 / α) ≠ 0)]

theorem continuous_stableSubLoc {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Continuous (stableSubLoc α) :=
  (NNReal.continuous_coe.comp (continuous_stableSubScale hα0 hα2)).mul continuous_const

theorem isProbabilityMeasure_stableSubMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ) :
    IsProbabilityMeasure (stableSubMeasure α t) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨by linarith, by linarith⟩ (by simp) _ _

lemma stableSubMeasure_of_nonpos {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : t ≤ 0) :
    stableSubMeasure α t = Measure.dirac 0 := by
  rw [stableSubMeasure, stableSubScale_of_nonpos α ht, stableSubLoc_of_nonpos α ht,
    TauCeti.Probability.stableMeasure_zero_scale ⟨by linarith, by linarith⟩ (by simp)]

@[simp]
lemma stableSubMeasure_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    stableSubMeasure α 0 = Measure.dirac 0 :=
  stableSubMeasure_of_nonpos hα0 hα2 le_rfl

theorem stableSubMeasure_eq_withDensity {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    stableSubMeasure α t =
      volume.withDensity (fun s ↦ ENNReal.ofReal (stableSubDensity α t s)) := by
  rw [stableSubMeasure,
    TauCeti.Probability.stableMeasure_eq_withDensity _ _ (stableSubScale_pos hα0 hα2 ht)]
  congr 1; ext s
  simp [TauCeti.Probability.stablePDF_eq_ofReal, stableSubDensity, ht]

theorem stableSubMeasure_conv {α s t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stableSubMeasure α s ∗ stableSubMeasure α t = stableSubMeasure α (s + t) := by
  refine TauCeti.Probability.stableMeasure_conv_stableMeasure_of_eq
    ⟨by linarith, by linarith⟩ (by simp) (by simp) (by simp) ?_ ?_ ?_
  · rw [stableSubScale_rpow hα0 hα2 (add_nonneg hs ht), stableSubScale_rpow hα0 hα2 hs,
      stableSubScale_rpow hα0 hα2 ht]
    ring
  · simp only [one_mul]
    rw [stableSubScale_rpow hα0 hα2 (add_nonneg hs ht), stableSubScale_rpow hα0 hα2 hs,
      stableSubScale_rpow hα0 hα2 ht]
    ring
  · simp [stableS1Location_stableSub hα2]

theorem stableSubMeasure_map_scale {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    (stableSubMeasure α 1).map (fun s ↦ t ^ (2 / α) * s) = stableSubMeasure α t := by
  have hb : 0 < t ^ (2 / α) := Real.rpow_pos_of_pos ht _
  have hmap := TauCeti.Probability.stableMeasure_map_affine
    (α := α / 2) (β := 1) (s := stableSubScale α 1) (m := stableSubLoc α 1)
    (a := 0) (b := t ^ (2 / α)) (Or.inl hb.ne')
  simp only [zero_add, Real.sign_of_pos hb, one_mul] at hmap
  rw [stableSubMeasure, hmap, stableSubMeasure]
  have hs : ‖t ^ (2 / α)‖₊ * stableSubScale α 1 = stableSubScale α t := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg hb.le]
    exact (stableSubScale_mul hα0 hα2 ht).symm
  have hm : t ^ (2 / α) * stableSubLoc α 1 = stableSubLoc α t := by
    rw [stableSubLoc, stableSubLoc, stableSubScale_mul hα0 hα2 ht]; ring
  rw [hs, hm]

theorem stableSubMeasure_Iio_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ) :
    stableSubMeasure α t (Iio 0) = 0 := by
  by_cases ht : 0 < t
  · have hsupp : (stableSubMeasure α t).support = Ici 0 := by
      rw [stableSubMeasure,
        TauCeti.Probability.support_stableMeasure_one_of_lt_one ⟨by linarith, by linarith⟩
          (stableSubScale_pos hα0 hα2 ht),
        stableS1Location_stableSub hα2]
    refine measure_mono_null (fun x hx ↦ ?_) Measure.measure_compl_support
    rw [hsupp, mem_compl_iff, mem_Ici, not_le]
    exact hx
  · rw [stableSubMeasure_of_nonpos hα0 hα2 (not_lt.mp ht), Measure.dirac_apply' _ measurableSet_Iio]
    simp

/-- Characteristic exponent $\psi_\alpha(u)$ of the unit-time one-sided $(\alpha / 2)$-stable
subordinator, satisfying $\widehat{\mu_{\alpha, t}}(u) = \exp(t \psi_\alpha(u))$ for $t \ge 0$. -/
noncomputable def stableSubCharExp (α u : ℝ) : ℂ :=
  ((-(Real.cos (Real.pi * (α / 2) / 2) * |u| ^ (α / 2)) : ℝ) : ℂ) +
    (((Real.sign u * (Real.cos (Real.pi * (α / 2) / 2) * |u| ^ (α / 2)) *
      Real.tan (Real.pi * (α / 2) / 2) : ℝ) : ℂ) * Complex.I)

@[simp]
lemma stableSubCharExp_zero {α : ℝ} (hα0 : 0 < α) : stableSubCharExp α 0 = 0 := by
  simp [stableSubCharExp, Real.zero_rpow (by linarith : α / 2 ≠ 0)]

theorem charFun_stableSubMeasure_eq_exp {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 ≤ t) (u : ℝ) :
    charFun (stableSubMeasure α t) u = Complex.exp ((t : ℂ) * stableSubCharExp α u) := by
  rw [stableSubMeasure,
    TauCeti.Probability.charFun_stableMeasure ⟨by linarith, by linarith⟩ (by simp) _ _ u,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      (by linarith) (by linarith),
    stableS1Location_stableSub hα2]
  have habs : |(stableSubScale α t : ℝ) * u| ^ (α / 2) =
      t * Real.cos (Real.pi * (α / 2) / 2) * |u| ^ (α / 2) := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
      Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg u),
      stableSubScale_rpow hα0 hα2 ht]
  congr 1
  rw [habs, stableSubCharExp]
  simp only [zero_mul, zero_add, one_mul]
  push_cast
  ring

theorem continuous_charFun_stableSubMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : ℝ) :
    Continuous (fun t : ℝ ↦ charFun (stableSubMeasure α t) u) := by
  have heq : (fun t : ℝ ↦ charFun (stableSubMeasure α t) u) = fun t ↦
      Complex.exp (((max t 0 : ℝ) : ℂ) * stableSubCharExp α u) := by
    ext t
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht, charFun_stableSubMeasure_eq_exp hα0 hα2 ht u]
    · rw [max_eq_right (not_le.mp ht).le, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        stableSubMeasure_of_nonpos hα0 hα2 (not_le.mp ht).le, charFun_dirac]
      simp
  rw [heq]
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul continuous_const)

lemma stableSubDensity_of_nonpos_left (α : ℝ) {t : ℝ} (ht : t ≤ 0) (s : ℝ) :
    stableSubDensity α t s = 0 := by
  simp [stableSubDensity, not_lt.mpr ht]

@[simp]
lemma stableSubDensity_zero_left (α s : ℝ) : stableSubDensity α 0 s = 0 :=
  stableSubDensity_of_nonpos_left α le_rfl s

lemma stableSubDensity_nonneg (α t s : ℝ) : 0 ≤ stableSubDensity α t s := by
  by_cases ht : 0 < t
  · simp only [stableSubDensity, ht, ↓reduceIte]
    exact TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ _
  · simp [stableSubDensity, ht]

lemma stableSubDensity_pos_iff {α t s : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    0 < stableSubDensity α t s ↔ 0 < s := by
  simp only [stableSubDensity, ht, ↓reduceIte]
  rw [TauCeti.Probability.stablePDFReal_one_pos_iff_of_lt_one ⟨by linarith, by linarith⟩
    (stableSubScale_pos hα0 hα2 ht), stableS1Location_stableSub hα2]

lemma stableSubDensity_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ)
    {s : ℝ} (hs : s ≤ 0) : stableSubDensity α t s = 0 := by
  by_cases ht : 0 < t
  · exact le_antisymm (not_lt.mp fun hpos ↦
      (not_lt.mpr hs) ((stableSubDensity_pos_iff hα0 hα2 ht).mp hpos))
      (stableSubDensity_nonneg α t s)
  · exact stableSubDensity_of_nonpos_left α (not_lt.mp ht) s

@[simp]
lemma stableSubDensity_zero_right {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (t : ℝ) :
    stableSubDensity α t 0 = 0 :=
  stableSubDensity_of_nonpos_right hα0 hα2 t le_rfl

lemma stableSubDensity_le {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) (s : ℝ) :
    stableSubDensity α t s ≤
      Real.Gamma (α / 2)⁻¹ / (Real.pi * (α / 2) * stableSubScale α t) := by
  let _ := hα2
  simp only [stableSubDensity, ht, ↓reduceIte]
  exact TauCeti.Probability.stablePDFReal_le (by positivity) 1 (stableSubScale α t) _ _

theorem continuous_stableSubDensity (α t : ℝ) : Continuous (stableSubDensity α t) := by
  by_cases ht : 0 < t
  · have h : stableSubDensity α t =
        TauCeti.Probability.stablePDFReal (α / 2) 1 (stableSubScale α t) (stableSubLoc α t) :=
      funext fun s ↦ by simp [stableSubDensity, ht]
    rw [h]
    exact TauCeti.Probability.continuous_stablePDFReal _ _ _ _
  · have h0 : stableSubDensity α t = fun _ ↦ 0 := funext fun s ↦ by simp [stableSubDensity, ht]
    rw [h0]; exact continuous_const

theorem measurable_stableSubDensity (α t : ℝ) : Measurable (stableSubDensity α t) :=
  (continuous_stableSubDensity α t).measurable

theorem measurable_uncurry_stableSubDensity {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (stableSubDensity α)) := by
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
  exact TauCeti.Probability.measurable_uncurry_stablePDFReal.comp
    (measurable_const.prodMk (measurable_const.prodMk
      (((continuous_stableSubScale hα0 hα2).measurable.comp measurable_fst).prodMk
        (((continuous_stableSubLoc hα0 hα2).measurable.comp measurable_fst).prodMk
          measurable_snd))))

theorem integrable_stableSubDensity (α t : ℝ) : Integrable (stableSubDensity α t) := by
  by_cases ht : 0 < t
  · have h : stableSubDensity α t =
        TauCeti.Probability.stablePDFReal (α / 2) 1 (stableSubScale α t) (stableSubLoc α t) :=
      funext fun s ↦ by simp [stableSubDensity, ht]
    rw [h]
    exact TauCeti.Probability.integrable_stablePDFReal _ _ _ _
  · have h0 : stableSubDensity α t = fun _ ↦ 0 := funext fun s ↦ by simp [stableSubDensity, ht]
    rw [h0]; exact integrable_zero _ _ _

theorem integrableOn_stableSubDensity (α t : ℝ) :
    IntegrableOn (stableSubDensity α t) (Ioi 0) volume :=
  (integrable_stableSubDensity α t).integrableOn

theorem setIntegral_eq_integral_of_stableSubDensity {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : ℝ → ℝ) :
    ∫ s in Ioi 0, f s * stableSubDensity α t s = ∫ s, f s * stableSubDensity α t s := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases hs : 0 < s
  · simp [hs]
  · simp [hs, stableSubDensity_of_nonpos_right hα0 hα2 t (not_lt.mp hs)]

theorem integral_stableSubMeasure_eq_setIntegral {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ s, f s ∂(stableSubMeasure α t) = ∫ s in Ioi 0, f s * stableSubDensity α t s := by
  rw [stableSubMeasure_eq_withDensity hα0 hα2 ht,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_stableSubDensity α t).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_stableSubDensity hα0 hα2 f]
  congr 1; ext s
  rw [ENNReal.toReal_ofReal (stableSubDensity_nonneg α t s), smul_eq_mul, mul_comm]

theorem setIntegral_stableSubDensity_Ioi {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) :
    ∫ s in Ioi 0, stableSubDensity α t s = 1 := by
  let _ := isProbabilityMeasure_stableSubMeasure hα0 hα2 t
  have h := integral_stableSubMeasure_eq_setIntegral hα0 hα2 ht (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h
  exact h.symm

theorem laplace_stableSubDensity {α t u : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hu : 0 ≤ u) :
    ∫ s in Ioi 0, Real.exp (-(u * s)) * stableSubDensity α t s =
      Real.exp (-(t * u ^ (α / 2))) := by
  have hmgf := TauCeti.Probability.mgf_id_stableMeasure_eq_exp_integral
    (α := α / 2) (β := 1) (s := stableSubScale α t) (m := stableSubLoc α t) (t := -u)
    ⟨by linarith, by linarith⟩ (by simp) (by linarith)
  have hint := TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
    (α := α / 2) (β := 1) (t := (stableSubScale α t : ℝ) * (-u))
    ⟨by linarith, by linarith⟩ (by linarith) (by simp)
    (by rw [one_mul]; exact mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (by linarith))
  have hcos : 0 < Real.cos (Real.pi * (α / 2) / 2) := cos_pi_half_alpha_div_two_pos hα0 hα2
  have hlhs : mgf id (stableSubMeasure α t) (-u) =
      ∫ s in Ioi 0, Real.exp (-(u * s)) * stableSubDensity α t s := by
    rw [mgf, integral_stableSubMeasure_eq_setIntegral hα0 hα2 ht]
    congr 1; ext s; simp [neg_mul]
  rw [← hlhs, stableSubMeasure, hmgf, hint]
  congr 1
  have habs : |(stableSubScale α t : ℝ) * -u| = (stableSubScale α t : ℝ) * u := by
    rw [abs_mul, abs_neg, abs_of_nonneg (NNReal.coe_nonneg _), abs_of_nonneg hu]
  rw [habs, Real.mul_rpow (NNReal.coe_nonneg _) hu,
    stableSubScale_rpow hα0 hα2 ht.le, stableSubLoc]
  have hcancel : t * Real.cos (Real.pi * (α / 2) / 2) * u ^ (α / 2) /
      Real.cos (Real.pi * (α / 2) / 2) = t * u ^ (α / 2) := by
    rw [mul_right_comm, mul_div_cancel_right₀ _ hcos.ne']
  rw [hcancel]
  ring

theorem stableSubDensity_convolution {α t₁ t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (u : ℝ) :
    ∫ s, stableSubDensity α t₁ s * stableSubDensity α t₂ (u - s) =
      stableSubDensity α (t₁ + t₂) u := by
  have hconv := congr_fun
    (TauCeti.Probability.stablePDFReal_convolution_stablePDFReal_of_eq
      (α := α / 2) (β₁ := 1) (β₂ := 1) (β := 1)
      (s₁ := stableSubScale α t₁) (s₂ := stableSubScale α t₂) (s := stableSubScale α (t₁ + t₂))
      (m₁ := stableSubLoc α t₁) (m₂ := stableSubLoc α t₂) (m := stableSubLoc α (t₁ + t₂))
      ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num)
      (stableSubScale_pos hα0 hα2 ht₁) (stableSubScale_pos hα0 hα2 ht₂)
      (by
        rw [stableSubScale_rpow hα0 hα2 (add_pos ht₁ ht₂).le,
          stableSubScale_rpow hα0 hα2 ht₁.le, stableSubScale_rpow hα0 hα2 ht₂.le]; ring)
      (by
        simp only [one_mul]
        rw [stableSubScale_rpow hα0 hα2 (add_pos ht₁ ht₂).le,
          stableSubScale_rpow hα0 hα2 ht₁.le, stableSubScale_rpow hα0 hα2 ht₂.le]; ring)
      (by simp [stableS1Location_stableSub hα2])) u
  rw [convolution_def] at hconv
  simpa only [stableSubDensity, ht₁, ht₂, add_pos ht₁ ht₂, ↓reduceIte,
    ContinuousLinearMap.mul_apply'] using hconv

private lemma integrableOn_comp_mul_right_Ioi {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun u : ℝ ↦ f (u * c)) (Ioi 0) volume := by
  have hind : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator f (u * c)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hf).comp_mul_right' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hind.congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos hu hc]
  · have huc : ¬ 0 < u * c := fun h ↦ hu ((mul_pos_iff_of_pos_right hc).mp h)
    simp [hu, huc]

private lemma rpow_neg_eq_gamma_inv_mul_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s ^ (-r) = (Real.Gamma r)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) := by
  have hΓ : Real.Gamma r = ∫ w in Ioi (0 : ℝ), Real.exp (-w) * w ^ (r - 1) :=
    Real.Gamma_eq_integral hr
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) 0 hs
  simp only [zero_mul, smul_eq_mul] at hchg
  have hpull : ∫ u in Ioi (0 : ℝ), (u * s) ^ (r - 1) * Real.exp (-(u * s)) =
      s ^ (r - 1) * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow hu.le hs.le]; ring
  rw [hpull] at hchg
  have hΓ' : ∫ w in Ioi (0 : ℝ), w ^ (r - 1) * Real.exp (-w) = Real.Gamma r := by
    rw [hΓ]; refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
  rw [hΓ'] at hchg
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hs_pow : s ^ (-r) = s⁻¹ * (s ^ (r - 1))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
  rw [hs_pow]
  have hsr : s ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hval : ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * s)) =
      (s ^ (r - 1))⁻¹ * (s⁻¹ * Real.Gamma r) := by
    rw [← hchg, inv_mul_cancel_left₀ hsr]
  rw [hval]
  field_simp [hΓpos.ne', hs.ne', hsr]

theorem integrableOn_rpow_neg_mul_stableSubDensity {α t r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-r) * stableSubDensity α t s) (Ioi 0) volume := by
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hmeas : Measurable (fun s : ℝ ↦ s ^ (-r) * stableSubDensity α t s) :=
    (measurable_id.pow_const (-r)).mul (measurable_stableSubDensity α t)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 ^ (r - 1) * Real.exp (-(p.2 * p.1)) * stableSubDensity α t p.1)) := by
    refine Measurable.ennreal_ofReal ?_
    exact ((measurable_snd.pow_const (r - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      ((measurable_stableSubDensity α t).comp measurable_fst)
  have hmeas_inner : Measurable (fun s : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(u * s)) * stableSubDensity α t s)) :=
    hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hnorm : ∫⁻ s in Ioi (0 : ℝ), ‖s ^ (-r) * stableSubDensity α t s‖ₑ =
      ENNReal.ofReal (Real.Gamma r)⁻¹ *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(u * s)) * stableSubDensity α t s) := by
    rw [← lintegral_const_mul _ hmeas_inner]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hnn : 0 ≤ s ^ (-r) * stableSubDensity α t s :=
      mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α t s)
    rw [Real.eNorm_eq_ofReal hnn, rpow_neg_eq_gamma_inv_mul_integral hr hs]
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u * s))) (Ioi 0) volume := by
      have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) (Ioi 0) volume := by
        simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r - 1)
          (by linarith) one_pos
      have h1 := integrableOn_comp_mul_right_Ioi hs h0
      refine IntegrableOn.congr_fun (h1.const_mul (s ^ (r - 1))⁻¹) (fun u hu ↦ ?_) measurableSet_Ioi
      rw [Real.mul_rpow hu.le hs.le]
      have hsr : s ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp [hsr]
    have hmul_int := hint_u.mul_const (stableSubDensity α t s)
    rw [mul_assoc, ← integral_mul_const,
      ENNReal.ofReal_mul (inv_nonneg.mpr hΓpos.le),
      ofReal_integral_eq_lintegral_ofReal hmul_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
            (stableSubDensity_nonneg α t s))]
  rw [hnorm]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  have heval : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(u * s)) * stableSubDensity α t s)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(t * u ^ (α / 2)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_s : Measurable (fun s : ℝ ↦
        Real.exp (-(u * s)) * stableSubDensity α t s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity α t)
    have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-(u * s)) * stableSubDensity α t s)
        (Ioi 0) volume := by
      refine (integrableOn_stableSubDensity α t).mono' hm_s.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α t s))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg α t s)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hs.le]))
    have hmul : ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(u * s)) * stableSubDensity α t s) =
        ENNReal.ofReal (u ^ (r - 1)) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(u * s)) * stableSubDensity α t s) := by
      rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α t s)),
      laplace_stableSubDensity hα0 hα2 ht hu.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  rw [heval]
  have houter : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(t * u ^ (α / 2))))
      (Ioi 0) volume := by
    have h0 := integrableOn_rpow_mul_exp_neg_rpow (p := α / 2) (s := r - 1)
      (by linarith) (by linarith)
    set c : ℝ := t ^ (2 / α)
    have hc : 0 < c := Real.rpow_pos_of_pos ht _
    have h1 := integrableOn_comp_mul_right_Ioi hc h0
    refine IntegrableOn.congr_fun (h1.const_mul (c ^ (r - 1))⁻¹) (fun u hu ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow hu.le hc.le, Real.mul_rpow hu.le hc.le]
    have hca : c ^ (α / 2) = t := by
      dsimp [c]; rw [← Real.rpow_mul ht.le]; have : 2 / α * (α / 2) = 1 := by field_simp [hα0.ne']
      rw [this, Real.rpow_one]
    have hcr : c ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [hca, mul_comm (u ^ (α / 2)) t]
    field_simp [hcr]
  have hfin := houter.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  refine lt_of_le_of_lt (lintegral_mono_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)) hfin
  rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)]

end StableSubordinator

end ProbabilityTheory
