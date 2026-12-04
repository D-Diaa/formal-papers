/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Normal-Product Probability Distributions

Defines the Wishart–Bartlett (1932) normal-product distribution and the distribution of a sum of
`m` independent identically distributed normal products via the modified Bessel function of the
second kind `Real.besselK`, together with their density API, normal–chi-squared scale mixture
representation, characteristic function, convolution additivity, moments, variance, and central
limit theorem.

## Main definitions

* `ProbabilityTheory.normalProductSumPDFReal`: real-valued probability density function of the sum
  of `m` i.i.d. centered normal products with scale `s > 0`, given for `0 < m`, `0 < s`, and
  `x ≠ 0` by
  `(|x| / 2) ^ ((m - 1) / 2) * K_{(m - 1) / 2}(|x| / s) / (s ^ ((m + 1) / 2) * √π * Γ (m / 2))`
  and `0` elsewhere.
* `ProbabilityTheory.normalProductSumPDF`: `ℝ≥0∞`-valued density
  `ENNReal.ofReal ∘ normalProductSumPDFReal`.
* `ProbabilityTheory.normalProductSumMeasure`: the measure
  `volume.withDensity (normalProductSumPDF m s)`.
* `ProbabilityTheory.normalProductMeasure`: the single normal-product law
  `normalProductSumMeasure 1 s`.

## Main results

* `ProbabilityTheory.map_mul_sqrt_gaussianReal_prod_chiSquaredMeasure`: normal–chi-squared mixture
  representation for `normalProductSumMeasure m s`.
* `ProbabilityTheory.isProbabilityMeasure_normalProductSumMeasure` and
  `ProbabilityTheory.hasPDF_normalProductSumMeasure`: probability measure and Lebesgue density
  properties.
* `ProbabilityTheory.charFun_normalProductSumMeasure`: characteristic function
  `(1 + s ^ 2 * t ^ 2) ^ (-m / 2)`.
* `ProbabilityTheory.hasLaw_mul_gaussianReal` and `ProbabilityTheory.hasLaw_sum_mul_gaussianReal`:
  distributional identification for a product `U * V` and a finite sum `∑ μ, U μ * V μ` of
  independent centered Gaussian variables.
* `ProbabilityTheory.integral_id_normalProductSumMeasure`,
  `ProbabilityTheory.integral_sq_normalProductSumMeasure`, and
  `ProbabilityTheory.variance_id_normalProductSumMeasure`: zero mean and variance `m * s ^ 2`.
* `ProbabilityTheory.tendstoInDistribution_normalized_normalProductSum`: Gaussian central limit
  theorem for normalized sums of i.i.d. normal-product variables.

J. Wishart and M. S. Bartlett, *The distribution of second order moment statistics in a normal
system*, Proc. Cambridge Philos. Soc. 28(4), 1932, 455–459.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section DensityAndMeasure

/-- Real-valued probability density function of the sum of `m` independent centered normal
products with common product scale `s > 0`. -/
noncomputable def normalProductSumPDFReal (m : ℕ) (s x : ℝ) : ℝ :=
  if 0 < m ∧ 0 < s ∧ x ≠ 0 then
    (|x| / 2) ^ (((m : ℝ) - 1) / 2) * Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) /
      (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2))
  else 0

/-- Definitional unfolding of `normalProductSumPDFReal`. -/
theorem normalProductSumPDFReal_def (m : ℕ) (s : ℝ) :
    normalProductSumPDFReal m s = fun x ↦
      if 0 < m ∧ 0 < s ∧ x ≠ 0 then
        (|x| / 2) ^ (((m : ℝ) - 1) / 2) * Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) /
          (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2))
      else 0 := by rfl

/-- Pointwise evaluation of `normalProductSumPDFReal`. -/
theorem normalProductSumPDFReal_apply (m : ℕ) (s x : ℝ) :
    normalProductSumPDFReal m s x =
      if 0 < m ∧ 0 < s ∧ x ≠ 0 then
        (|x| / 2) ^ (((m : ℝ) - 1) / 2) * Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) /
          (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2))
      else 0 := by rfl

/-- Nonnegativity of `normalProductSumPDFReal` for all parameters and arguments. -/
theorem normalProductSumPDFReal_nonneg (m : ℕ) (s x : ℝ) :
    0 ≤ normalProductSumPDFReal m s x := by
  rw [normalProductSumPDFReal_apply]
  split_ifs with h
  · rcases h with ⟨hm, hs, hx⟩
    have hax : 0 < |x| := abs_pos.mpr hx
    have hm2 : (0 : ℝ) < (m : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hm)
    have hK : 0 < Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) :=
      Real.besselK_pos _ (div_pos hax hs)
    have hG : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos hm2
    positivity
  · exact le_rfl

/-- Strict positivity of `normalProductSumPDFReal` for `0 < m`, `0 < s`, and `x ≠ 0`. -/
theorem normalProductSumPDFReal_pos {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) {x : ℝ}
    (hx : x ≠ 0) : 0 < normalProductSumPDFReal m s x := by
  rw [normalProductSumPDFReal_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨hm, hs, hx⟩).elim)]
  have hax : 0 < |x| := abs_pos.mpr hx
  have hm2 : (0 : ℝ) < (m : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hm)
  have hK : 0 < Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) :=
    Real.besselK_pos _ (div_pos hax hs)
  have hG : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos hm2
  positivity

/-- Evenness of `normalProductSumPDFReal`. -/
@[simp]
theorem normalProductSumPDFReal_neg (m : ℕ) (s x : ℝ) :
    normalProductSumPDFReal m s (-x) = normalProductSumPDFReal m s x := by
  simp only [normalProductSumPDFReal_apply, abs_neg, ne_eq, neg_eq_zero]

/-- At `m = 0`, `normalProductSumPDFReal` vanishes identically. -/
@[simp]
theorem normalProductSumPDFReal_zero_left (s x : ℝ) : normalProductSumPDFReal 0 s x = 0 := by
  simp [normalProductSumPDFReal_apply]

/-- For nonpositive scale `s ≤ 0`, `normalProductSumPDFReal` vanishes identically. -/
theorem normalProductSumPDFReal_of_nonpos_scale {m : ℕ} {s : ℝ} (hs : s ≤ 0) (x : ℝ) :
    normalProductSumPDFReal m s x = 0 := by
  simp [normalProductSumPDFReal_apply, not_lt.mpr hs]

/-- At `x = 0`, `normalProductSumPDFReal` evaluates to `0`. -/
@[simp]
theorem normalProductSumPDFReal_zero (m : ℕ) (s : ℝ) : normalProductSumPDFReal m s 0 = 0 := by
  simp [normalProductSumPDFReal_apply]

/-- Specialization of `normalProductSumPDFReal` to `m = 1`: `K_0(|x| / s) / (π * s)` for
`x ≠ 0`. -/
theorem normalProductSumPDFReal_one {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ≠ 0) :
    normalProductSumPDFReal 1 s x = Real.besselK 0 (|x| / s) / (Real.pi * s) := by
  rw [normalProductSumPDFReal_apply,
    ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨Nat.one_pos, hs, hx⟩).elim)]
  have h0 : (((1 : ℕ) : ℝ) - 1) / 2 = 0 := by norm_num
  have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have h2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h0, h1, h2, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one_half_eq,
    mul_assoc, Real.mul_self_sqrt Real.pi_pos.le, mul_comm s Real.pi]

/-- Continuity of `normalProductSumPDFReal m s` on `{0}ᶜ`. -/
theorem continuousOn_normalProductSumPDFReal (m : ℕ) (s : ℝ) :
    ContinuousOn (normalProductSumPDFReal m s) ({0}ᶜ) := by
  by_cases hms : 0 < m ∧ 0 < s
  · rcases hms with ⟨hm, hs⟩
    have heq : EqOn (normalProductSumPDFReal m s)
        (fun x ↦ (|x| / 2) ^ (((m : ℝ) - 1) / 2) *
            Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) /
          (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2)))
        ({0}ᶜ) := fun x hx ↦ by
      rw [normalProductSumPDFReal_apply,
        ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨hm, hs, by simpa using hx⟩).elim)]
    refine ContinuousOn.congr ?_ heq
    have hpow : ContinuousOn (fun x : ℝ ↦ (|x| / 2) ^ (((m : ℝ) - 1) / 2)) ({0}ᶜ) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_
      exact div_ne_zero (abs_ne_zero.mpr (by simpa using hx)) two_ne_zero
    have hK : ContinuousOn (fun x : ℝ ↦ Real.besselK (((m : ℝ) - 1) / 2) (|x| / s)) ({0}ᶜ) :=
      (Real.contDiffOn_besselK_Ioi _).continuousOn.comp
        (by fun_prop) fun x hx ↦ div_pos (abs_pos.mpr (by simpa using hx)) hs
    exact (hpow.mul hK).div_const _
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ ?_
    rw [normalProductSumPDFReal_apply, ite_eq_right_iff.mpr (fun h ↦ (hms ⟨h.1, h.2.1⟩).elim)]

/-- Measurability of `normalProductSumPDFReal m s`. -/
@[fun_prop]
theorem measurable_normalProductSumPDFReal (m : ℕ) (s : ℝ) :
    Measurable (normalProductSumPDFReal m s) :=
  measurable_of_continuousOn_compl_singleton 0 (continuousOn_normalProductSumPDFReal m s)

/-- Extended-nonnegative-real probability density function of the sum of `m` independent centered
normal products with scale `s > 0`. -/
noncomputable def normalProductSumPDF (m : ℕ) (s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalProductSumPDFReal m s x)

/-- Definitional unfolding of `normalProductSumPDF`. -/
theorem normalProductSumPDF_def (m : ℕ) (s : ℝ) :
    normalProductSumPDF m s = fun x ↦ ENNReal.ofReal (normalProductSumPDFReal m s x) := by rfl

/-- Pointwise evaluation of `normalProductSumPDF`. -/
theorem normalProductSumPDF_apply (m : ℕ) (s x : ℝ) :
    normalProductSumPDF m s x = ENNReal.ofReal (normalProductSumPDFReal m s x) := by rfl

/-- Converting `normalProductSumPDF m s x` back to `ℝ` recovers `normalProductSumPDFReal m s x`.
-/
@[simp]
theorem toReal_normalProductSumPDF (m : ℕ) (s x : ℝ) :
    (normalProductSumPDF m s x).toReal = normalProductSumPDFReal m s x := by
  rw [normalProductSumPDF_apply, ENNReal.toReal_ofReal (normalProductSumPDFReal_nonneg m s x)]

/-- Evenness of `normalProductSumPDF`. -/
@[simp]
theorem normalProductSumPDF_neg (m : ℕ) (s x : ℝ) :
    normalProductSumPDF m s (-x) = normalProductSumPDF m s x := by
  simp [normalProductSumPDF_apply]

/-- Measurability of `normalProductSumPDF m s`. -/
@[fun_prop]
theorem measurable_normalProductSumPDF (m : ℕ) (s : ℝ) :
    Measurable (normalProductSumPDF m s) :=
  (measurable_normalProductSumPDFReal m s).ennreal_ofReal

/-- Distribution of the sum of `m` independent centered normal products with common scale `s > 0`.
-/
noncomputable def normalProductSumMeasure (m : ℕ) (s : ℝ) : Measure ℝ :=
  volume.withDensity (normalProductSumPDF m s)

/-- Definitional unfolding of `normalProductSumMeasure`. -/
theorem normalProductSumMeasure_def (m : ℕ) (s : ℝ) :
    normalProductSumMeasure m s = volume.withDensity (normalProductSumPDF m s) := by rfl

/-- Distribution of a single centered normal product with scale `s > 0`. -/
noncomputable def normalProductMeasure (s : ℝ) : Measure ℝ :=
  normalProductSumMeasure 1 s

/-- Definitional unfolding of `normalProductMeasure`. -/
theorem normalProductMeasure_def (s : ℝ) :
    normalProductMeasure s = normalProductSumMeasure 1 s := by rfl

/-- At `m = 0`, `normalProductSumMeasure` is the zero measure. -/
@[simp]
theorem normalProductSumMeasure_zero_left (s : ℝ) : normalProductSumMeasure 0 s = 0 := by
  rw [normalProductSumMeasure_def]
  have h0 : normalProductSumPDF 0 s = 0 := funext fun x ↦ by simp [normalProductSumPDF_apply]
  rw [h0, withDensity_zero]

/-- For nonpositive scale `s ≤ 0`, `normalProductSumMeasure` is the zero measure. -/
theorem normalProductSumMeasure_of_nonpos_scale {m : ℕ} {s : ℝ} (hs : s ≤ 0) :
    normalProductSumMeasure m s = 0 := by
  rw [normalProductSumMeasure_def]
  have h0 : normalProductSumPDF m s = 0 := funext fun x ↦ by
    rw [normalProductSumPDF_apply, normalProductSumPDFReal_of_nonpos_scale hs, ENNReal.ofReal_zero,
      Pi.zero_apply]
  rw [h0, withDensity_zero]

/-- `normalProductSumMeasure m s` is sigma-finite for all parameters. -/
instance instSigmaFiniteNormalProductSumMeasure (m : ℕ) (s : ℝ) :
    SigmaFinite (normalProductSumMeasure m s) := by
  rw [normalProductSumMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun x ↦ by
    rw [normalProductSumPDF_apply]
    exact ENNReal.ofReal_ne_top

/-- `normalProductSumMeasure m s` gives zero mass to singletons. -/
instance instNullSingletonClassNormalProductSumMeasure (m : ℕ) (s : ℝ) :
    NullSingletonClass (normalProductSumMeasure m s) := by
  rw [normalProductSumMeasure_def]
  infer_instance

/-- Integrability transfer for `normalProductSumMeasure m s`. -/
theorem integrable_normalProductSumMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) (s : ℝ) {g : ℝ → E} :
    Integrable g (normalProductSumMeasure m s) ↔
      Integrable fun x ↦ normalProductSumPDFReal m s x • g x := by
  rw [normalProductSumMeasure_def, normalProductSumPDF_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_normalProductSumPDFReal m s).aemeasurable
    (ae_of_all _ (normalProductSumPDFReal_nonneg m s))

/-- Integral transfer for `normalProductSumMeasure m s`. -/
theorem integral_normalProductSumMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (s : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂normalProductSumMeasure m s = ∫ x, normalProductSumPDFReal m s x • g x := by
  rw [normalProductSumMeasure_def, normalProductSumPDF_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_normalProductSumPDFReal m s).aemeasurable
    (ae_of_all _ (normalProductSumPDFReal_nonneg m s)) g

end DensityAndMeasure

section MixtureRepresentation

private lemma bessel_kernel_integrableOn_and_integral {m : ℕ} {s x : ℝ} (hs : 0 < s) (hx : x ≠ 0) :
    IntegrableOn
        (fun w : ℝ ↦
          w ^ (((m : ℝ) - 1) / 2 - 1) * Real.exp (-w / 2 - x ^ 2 / (2 * s ^ 2 * w))) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ),
          w ^ (((m : ℝ) - 1) / 2 - 1) * Real.exp (-w / 2 - x ^ 2 / (2 * s ^ 2 * w)) =
        2 * (|x| / s) ^ (((m : ℝ) - 1) / 2) * Real.besselK (((m : ℝ) - 1) / 2) (|x| / s) := by
  set ν : ℝ := ((m : ℝ) - 1) / 2
  set c : ℝ := |x| / s
  have hc : 0 < c := div_pos (abs_pos.mpr hx) hs
  let f : ℝ → ℝ := fun w ↦ w ^ (ν - 1) * Real.exp (-w / 2 - x ^ 2 / (2 * s ^ 2 * w))
  let g : ℝ → ℝ := fun u ↦ u ^ (ν - 1) * Real.exp (-(c / 2) * (u + u⁻¹))
  have hg_int : IntegrableOn g (Ioi 0) := Real.integrableOn_bassetMacdonald ν hc
  have hcomp : ∀ u ∈ Ioi (0 : ℝ), f (c * u) = c ^ (ν - 1) * g u := fun u hu ↦ by
    dsimp only [f, g]
    have hexp : -(c * u) / 2 - x ^ 2 / (2 * s ^ 2 * (c * u)) = -(c / 2) * (u + u⁻¹) := by
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hsq]
      dsimp only [c]
      field_simp [hs.ne', (abs_pos.mpr hx).ne', hu.ne']
      ring
    rw [Real.mul_rpow hc.le hu.le, hexp]
    ring
  have hf_comp_int : IntegrableOn (fun u ↦ f (c * u)) (Ioi 0) :=
    IntegrableOn.congr_fun (hg_int.const_mul (c ^ (ν - 1)))
      (fun u hu ↦ (hcomp u hu).symm) measurableSet_Ioi
  have hf_int : IntegrableOn f (Ioi 0) := by
    simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff f 0 hc).mp hf_comp_int
  refine ⟨hf_int, ?_⟩
  have hsub := integral_comp_mul_left_Ioi' f 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi hcomp, integral_const_mul]
  have hb := Real.besselK_eq_basset_integral ν hc
  have hpow : c * c ^ (ν - 1) = c ^ ν := by
    conv_rhs => rw [show ν = 1 + (ν - 1) by ring, Real.rpow_add hc, Real.rpow_one]
  calc
    c * (c ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), g u)
        = (c * c ^ (ν - 1)) * (2 * Real.besselK ν c) := by
          dsimp only [g]
          rw [hb]
          ring
    _ = 2 * c ^ ν * Real.besselK ν c := by rw [hpow]; ring

private lemma lintegral_Ioi_chiSquared_gaussian_eq {m : ℕ} {s x : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hx : x ≠ 0) :
    ∫⁻ w in Ioi (0 : ℝ),
        TauCeti.Probability.chiSquaredPDF m w *
          gaussianPDF 0 (w.toNNReal * .mk (s ^ 2) (sq_nonneg s)) x =
      normalProductSumPDF m s x := by
  set ν : ℝ := ((m : ℝ) - 1) / 2
  set C : ℝ := (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) * Real.sqrt (2 * Real.pi) * s)⁻¹
  let f : ℝ → ℝ := fun w ↦ w ^ (ν - 1) * Real.exp (-w / 2 - x ^ 2 / (2 * s ^ 2 * w))
  have hC : 0 ≤ C := by positivity
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hf_int, hf_eval⟩ := bessel_kernel_integrableOn_and_integral (m := m) hs hx
  have hcongr : EqOn
      (fun w ↦ TauCeti.Probability.chiSquaredPDF m w *
        gaussianPDF 0 (w.toNNReal * .mk (s ^ 2) (sq_nonneg s)) x)
      (fun w ↦ ENNReal.ofReal (C * f w)) (Ioi 0) := fun w (hw : 0 < w) ↦ by
    dsimp only
    rw [TauCeti.Probability.chiSquaredPDF_of_nonneg hw.le, gaussianPDF_def, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal w hw.le]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsqrt : Real.sqrt (2 * Real.pi * (w * s ^ 2)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt w * s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hw.le, Real.sqrt_sq hs.le]
      ring
    have hw_pow : w ^ ((m : ℝ) / 2 - 1) * (Real.sqrt w)⁻¹ = w ^ (ν - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hw.le, ← Real.rpow_add hw]
      congr 1
      dsimp only [ν]
      ring
    have hexp : Real.exp (-w / 2) * Real.exp (-x ^ 2 / (2 * (w * s ^ 2))) =
        Real.exp (-w / 2 - x ^ 2 / (2 * s ^ 2 * w)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hw.ne', hs.ne']
      ring
    calc
      w ^ ((m : ℝ) / 2 - 1) * Real.exp (-w / 2) / (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2)) *
          ((Real.sqrt (2 * Real.pi * (w * s ^ 2)))⁻¹ *
            Real.exp (-x ^ 2 / (2 * (w * s ^ 2))))
          = C * (w ^ ((m : ℝ) / 2 - 1) * (Real.sqrt w)⁻¹) *
              (Real.exp (-w / 2) * Real.exp (-x ^ 2 / (2 * (w * s ^ 2)))) := by
            rw [hsqrt]
            dsimp only [C]
            have h2m : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
            have hGm : Real.Gamma ((m : ℝ) / 2) ≠ 0 :=
              (Real.Gamma_pos_of_pos (half_pos hm_real)).ne'
            have hsqp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsqw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
            field_simp
      _ = C * f w := by rw [hw_pow, hexp]; dsimp only [f]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun w ↦ C * f w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_int.const_mul C) hf_nn, integral_const_mul,
    hf_eval]
  congr 1
  rw [normalProductSumPDFReal_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨hm, hs, hx⟩).elim)]
  have hax : 0 < |x| := abs_pos.mpr hx
  have h2pow : (2 : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt 2 = 2 * (2 : ℝ) ^ ν := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    conv_rhs =>
      rw [show (2 : ℝ) * (2 : ℝ) ^ ν = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ν by norm_num,
        ← Real.rpow_add two_pos]
    congr 1
    dsimp only [ν]
    ring
  have hspow : s * s ^ ν = s ^ (((m : ℝ) + 1) / 2) := by
    conv_lhs =>
      rw [show s * s ^ ν = s ^ (1 : ℝ) * s ^ ν by rw [Real.rpow_one], ← Real.rpow_add hs]
    congr 1
    dsimp only [ν]
    ring
  dsimp only [C]
  rw [Real.div_rpow hax.le zero_le_two, Real.div_rpow hax.le hs.le,
    Real.sqrt_mul zero_le_two]
  have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsν : s ^ ν ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hGm : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hm_real)).ne'
  have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs_m1 : s ^ (((m : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  calc
    (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) * (Real.sqrt 2 * Real.sqrt Real.pi) * s)⁻¹ *
        (2 * (|x| ^ ν / s ^ ν) * Real.besselK ν (|x| / s))
        = (2 * (|x| ^ ν * Real.besselK ν (|x| / s))) /
            ((2 ^ ((m : ℝ) / 2) * Real.sqrt 2) * (s * s ^ ν) * Real.sqrt Real.pi *
              Real.Gamma ((m : ℝ) / 2)) := by
          field_simp
    _ = (2 * (|x| ^ ν * Real.besselK ν (|x| / s))) /
            ((2 * 2 ^ ν) * s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi *
              Real.Gamma ((m : ℝ) / 2)) := by
          rw [h2pow, hspow]
    _ = |x| ^ ν / 2 ^ ν * Real.besselK ν (|x| / s) /
          (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2)) := by
          field_simp

/-- **Normal–chi-squared scale mixture representation**: if `Z ~ N(0, s ^ 2)` and `W ~ χ²_m` are
independent (`0 < m`, `0 < s`), then `Z * √W` has law `normalProductSumMeasure m s`. -/
theorem map_mul_sqrt_gaussianReal_prod_chiSquaredMeasure {m : ℕ} {s : ℝ} (hm : 0 < m)
    (hs : 0 < s) :
    ((gaussianReal 0 (.mk (s ^ 2) (sq_nonneg s))).prod
        (TauCeti.Probability.chiSquaredMeasure m)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2) =
      normalProductSumMeasure m s := by
  let v : ℝ≥0 := .mk (s ^ 2) (sq_nonneg s)
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure m) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm_real.le
  change ((gaussianReal 0 v).prod (TauCeti.Probability.chiSquaredMeasure m)).map
      (fun p : ℝ × ℝ ↦ p.1 * √p.2) = normalProductSumMeasure m s
  ext A hA
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A) :=
    (measurable_fst.mul measurable_snd.sqrt) hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply_symm hmeas_pre,
    TauCeti.Probability.chiSquaredMeasure_eq_withDensity hm_real,
    lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_chiSquaredPDF m)
      (measurable_measure_prodMk_right hmeas_pre)]
  simp only [Pi.mul_apply]
  have hIoi :
      ∫⁻ w, TauCeti.Probability.chiSquaredPDF m w *
          gaussianReal 0 v ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A)) =
        ∫⁻ w in Ioi (0 : ℝ), TauCeti.Probability.chiSquaredPDF m w *
          gaussianReal 0 v ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A)) := by
    have hae0 :
        (fun w ↦ TauCeti.Probability.chiSquaredPDF m w *
          gaussianReal 0 v ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A))) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun w ↦ TauCeti.Probability.chiSquaredPDF m w *
          gaussianReal 0 v
            ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A))) := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with w hw
      rcases lt_or_gt_of_ne hw with hw_lt | hw_gt
      · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hw_lt.le),
          TauCeti.Probability.chiSquaredPDF_of_neg hw_lt, zero_mul]
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hw_gt)]
    rw [lintegral_congr_ae hae0, lintegral_indicator measurableSet_Ioi]
  rw [hIoi]
  have hinner : EqOn
      (fun w ↦ TauCeti.Probability.chiSquaredPDF m w *
        gaussianReal 0 v ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A)))
      (fun w ↦ ∫⁻ x in A, TauCeti.Probability.chiSquaredPDF m w *
        gaussianPDF 0 (w.toNNReal * v) x)
      (Ioi 0) := fun w (hw : 0 < w) ↦ by
    dsimp only
    have hpre : (fun x : ℝ ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' A) =
        (fun z ↦ z * √w) ⁻¹' A := rfl
    have hvar : NNReal.mk ((√w) ^ 2) (sq_nonneg (√w)) = w.toNNReal := by
      ext1
      simp [Real.sq_sqrt hw.le, Real.coe_toNNReal w hw.le]
    have hv0 : v ≠ 0 := by
      intro hv
      have hcoe : s ^ 2 = 0 := congrArg NNReal.toReal hv
      exact hs.ne' (sq_eq_zero_iff.mp hcoe)
    have hvw : w.toNNReal * v ≠ 0 := mul_ne_zero (Real.toNNReal_pos.mpr hw).ne' hv0
    rw [hpre, ← Measure.map_apply (measurable_mul_const (√w)) hA,
      gaussianReal_map_mul_const (√w), mul_zero, hvar, gaussianReal_apply _ hvw A,
      ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      TauCeti.Probability.chiSquaredPDF m p.1 * gaussianPDF 0 (p.1.toNNReal * v) p.2) := by
    have hchi : Measurable (fun p : ℝ × ℝ ↦ TauCeti.Probability.chiSquaredPDF m p.1) :=
      (TauCeti.Probability.measurable_chiSquaredPDF m).comp measurable_fst
    have hvar : Measurable (fun p : ℝ × ℝ ↦ (p.1.toNNReal * v : ℝ≥0)) :=
      (measurable_real_toNNReal.comp measurable_fst).mul measurable_const
    have htriple : Measurable (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.1.toNNReal * v, p.2)) :=
      measurable_const.prodMk (hvar.prodMk measurable_snd)
    exact hchi.mul (measurable_uncurry_gaussianPDF.comp htriple)
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hae : ∀ᵐ x ∂(volume.restrict A),
      (∫⁻ w in Ioi (0 : ℝ), TauCeti.Probability.chiSquaredPDF m w *
        gaussianPDF 0 (w.toNNReal * v) x) =
      normalProductSumPDF m s x := by
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with x hx
    exact lintegral_Ioi_chiSquared_gaussian_eq hm hs hx
  rw [lintegral_congr_ae hae, normalProductSumMeasure_def, withDensity_apply _ hA]

/-- For `0 < m` and `0 < s`, `normalProductSumMeasure m s` is a probability measure. -/
theorem isProbabilityMeasure_normalProductSumMeasure {m : ℕ} {s : ℝ} (hm : 0 < m)
    (hs : 0 < s) : IsProbabilityMeasure (normalProductSumMeasure m s) := by
  have hm_real : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure m) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm_real
  rw [← map_mul_sqrt_gaussianReal_prod_chiSquaredMeasure hm hs]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- For `0 < s`, `normalProductMeasure s` is a probability measure. -/
theorem isProbabilityMeasure_normalProductMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (normalProductMeasure s) :=
  isProbabilityMeasure_normalProductSumMeasure Nat.one_pos hs

/-- For `0 < m` and `0 < s`, `normalProductSumPDF m s` integrates to `1`. -/
@[simp]
theorem lintegral_normalProductSumPDF_eq_one {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    ∫⁻ x, normalProductSumPDF m s x = 1 := by
  let _ := isProbabilityMeasure_normalProductSumMeasure hm hs
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← normalProductSumMeasure_def, measure_univ]

/-- For all parameters, `normalProductSumPDFReal m s` is Lebesgue integrable on `ℝ`. -/
theorem integrable_normalProductSumPDFReal (m : ℕ) (s : ℝ) :
    Integrable (normalProductSumPDFReal m s) := by
  by_cases hms : 0 < m ∧ 0 < s
  · refine ⟨(measurable_normalProductSumPDFReal m s).aestronglyMeasurable, ?_⟩
    have h : ∫⁻ y, ENNReal.ofReal (normalProductSumPDFReal m s y) = 1 := by
      simpa only [normalProductSumPDF_apply] using lintegral_normalProductSumPDF_eq_one hms.1 hms.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (normalProductSumPDFReal_nonneg m s)), h]
    exact ENNReal.one_lt_top
  · have h0 : normalProductSumPDFReal m s = 0 := funext fun x ↦ by
      rw [normalProductSumPDFReal_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hms ⟨h.1, h.2.1⟩).elim)]
      rfl
    rw [h0]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < m` and `0 < s`, `normalProductSumPDFReal m s` integrates to `1` over `ℝ`. -/
@[simp]
theorem integral_normalProductSumPDFReal {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    ∫ x, normalProductSumPDFReal m s x = 1 := by
  have h := lintegral_normalProductSumPDF_eq_one hm hs
  simp only [normalProductSumPDF_def] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normalProductSumPDFReal m s)
    (ae_of_all _ (normalProductSumPDFReal_nonneg m s)), ← ENNReal.ofReal_one] at h
  rwa [← ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (normalProductSumPDFReal_nonneg m s)) zero_le_one]

/-- The identity random variable on `(ℝ, normalProductSumMeasure m s)` has a Lebesgue density. -/
theorem hasPDF_normalProductSumMeasure (m : ℕ) (s : ℝ) :
    HasPDF id (normalProductSumMeasure m s) :=
  hasPDF_of_map_eq_withDensity aemeasurable_id (normalProductSumPDF m s)
    (measurable_normalProductSumPDF m s).aemeasurable
    (by rw [Measure.map_id, normalProductSumMeasure_def])

/-- The identity random variable on `(ℝ, normalProductMeasure s)` has a Lebesgue density. -/
theorem hasPDF_normalProductMeasure (s : ℝ) : HasPDF id (normalProductMeasure s) :=
  hasPDF_normalProductSumMeasure 1 s

/-- Any random variable with law `normalProductSumMeasure m s` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_normalProductSumMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℕ} {s : ℝ} (hX : HasLaw X (normalProductSumMeasure m s) P) :
    HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_normalProductSumPDF m s).aemeasurable
    (by simpa only [normalProductSumMeasure_def] using hX)

/-- The Lebesgue density of a random variable with law `normalProductSumMeasure m s` equals
`normalProductSumPDF m s` almost everywhere. -/
theorem pdf_eq_normalProductSumPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℕ} {s : ℝ} (hX : HasLaw X (normalProductSumMeasure m s) P) :
    pdf X P =ᵐ[volume] normalProductSumPDF m s :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_normalProductSumPDF m s).aemeasurable
    (by simpa only [normalProductSumMeasure_def] using hX)

/-- The Radon–Nikodym derivative of `normalProductSumMeasure m s` with respect to Lebesgue
measure equals `normalProductSumPDF m s` almost everywhere. -/
theorem rnDeriv_normalProductSumMeasure (m : ℕ) (s : ℝ) :
    (normalProductSumMeasure m s).rnDeriv volume =ᵐ[volume] normalProductSumPDF m s := by
  rw [normalProductSumMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_normalProductSumPDF m s)

end MixtureRepresentation

section CharacteristicFunctionAndSums

/-- **Characteristic function** of the sum of `m` independent centered normal products with common
scale `s > 0`: `φ(t) = (1 + s ^ 2 * t ^ 2) ^ (-m / 2)`. -/
@[simp]
theorem charFun_normalProductSumMeasure {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) (t : ℝ) :
    charFun (normalProductSumMeasure m s) t =
      (((1 + s ^ 2 * t ^ 2 : ℝ) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let v : ℝ≥0 := .mk (s ^ 2) (sq_nonneg s)
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure m) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm_real.le
  rw [← map_mul_sqrt_gaussianReal_prod_chiSquaredMeasure hm hs]
  change charFun (((gaussianReal 0 v).prod (TauCeti.Probability.chiSquaredMeasure m)).map
      (fun p : ℝ × ℝ ↦ p.1 * √p.2)) t = _
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * (p.1 * √p.2 : ℝ) * Complex.I))
      ((gaussianReal 0 v).prod (TauCeti.Probability.chiSquaredMeasure m)) := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hnorm : ‖Complex.exp (((t * (p.1 * √p.2) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (t * (p.1 * √p.2))
    simpa [Complex.ofReal_mul, mul_assoc] using hnorm.le
  rw [integral_prod_symm _ hint]
  have hinner (w : ℝ) :
      (∫ z : ℝ, Complex.exp ((t : ℂ) * (z * √w : ℝ) * Complex.I) ∂gaussianReal 0 v) =
        Complex.exp (-(((s ^ 2 * t ^ 2 / 2 * (√w) ^ 2 : ℝ) : ℂ))) := by
    have hchar : (∫ z : ℝ, Complex.exp ((t : ℂ) * (z * √w : ℝ) * Complex.I) ∂gaussianReal 0 v) =
        charFun (gaussianReal 0 v) (t * √w) := by
      rw [charFun_apply_real]
      congr 1
      ext z
      congr 1
      push_cast
      ring
    rw [hchar, charFun_gaussianReal]
    congr 1
    simp only [v, NNReal.coe_mk]
    push_cast
    ring
  simp_rw [hinner]
  have hae : (fun w : ℝ ↦ Complex.exp (-(((s ^ 2 * t ^ 2 / 2 * (√w) ^ 2 : ℝ) : ℂ))))
      =ᵐ[TauCeti.Probability.chiSquaredMeasure m]
      fun w : ℝ ↦ ((Real.exp (-(s ^ 2 * t ^ 2 / 2) * w) : ℝ) : ℂ) := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hm_real] with w hw
    rw [Real.sq_sqrt hw.le, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae hae, integral_complex_ofReal]
  have hmgf : (∫ w : ℝ, Real.exp (-(s ^ 2 * t ^ 2 / 2) * w)
      ∂TauCeti.Probability.chiSquaredMeasure m) =
      mgf id (TauCeti.Probability.chiSquaredMeasure m) (-(s ^ 2 * t ^ 2 / 2)) := rfl
  rw [hmgf, TauCeti.Probability.mgf_id_chiSquaredMeasure hm_real.le
    (by linarith [sq_nonneg (s * t)])]
  congr 2
  ring

/-- Characteristic function of a single centered normal product with scale `s > 0`:
`φ(t) = (1 + s ^ 2 * t ^ 2) ^ (-1 / 2)`. -/
@[simp]
theorem charFun_normalProductMeasure {s : ℝ} (hs : 0 < s) (t : ℝ) :
    charFun (normalProductMeasure s) t =
      (((1 + s ^ 2 * t ^ 2 : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [normalProductMeasure_def, charFun_normalProductSumMeasure Nat.one_pos hs t]
  norm_num

/-- Convolution additivity: the convolution of `normalProductSumMeasure m s` and
`normalProductSumMeasure n s` is `normalProductSumMeasure (m + n) s`. -/
theorem normalProductSumMeasure_conv_normalProductSumMeasure {m n : ℕ} {s : ℝ} (hm : 0 < m)
    (hn : 0 < n) (hs : 0 < s) :
    normalProductSumMeasure m s ∗ normalProductSumMeasure n s =
      normalProductSumMeasure (m + n) s := by
  let _ := isProbabilityMeasure_normalProductSumMeasure hm hs
  let _ := isProbabilityMeasure_normalProductSumMeasure hn hs
  let _ := isProbabilityMeasure_normalProductSumMeasure (Nat.add_pos_left hm n) hs
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_normalProductSumMeasure hm hs t,
    charFun_normalProductSumMeasure hn hs t,
    charFun_normalProductSumMeasure (Nat.add_pos_left hm n) hs t,
    ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  congr 2
  push_cast
  ring

/-- Characteristic function of the product `U * V` of two independent centered Gaussian random
variables `U ~ N(0, σU ^ 2)` and `V ~ N(0, σV ^ 2)`. -/
theorem charFun_map_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {σU σV : ℝ} (hUV : IndepFun U V P)
    (hU : HasLaw U (gaussianReal 0 (.mk (σU ^ 2) (sq_nonneg σU))) P)
    (hV : HasLaw V (gaussianReal 0 (.mk (σV ^ 2) (sq_nonneg σV))) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ U ω * V ω)) t =
      (((1 + (σU * σV) ^ 2 * t ^ 2 : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let vU : ℝ≥0 := .mk (σU ^ 2) (sq_nonneg σU)
  let vV : ℝ≥0 := .mk (σV ^ 2) (sq_nonneg σV)
  change HasLaw U (gaussianReal 0 vU) P at hU
  change HasLaw V (gaussianReal 0 vV) P at hV
  have hprod : P.map (fun ω ↦ (U ω, V ω)) = (gaussianReal 0 vU).prod (gaussianReal 0 vV) :=
    (hUV.hasLaw_prod hU hV).map_eq
  have hmap : P.map (fun ω ↦ U ω * V ω) =
      ((gaussianReal 0 vU).prod (gaussianReal 0 vV)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hU.aemeasurable.prodMk hV.aemeasurable)]
    rfl
  rw [hmap, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * (p.1 * p.2 : ℝ) * Complex.I))
      ((gaussianReal 0 vU).prod (gaussianReal 0 vV)) := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hnorm : ‖Complex.exp (((t * (p.1 * p.2) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (t * (p.1 * p.2))
    simpa [Complex.ofReal_mul, mul_assoc] using hnorm.le
  rw [integral_prod_symm _ hint]
  have hinner (y : ℝ) :
      (∫ x : ℝ, Complex.exp ((t : ℂ) * (x * y : ℝ) * Complex.I) ∂gaussianReal 0 vU) =
        ((Real.exp (-(σU ^ 2 * t ^ 2 / 2) * y ^ 2) : ℝ) : ℂ) := by
    have hchar : (∫ x : ℝ, Complex.exp ((t : ℂ) * (x * y : ℝ) * Complex.I) ∂gaussianReal 0 vU) =
        charFun (gaussianReal 0 vU) (t * y) := by
      rw [charFun_apply_real]
      congr 1
      ext x
      congr 1
      push_cast
      ring
    rw [hchar, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    simp only [vU, NNReal.coe_mk]
    push_cast
    ring
  simp_rw [hinner, integral_complex_ofReal]
  have hvV : (gaussianReal 0 vV) = (gaussianReal (0 : ℝ) 1).map (σV * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rw [hvV, integral_map (by fun_prop) (by fun_prop)]
  have hmgf : (∫ y : ℝ, Real.exp (-(σU ^ 2 * t ^ 2 / 2) * (σV * y) ^ 2) ∂gaussianReal 0 1) =
      mgf (fun y ↦ σV ^ 2 * y ^ 2) (gaussianReal 0 1) (-(σU ^ 2 * t ^ 2 / 2)) := by
    rw [mgf]
    congr 1
    ext y
    ring_nf
  rw [hmgf, TauCeti.Probability.mgf_mul_sq_gaussianReal
    (by linarith [sq_nonneg (σU * σV * t)])]
  congr 2
  · ring
  · ring

/-- A product `U * V` of independent centered Gaussian variables `U ~ N(0, σU ^ 2)` and
`V ~ N(0, σV ^ 2)` (`0 < σU`, `0 < σV`) has law `normalProductMeasure (σU * σV)`. -/
theorem hasLaw_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {σU σV : ℝ} (hσU : 0 < σU) (hσV : 0 < σV) (hUV : IndepFun U V P)
    (hU : HasLaw U (gaussianReal 0 (.mk (σU ^ 2) (sq_nonneg σU))) P)
    (hV : HasLaw V (gaussianReal 0 (.mk (σV ^ 2) (sq_nonneg σV))) P) :
    HasLaw (fun ω ↦ U ω * V ω) (normalProductMeasure (σU * σV)) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let _ : IsProbabilityMeasure (normalProductMeasure (σU * σV)) :=
    isProbabilityMeasure_normalProductMeasure (mul_pos hσU hσV)
  refine ⟨hU.aemeasurable.mul hV.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_map_mul_gaussianReal hUV hU hV t,
    charFun_normalProductMeasure (mul_pos hσU hσV) t]

/-- A finite sum of `m > 0` mutually independent normal-product variables with scale `s > 0` has
law `normalProductSumMeasure m s`. -/
theorem iIndepFun.hasLaw_sum_normalProductMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : Fin m → Ω → ℝ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) (hindep : iIndepFun X P)
    (hX : ∀ μ, HasLaw (X μ) (normalProductMeasure s) P) :
    HasLaw (fun ω ↦ ∑ μ : Fin m, X μ ω) (normalProductSumMeasure m s) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : IsProbabilityMeasure (normalProductSumMeasure m s) :=
    isProbabilityMeasure_normalProductSumMeasure hm hs
  refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hindep.charFun_map_fun_sum_eq_prod (fun μ ↦ (hX μ).aemeasurable), Finset.prod_apply]
  have hterm : ∀ μ : Fin m,
      charFun (P.map (X μ)) t = (((1 + s ^ 2 * t ^ 2 : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) :=
    fun μ ↦ by rw [(hX μ).map_eq, charFun_normalProductMeasure hs t]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    charFun_normalProductSumMeasure hm hs t]
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + s ^ 2 * t ^ 2)]
  congr 2
  ring

/-- A finite sum `∑ μ : Fin m, U μ * V μ` (`0 < m`) of mutually independent pairs `(U μ, V μ)`
with `U μ ⟂ᵢ V μ`, `U μ ~ N(0, σU ^ 2)`, and `V μ ~ N(0, σV ^ 2)` has law
`normalProductSumMeasure m (σU * σV)`. -/
theorem hasLaw_sum_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {U V : Fin m → Ω → ℝ} {σU σV : ℝ} (hm : 0 < m) (hσU : 0 < σU) (hσV : 0 < σV)
    (hpairs : iIndepFun (fun μ ω ↦ (U μ ω, V μ ω)) P) (hUV : ∀ μ, IndepFun (U μ) (V μ) P)
    (hU : ∀ μ, HasLaw (U μ) (gaussianReal 0 (.mk (σU ^ 2) (sq_nonneg σU))) P)
    (hV : ∀ μ, HasLaw (V μ) (gaussianReal 0 (.mk (σV ^ 2) (sq_nonneg σV))) P) :
    HasLaw (fun ω ↦ ∑ μ : Fin m, U μ ω * V μ ω) (normalProductSumMeasure m (σU * σV)) P := by
  have hindep_prod : iIndepFun (fun μ ω ↦ U μ ω * V μ ω) P :=
    hpairs.comp (fun _ (p : ℝ × ℝ) ↦ p.1 * p.2) fun _ ↦ measurable_fst.mul measurable_snd
  have hlaw_prod : ∀ μ : Fin m,
      HasLaw (fun ω ↦ U μ ω * V μ ω) (normalProductMeasure (σU * σV)) P :=
    fun μ ↦ hasLaw_mul_gaussianReal hσU hσV (hUV μ) (hU μ) (hV μ)
  exact hindep_prod.hasLaw_sum_normalProductMeasure hm (mul_pos hσU hσV) hlaw_prod

private lemma iIndepFun_pair_of_sum_elim {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {U V : Fin m → Ω → ℝ} (hindep : iIndepFun (Sum.elim U V) P)
    (hU : ∀ μ, AEMeasurable (U μ) P) (hV : ∀ μ, AEMeasurable (V μ) P) :
    iIndepFun (fun μ ω ↦ (U μ ω, V μ ω)) P := by
  classical
  let u' : Fin m → Ω → ℝ := fun μ ↦ (hU μ).mk (U μ)
  let v' : Fin m → Ω → ℝ := fun μ ↦ (hV μ).mk (V μ)
  have hu' : ∀ μ, U μ =ᵐ[P] u' μ := fun μ ↦ (hU μ).ae_eq_mk
  have hv' : ∀ μ, V μ =ᵐ[P] v' μ := fun μ ↦ (hV μ).ae_eq_mk
  have hcongr_sum : ∀ k, Sum.elim U V k =ᵐ[P] Sum.elim u' v' k := by
    rintro (μ | μ)
    · exact hu' μ
    · exact hv' μ
  have hindep' : iIndepFun (Sum.elim u' v') P := (iIndepFun_congr hcongr_sum).mp hindep
  have hpair_eq : ∀ μ, (fun ω ↦ (U μ ω, V μ ω)) =ᵐ[P] fun ω ↦ (u' μ ω, v' μ ω) := by
    intro μ
    filter_upwards [hu' μ, hv' μ] with ω h1 h2
    exact Prod.ext h1 h2
  refine (iIndepFun_congr hpair_eq).mpr ?_
  let π : Fin m → Set (Set Ω) := fun μ ↦
    Set.image2 (fun A B ↦ u' μ ⁻¹' A ∩ v' μ ⁻¹' B)
      {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
  have hpi : ∀ μ, IsPiSystem (π μ) := by
    intro μ s₁ hs₁ s₂ hs₂ _
    rcases hs₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
    rcases hs₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    refine ⟨A₁ ∩ A₂, show MeasurableSet (A₁ ∩ A₂) from hA₁.inter hA₂,
      B₁ ∩ B₂, show MeasurableSet (B₁ ∩ B₂) from hB₁.inter hB₂, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have hgen : ∀ μ,
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap (fun ω ↦ (u' μ ω, v' μ ω)) =
        MeasurableSpace.generateFrom (π μ) := by
    intro μ
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1
    ext S
    simp only [mem_image, mem_image2, Set.mem_ofPred_eq, π]
    constructor
    · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨A, hA, B, hB, rfl⟩
    · rintro ⟨A, hA, B, hB, rfl⟩
      exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  have hle : ∀ μ,
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap (fun ω ↦ (u' μ ω, v' μ ω)) ≤ mΩ :=
    fun μ ↦ ((hU μ).measurable_mk.prodMk (hV μ).measurable_mk).comap_le
  have hiIndepSets : iIndepSets π P := by
    intro S f hf
    choose A hA B hB hf_eq using fun μ (hμ : μ ∈ S) ↦ hf μ hμ
    have hA' : ∀ μ, MeasurableSet (if hμ : μ ∈ S then A μ hμ else Set.univ) := fun μ ↦ by
      split_ifs with hμ
      · exact hA μ hμ
      · exact MeasurableSet.univ
    have hB' : ∀ μ, MeasurableSet (if hμ : μ ∈ S then B μ hμ else Set.univ) := fun μ ↦ by
      split_ifs with hμ
      · exact hB μ hμ
      · exact MeasurableSet.univ
    let A₀ : Fin m → Set ℝ := fun μ ↦ if hμ : μ ∈ S then A μ hμ else Set.univ
    let B₀ : Fin m → Set ℝ := fun μ ↦ if hμ : μ ∈ S then B μ hμ else Set.univ
    let T : Finset (Fin m ⊕ Fin m) :=
      S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint (S.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      simp
    have hinter : (⋂ μ ∈ S, f μ) =
        ⋂ k ∈ T, Sum.elim u' v' k ⁻¹' (Sum.elim A₀ B₀ k) := by
      ext ω
      simp only [mem_iInter, mem_preimage, T, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h k hk
        rcases hk with ⟨μ, hμ, rfl⟩ | ⟨μ, hμ, rfl⟩
        · have hω := h μ hμ
          rw [← hf_eq μ hμ] at hω
          simpa [A₀, hμ] using hω.1
        · have hω := h μ hμ
          rw [← hf_eq μ hμ] at hω
          simpa [B₀, hμ] using hω.2
      · intro h μ hμ
        rw [← hf_eq μ hμ]
        have h1 : u' μ ω ∈ A₀ μ := h (Sum.inl μ) (Or.inl ⟨μ, hμ, rfl⟩)
        have h2 : v' μ ω ∈ B₀ μ := h (Sum.inr μ) (Or.inr ⟨μ, hμ, rfl⟩)
        simp only [A₀, B₀, hμ, ↓reduceDIte] at h1 h2
        exact ⟨h1, h2⟩
    have hmeas_sets : ∀ k ∈ T, MeasurableSet (Sum.elim A₀ B₀ k) := by
      intro k _
      rcases k with μ | μ
      · exact hA' μ
      · exact hB' μ
    simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    rw [hinter, hindep'.measure_inter_preimage_eq_mul T hmeas_sets,
      Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ hμ ↦ ?_
    have hind_uv : IndepFun (u' μ) (v' μ) P := hindep'.indepFun (Sum.inl_ne_inr)
    simp only [A₀, B₀, hμ, ↓reduceDIte]
    rw [← hf_eq μ hμ, ← hind_uv.measure_inter_preimage_eq_mul _ _ (hA μ hμ) (hB μ hμ)]
  exact iIndepSets.iIndep hle π hpi hgen hiIndepSets

/-- If all `2 * m` coordinates `(U μ, V μ)` (`0 < m`) are jointly independent with
`U μ ~ N(0, σU ^ 2)` and `V μ ~ N(0, σV ^ 2)`, then `∑ μ : Fin m, U μ * V μ` has law
`normalProductSumMeasure m (σU * σV)`. -/
theorem hasLaw_sum_mul_gaussianReal_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {U V : Fin m → Ω → ℝ} {σU σV : ℝ} (hm : 0 < m) (hσU : 0 < σU) (hσV : 0 < σV)
    (hindep : iIndepFun (Sum.elim U V) P)
    (hU : ∀ μ, HasLaw (U μ) (gaussianReal 0 (.mk (σU ^ 2) (sq_nonneg σU))) P)
    (hV : ∀ μ, HasLaw (V μ) (gaussianReal 0 (.mk (σV ^ 2) (sq_nonneg σV))) P) :
    HasLaw (fun ω ↦ ∑ μ : Fin m, U μ ω * V μ ω) (normalProductSumMeasure m (σU * σV)) P :=
  hasLaw_sum_mul_gaussianReal hm hσU hσV
    (iIndepFun_pair_of_sum_elim hindep (fun μ ↦ (hU μ).aemeasurable) (fun μ ↦ (hV μ).aemeasurable))
    (fun μ ↦ hindep.indepFun (Sum.inl_ne_inr (a := μ) (b := μ))) hU hV

end CharacteristicFunctionAndSums

section MomentsAndCLT

private lemma integrableOn_Ioi_normalProductSumPDFReal_mul_pow {m : ℕ} {s : ℝ} (hm : 0 < m)
    (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ normalProductSumPDFReal m s x * x ^ k) (Ioi 0) := by
  set ν : ℝ := ((m : ℝ) - 1) / 2
  set q : ℝ := ν + (k : ℝ) + 1
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hν_nn : 0 ≤ ν := div_nonneg (sub_nonneg.mpr hm1) zero_le_two
  have hq : |ν| < q := by
    rw [abs_of_nonneg hν_nn]
    dsimp only [q]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let g : ℝ → ℝ := fun y ↦ y ^ (q - 1) * Real.besselK ν y
  have hg : IntegrableOn g (Ioi 0) := Real.integrableOn_rpow_mul_besselK hq
  have hg_scaled : IntegrableOn (fun x ↦ g (s⁻¹ * x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr hs)).mpr
      (by simpa only [mul_zero] using hg)
  set C : ℝ := (s / 2) ^ ν * s ^ (k : ℝ) /
      (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2))
  refine IntegrableOn.congr_fun (hg_scaled.const_mul C) (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [normalProductSumPDFReal_apply,
    ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨hm, hs, hx.ne'⟩).elim), abs_of_pos hx]
  dsimp only [g, C, q, ν]
  have hxs : s⁻¹ * x = x / s := by ring
  have hpow : (x / s) ^ ((((m : ℝ) - 1) / 2) + (k : ℝ) + 1 - 1) =
      (x / s) ^ (((m : ℝ) - 1) / 2) * (x / s) ^ (k : ℝ) := by
    rw [show (((m : ℝ) - 1) / 2) + (k : ℝ) + 1 - 1 = (((m : ℝ) - 1) / 2) + (k : ℝ) by ring,
      Real.rpow_add (div_pos hx hs)]
  rw [hxs, hpow, Real.rpow_natCast (x / s) k, Real.rpow_natCast s k,
    Real.div_rpow hx.le hs.le, div_pow,
    Real.div_rpow hx.le zero_le_two, Real.div_rpow hs.le zero_le_two]
  have hsν : s ^ (((m : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have h2ν : (2 : ℝ) ^ (((m : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsk : s ^ k ≠ 0 := (pow_pos hs k).ne'
  field_simp

/-- Every natural power `x ↦ x ^ k` is integrable under `normalProductSumMeasure m s`. -/
theorem integrable_pow_normalProductSumMeasure (m : ℕ) (s : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (normalProductSumMeasure m s) := by
  by_cases hms : 0 < m ∧ 0 < s
  · rcases hms with ⟨hm, hs⟩
    rw [integrable_normalProductSumMeasure_iff]
    simp only [smul_eq_mul]
    have hIoi : IntegrableOn (fun x : ℝ ↦ normalProductSumPDFReal m s x * x ^ k) (Ioi 0) :=
      integrableOn_Ioi_normalProductSumPDFReal_mul_pow hm hs k
    have hIio : IntegrableOn (fun x : ℝ ↦ normalProductSumPDFReal m s x * x ^ k) (Iio 0) := by
      have h1 : Integrable (fun x : ℝ ↦
          (-1 : ℝ) ^ k * (Ioi (0 : ℝ)).indicator
            (fun y : ℝ ↦ normalProductSumPDFReal m s y * y ^ k) x) :=
        hIoi.integrable_indicator measurableSet_Ioi |>.const_mul ((-1 : ℝ) ^ k)
      have h2 := (integrable_comp_mul_left_iff
        ((Iio (0 : ℝ)).indicator (fun y : ℝ ↦ normalProductSumPDFReal m s y * y ^ k))
        (R := -1) (by norm_num)).mp ?_
      · exact (integrable_indicator_iff measurableSet_Iio).mp h2
      · refine h1.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hlt : (-1 : ℝ) * x < 0 ↔ 0 < x := by constructor <;> intro h <;> linarith
        by_cases hx : 0 < x
        · have hx' : (-1 : ℝ) * x < 0 := hlt.mpr hx
          rw [Set.indicator_of_mem (mem_Ioi.mpr hx), Set.indicator_of_mem (mem_Iio.mpr hx'),
            show (-1 : ℝ) * x = -x by ring, normalProductSumPDFReal_neg, neg_eq_neg_one_mul x,
            mul_pow]
          ring
        · have hx' : ¬ ((-1 : ℝ) * x < 0) := mt hlt.mp hx
          rw [Set.indicator_of_notMem (by simpa using hx),
            Set.indicator_of_notMem (by simpa using hx'), mul_zero]
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact ⟨hIio, hIoi⟩
  · by_cases hm : m = 0
    · subst hm
      rw [normalProductSumMeasure_zero_left]
      exact integrable_zero_measure
    · have hs : s ≤ 0 := not_lt.mp fun h ↦ hms ⟨Nat.pos_of_ne_zero hm, h⟩
      rw [normalProductSumMeasure_of_nonpos_scale hs]
      exact integrable_zero_measure

/-- The identity function is integrable under `normalProductSumMeasure m s`. -/
theorem integrable_id_normalProductSumMeasure (m : ℕ) (s : ℝ) :
    Integrable id (normalProductSumMeasure m s) :=
  (integrable_pow_normalProductSumMeasure m s 1).congr (ae_of_all _ fun x ↦ by simp)

/-- The mean of `normalProductSumMeasure m s` is `0`. -/
@[simp]
theorem integral_id_normalProductSumMeasure (m : ℕ) (s : ℝ) :
    ∫ x, x ∂normalProductSumMeasure m s = 0 := by
  rw [integral_normalProductSumMeasure_eq]
  simp only [smul_eq_mul]
  let g : ℝ → ℝ := fun x ↦ normalProductSumPDFReal m s x * x
  have hneg : ∫ x, g (-x) = ∫ x, g x := integral_neg_eq_self g volume
  have hodd : (fun x ↦ g (-x)) = fun x ↦ -g x := funext fun x ↦ by
    dsimp only [g]
    rw [normalProductSumPDFReal_neg]
    ring
  rw [hodd, integral_neg] at hneg
  linarith

/-- The square `x ↦ x ^ 2` is integrable under `normalProductSumMeasure m s`. -/
theorem integrable_sq_normalProductSumMeasure (m : ℕ) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (normalProductSumMeasure m s) :=
  integrable_pow_normalProductSumMeasure m s 2

/-- The identity belongs to `L²` of `normalProductSumMeasure m s`. -/
theorem memLp_id_normalProductSumMeasure (m : ℕ) (s : ℝ) :
    MemLp id 2 (normalProductSumMeasure m s) :=
  (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
    (integrable_sq_normalProductSumMeasure m s)

/-- The second moment of `normalProductSumMeasure m s` (`0 < m`, `0 < s`) is `m * s ^ 2`. -/
@[simp]
theorem integral_sq_normalProductSumMeasure {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    ∫ x, x ^ 2 ∂normalProductSumMeasure m s = (m : ℝ) * s ^ 2 := by
  rw [integral_normalProductSumMeasure_eq]
  simp only [smul_eq_mul]
  let f : ℝ → ℝ := fun x ↦ normalProductSumPDFReal m s x * x ^ 2
  have heven : (fun x : ℝ ↦ f |x|) = f := funext fun x ↦ by
    dsimp only [f]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, normalProductSumPDFReal_neg, neg_sq]
  have hcomp : ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
    have habs := integral_comp_abs (f := f)
    simpa [heven] using habs
  rw [hcomp]
  set ν : ℝ := ((m : ℝ) - 1) / 2
  set q : ℝ := ν + 3
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hν_nn : 0 ≤ ν := div_nonneg (sub_nonneg.mpr hm1) zero_le_two
  have hq : |ν| < q := by
    rw [abs_of_nonneg hν_nn]
    dsimp only [q]
    linarith
  let g : ℝ → ℝ := fun y ↦ y ^ (q - 1) * Real.besselK ν y
  set C : ℝ := (s / 2) ^ ν * s ^ 2 /
      (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2))
  have hcongr : EqOn f (fun x ↦ C * g (s⁻¹ * x)) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    dsimp only [f, g, C, q, ν]
    rw [normalProductSumPDFReal_apply,
      ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨hm, hs, hx.ne'⟩).elim), abs_of_pos hx]
    have hxs : s⁻¹ * x = x / s := by ring
    have hpow : (x / s) ^ ((((m : ℝ) - 1) / 2) + 3 - 1) =
        (x / s) ^ (((m : ℝ) - 1) / 2) * (x / s) ^ (2 : ℝ) := by
      rw [show (((m : ℝ) - 1) / 2) + 3 - 1 = (((m : ℝ) - 1) / 2) + 2 by ring,
        Real.rpow_add (div_pos hx hs)]
    rw [hxs, hpow, Real.rpow_two, Real.div_rpow hx.le hs.le, div_pow,
      Real.div_rpow hx.le zero_le_two, Real.div_rpow hs.le zero_le_two]
    have hsν : s ^ (((m : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have h2ν : (2 : ℝ) ^ (((m : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hs.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi' g 0 (inv_pos.mpr hs)
  rw [mul_zero, smul_eq_mul] at hsub
  have hg_scaled : ∫ x in Ioi (0 : ℝ), g (s⁻¹ * x) = s * ∫ y in Ioi (0 : ℝ), g y := by
    have h1 := congrArg (s * ·) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h1
    exact h1
  rw [hg_scaled, Real.integral_rpow_mul_besselK hq]
  have hG1 : Real.Gamma ((q - ν) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have hq1 : (q - ν) / 2 = 1 / 2 + 1 := by dsimp only [q]; ring
    rw [hq1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG2 : Real.Gamma ((q + ν) / 2) = ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) := by
    have hq2 : (q + ν) / 2 = (m : ℝ) / 2 + 1 := by dsimp only [q, ν]; ring
    rw [hq2, Real.Gamma_add_one (half_pos hm_real).ne']
  have h2pow : (2 : ℝ) ^ (q - 2) = 2 * (2 : ℝ) ^ ν := by
    have hq3 : q - 2 = 1 + ν := by dsimp only [q]; ring
    rw [hq3, Real.rpow_add two_pos, Real.rpow_one]
  have hspow : s ^ ν * s ^ 2 * s = s ^ (((m : ℝ) + 1) / 2) * s ^ 2 := by
    have h1 : s ^ ν * s = s ^ (((m : ℝ) + 1) / 2) := by
      conv_rhs => rw [show ((m : ℝ) + 1) / 2 = ν + 1 by dsimp only [ν]; ring,
        Real.rpow_add hs, Real.rpow_one]
    calc
      s ^ ν * s ^ 2 * s = (s ^ ν * s) * s ^ 2 := by ring
      _ = s ^ (((m : ℝ) + 1) / 2) * s ^ 2 := by rw [h1]
  rw [hG1, hG2, h2pow]
  dsimp only [C]
  rw [Real.div_rpow hs.le zero_le_two]
  have hsν : s ^ ν ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hGm : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hm_real)).ne'
  have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs_m1 : s ^ (((m : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  calc
    2 * ((s ^ ν / (2 : ℝ) ^ ν * s ^ 2 /
        (s ^ (((m : ℝ) + 1) / 2) * Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2))) *
        (s * (2 * (2 : ℝ) ^ ν * ((1 / 2) * Real.sqrt Real.pi) *
          (((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2)))))
        = (s ^ ν * s ^ 2 * s) / s ^ (((m : ℝ) + 1) / 2) * (m : ℝ) := by
          field_simp
    _ = (s ^ (((m : ℝ) + 1) / 2) * s ^ 2) / s ^ (((m : ℝ) + 1) / 2) * (m : ℝ) := by
          rw [hspow]
    _ = (m : ℝ) * s ^ 2 := by
          field_simp

/-- The variance of `normalProductSumMeasure m s` (`0 < m`, `0 < s`) is `m * s ^ 2`. -/
@[simp]
theorem variance_id_normalProductSumMeasure {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    variance id (normalProductSumMeasure m s) = (m : ℝ) * s ^ 2 := by
  let _ := isProbabilityMeasure_normalProductSumMeasure hm hs
  rw [variance_eq_sub (memLp_id_normalProductSumMeasure m s)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_normalProductSumMeasure hm hs, integral_id_normalProductSumMeasure]
  ring

/-- **Central limit theorem for i.i.d. normal products**: if `X : ℕ → Ω → ℝ` are mutually
independent with law `normalProductMeasure s` (`0 < s`), then the normalized partial sums
`(√(m + 1) * s)⁻¹ * ∑ j < m + 1, X j` converge in distribution to the standard normal law. -/
theorem tendstoInDistribution_normalized_normalProductSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {s : ℝ} (hs : 0 < s)
    (hindep : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (normalProductMeasure s) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ (√((m : ℝ) + 1) * s)⁻¹ * ∑ j ∈ Finset.range (m + 1), X j ω)
      atTop Z (fun _ ↦ P) P' := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ s⁻¹ * X j ω
  have hY0_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    dsimp only [Y]
    rw [integral_const_mul, (hX 0).integral_eq, normalProductMeasure_def,
      integral_id_normalProductSumMeasure, mul_zero]
  have hY0_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
    dsimp only [Y]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    have hsq : ∫ ω, X 0 ω ^ 2 ∂P = s ^ 2 := by
      rw [show (fun ω ↦ X 0 ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X 0 by rfl,
        (hX 0).integral_comp (by fun_prop), normalProductMeasure_def,
        integral_sq_normalProductSumMeasure Nat.one_pos hs]
      ring
    rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')]
  have hindep_Y : iIndepFun Y P := hindep.comp (fun _ x ↦ s⁻¹ * x) fun _ ↦ measurable_const_mul _
  have hident_X : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(hX j).aemeasurable, (hX 0).aemeasurable, (hX j).map_eq.trans (hX 0).map_eq.symm⟩
  have hident_Y : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (hident_X j).comp (u := fun x : ℝ ↦ s⁻¹ * x) (measurable_const_mul _)
  let k : ℕ → ℕ := fun m ↦ m + 1
  let c : ℕ → ℕ → ℝ := fun m _ ↦ (√((m : ℝ) + 1))⁻¹
  have hc_sq : Tendsto (fun m ↦ ∑ j ∈ Finset.range (k m), c m j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [k, c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hm1.le, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact (mul_inv_cancel₀ hm1.ne').symm
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ j < k m, |c m j| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹ ^ 2)
    refine eventually_atTop.mpr ⟨N, fun m hm _ _ ↦ ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsqrt_pos : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
    have hc_nonneg : 0 ≤ (√((m : ℝ) + 1))⁻¹ := inv_nonneg.mpr hsqrt_pos.le
    rw [abs_of_nonneg hc_nonneg]
    have hinv_le : ε⁻¹ ≤ √((m : ℝ) + 1) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
      refine Real.sqrt_le_sqrt ?_
      have hmN : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    exact inv_le_of_inv_le₀ hε hinv_le
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib hY0_mean hY0_sq hindep_Y hident_Y
    hc_sq hc_max hZ
  have heq : (fun m ω ↦ ∑ j ∈ Finset.range (k m), c m j * Y j ω) =
      (fun (m : ℕ) ω ↦ (√((m : ℝ) + 1) * s)⁻¹ * ∑ j ∈ Finset.range (m + 1), X j ω) := by
    ext m ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c, Y]
    rw [mul_inv_rev]
    ring
  simpa only [heq] using hclt

/-- **Central limit theorem for sums of independent Gaussian products**: if `(U j, V j)` are
mutually independent pairs with `U j ⟂ᵢ V j`, `U j ~ N(0, σU ^ 2)`, and `V j ~ N(0, σV ^ 2)`,
then `(√(m + 1) * (σU * σV))⁻¹ * ∑ j < m + 1, U j * V j` converges in distribution to the
standard normal law. -/
theorem tendstoInDistribution_normalized_sum_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U V : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {σU σV : ℝ} (hσU : 0 < σU)
    (hσV : 0 < σV) (hpairs : iIndepFun (fun j ω ↦ (U j ω, V j ω)) P)
    (hUV : ∀ j, IndepFun (U j) (V j) P)
    (hU : ∀ j, HasLaw (U j) (gaussianReal 0 (.mk (σU ^ 2) (sq_nonneg σU))) P)
    (hV : ∀ j, HasLaw (V j) (gaussianReal 0 (.mk (σV ^ 2) (sq_nonneg σV))) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦
        (√((m : ℝ) + 1) * (σU * σV))⁻¹ * ∑ j ∈ Finset.range (m + 1), U j ω * V j ω)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_normalized_normalProductSum (mul_pos hσU hσV)
    (hpairs.comp (fun _ (p : ℝ × ℝ) ↦ p.1 * p.2) fun _ ↦ measurable_fst.mul measurable_snd)
    (fun j ↦ hasLaw_mul_gaussianReal hσU hσV (hUV j) (hU j) (hV j)) hZ

end MomentsAndCLT

end ProbabilityTheory
