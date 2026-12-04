module

public import PaperLib.Probability.Distributions.FluctuatingTwoRay
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fluctuating Two-Ray (FTR) Probability Law, Density, CDF, and Moments

Countable Erlang–Gamma mixture law `FTR(m, K, sigmaSq, Δ)` on `ℝ` weighted by
`fluctuatingTwoRayWeight m K Δ j`, under standard Lean axioms. Includes PDFs, mixture measure and
Lebesgue density interface, regularized-Gamma CDF series, finite truncations with geometric error
bounds, Rayleigh limit, scale equivariance, exponential integrability, MGF, moments (`-1 < q`),
and closed-form mean `2 * sigmaSq * (1 + K)`.

References: Romero-Jerez et al. (2017), *IEEE Trans. Wireless Commun.* 16(7), 4420–4432;
Zhang et al. (2017), *IEEE Trans. Veh. Technol.* 66(3), 2022–2036.
-/

public section
noncomputable section

open scoped BigOperators ENNReal Nat NNReal Real Topology
open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory

/-! ### 1. Probability Density Function -/

/-- Real-valued PDF of the Fluctuating Two-Ray distribution `FTR(m, K, sigmaSq, Δ)`. -/
def fluctuatingTwoRayPDFReal (m K sigmaSq Δ x : ℝ) : ℝ :=
  ∑' j : ℕ, fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x

/-- Functional defining equation for `fluctuatingTwoRayPDFReal`. -/
theorem fluctuatingTwoRayPDFReal_def (m K sigmaSq Δ : ℝ) :
    fluctuatingTwoRayPDFReal m K sigmaSq Δ = fun x ↦ ∑' j : ℕ,
      fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by rfl

/-- Pointwise defining equation for `fluctuatingTwoRayPDFReal`. -/
theorem fluctuatingTwoRayPDFReal_apply (m K sigmaSq Δ x : ℝ) :
    fluctuatingTwoRayPDFReal m K sigmaSq Δ x = ∑' j : ℕ,
      fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by rfl

/-- Below the support (`x < 0`), `fluctuatingTwoRayPDFReal` vanishes identically. -/
@[simp]
theorem fluctuatingTwoRayPDFReal_of_neg {m K sigmaSq Δ x : ℝ} (hx : x < 0) :
    fluctuatingTwoRayPDFReal m K sigmaSq Δ x = 0 := by
  simp [fluctuatingTwoRayPDFReal_apply, gammaPDFReal, not_le.mpr hx]

private lemma gammaPDFReal_succ_eq {r x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    gammaPDFReal ((j : ℝ) + 1) r x = r * Real.exp (-(r * x)) * ((r * x) ^ j / (j ! : ℝ)) := by
  have hj1 : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, Real.Gamma_nat_eq_factorial, hj1,
    Real.rpow_natCast, show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_succ, mul_pow]; ring

/-- The Gamma mixture series defining `fluctuatingTwoRayPDFReal` is summable everywhere. -/
theorem summable_fluctuatingTwoRayWeight_mul_gammaPDFReal {m K sigmaSq Δ : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (x : ℝ) :
    Summable fun j : ℕ ↦
      fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by
  rcases lt_or_ge x 0 with hx | hx
  · simp [gammaPDFReal, not_le.mpr hx]
  · set r : ℝ := (2 * sigmaSq)⁻¹
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (fluctuatingTwoRayWeight_nonneg hm hK
        hΔ0 hΔ1 j) (gammaPDFReal_nonneg (by positivity) (by positivity) x)) (fun j ↦ ?_)
      ((Real.summable_pow_div_factorial (r * x)).mul_left (r * Real.exp (-(r * x))))
    rw [gammaPDFReal_succ_eq hx j]
    exact mul_le_of_le_one_left (by positivity) (fluctuatingTwoRayWeight_le_one hm hK hΔ0 hΔ1 j)

/-- `fluctuatingTwoRayPDFReal` is nonnegative everywhere in the physical parameter domain. -/
theorem fluctuatingTwoRayPDFReal_nonneg {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (x : ℝ) :
    0 ≤ fluctuatingTwoRayPDFReal m K sigmaSq Δ x :=
  tsum_nonneg fun j ↦ mul_nonneg (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j)
    (gammaPDFReal_nonneg (by positivity) (by positivity) x)

/-- Expanded Zhang–Romero–Jerez series form of `fluctuatingTwoRayPDFReal` on `[0, ∞)`. -/
theorem fluctuatingTwoRayPDFReal_of_nonneg {m K sigmaSq Δ x : ℝ} (hx : 0 ≤ x) :
    fluctuatingTwoRayPDFReal m K sigmaSq Δ x = (m ^ m / Real.Gamma m) * ∑' j : ℕ,
      (K ^ j * fluctuatingTwoRayAlpha m K Δ j /
        ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 1) * (2 * sigmaSq) ^ (j + 1))) *
        x ^ j * Real.exp (-x / (2 * sigmaSq)) := by
  rw [fluctuatingTwoRayPDFReal_apply, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [fluctuatingTwoRayWeight_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx,
    show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, inv_pow,
    show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) by push_cast; ring, Real.rpow_natCast,
    show -((2 * sigmaSq)⁻¹ * x) = -x / (2 * sigmaSq) by ring,
    show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Expanded Zhang–Romero–Jerez series form of `fluctuatingTwoRayPDFReal` on `(0, ∞)`. -/
theorem fluctuatingTwoRayPDFReal_of_pos {m K sigmaSq Δ x : ℝ} (hx : 0 < x) :
    fluctuatingTwoRayPDFReal m K sigmaSq Δ x = (m ^ m / Real.Gamma m) * ∑' j : ℕ,
      (K ^ j * fluctuatingTwoRayAlpha m K Δ j /
        ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 1) * (2 * sigmaSq) ^ (j + 1))) *
        x ^ j * Real.exp (-x / (2 * sigmaSq)) := fluctuatingTwoRayPDFReal_of_nonneg hx.le

private lemma ftr_den_pos {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (θ : ℝ) : 0 < m + K * (1 + Δ * Real.cos θ) := by
  linarith [mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ] : 0 ≤ 1 + Δ * Real.cos θ)]

private lemma multichoose_eq_gamma_div {r : ℝ} (hr : 0 < r) (q : ℕ) :
    Ring.multichoose r q = Real.Gamma (r + q) / ((q ! : ℝ) * Real.Gamma r) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r q
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hmc : Ring.multichoose r q = (ascPochhammer ℝ q).eval r / (q ! : ℝ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)) (by rw [mul_comm]; exact h)
  have hGn := (div_eq_iff (Real.Gamma_pos_of_pos hr).ne').mp (Real.Gamma_add_nat_div_Gamma_eq r
    (fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := q))
  rw [hmc, hGn]; field_simp [(Real.Gamma_pos_of_pos hr).ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)]

private lemma multichoose_nonneg {r : ℝ} (hr : 0 < r) (q : ℕ) : 0 ≤ Ring.multichoose r q := by
  rw [multichoose_eq_gamma_div hr q]
  exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos hr).le)

private lemma ftr_integrand_eq {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (j : ℕ) (θ : ℝ) : (m ^ m / Real.Gamma m) * (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) *
      ((1 + Δ * Real.cos θ) ^ j / (m + K * (1 + Δ * Real.cos θ)) ^ (m + j)) =
    (m / (m + K * (1 + Δ * Real.cos θ))) ^ m * (Ring.multichoose m j *
      (K * (1 + Δ * Real.cos θ) / (m + K * (1 + Δ * Real.cos θ))) ^ j) := by
  have hmu := ftr_den_pos hm hK hΔ0 hΔ1 θ
  rw [multichoose_eq_gamma_div hm j, Real.div_rpow hm.le hmu.le, div_pow, mul_pow,
    Real.rpow_add hmu, Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos hm).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    (Real.rpow_pos_of_pos hmu m).ne', pow_ne_zero j hmu.ne']

private lemma ftr_integrand_cont {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (j : ℕ) : Continuous fun θ : ℝ ↦ (m ^ m / Real.Gamma m) *
      (K ^ j * Real.Gamma (m + j) / (j ! : ℝ)) * ((1 + Δ * Real.cos θ) ^ j /
        (m + K * (1 + Δ * Real.cos θ)) ^ (m + j)) :=
  Continuous.mul continuous_const (Continuous.div (by fun_prop) (Continuous.rpow_const
    (by fun_prop) fun θ ↦ Or.inl (ftr_den_pos hm hK hΔ0 hΔ1 θ).ne')
    fun θ ↦ (Real.rpow_pos_of_pos (ftr_den_pos hm hK hΔ0 hΔ1 θ) _).ne')

private lemma fluctuatingTwoRayWeight_zero_pos {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) : 0 < fluctuatingTwoRayWeight m K Δ 0 := by
  rw [fluctuatingTwoRayWeight_eq_integral hm hK hΔ0 hΔ1 0]
  have hm2K : 0 < m + 2 * K := by linarith
  have hmono := intervalIntegral.integral_mono_on (by positivity)
    (intervalIntegrable_const (μ := volume) (c := (m / (m + 2 * K)) ^ m))
    ((ftr_integrand_cont hm hK hΔ0 hΔ1 0).intervalIntegrable 0 (2 * π)) fun θ _ ↦ by
      rw [ftr_integrand_eq hm hK hΔ0 hΔ1 0 θ, multichoose_eq_gamma_div hm 0]
      simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
        div_self (Real.Gamma_pos_of_pos hm).ne', pow_zero, mul_one]
      have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hΔ0
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hm.le (ftr_den_pos hm hK hΔ0 hΔ1 θ) (by nlinarith)) hm.le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hmono)

/-- `fluctuatingTwoRayPDFReal` is strictly positive on `[0, ∞)`. -/
theorem fluctuatingTwoRayPDFReal_pos {m K sigmaSq Δ x : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (hx : 0 ≤ x) :
    0 < fluctuatingTwoRayPDFReal m K sigmaSq Δ x := by
  refine (summable_fluctuatingTwoRayWeight_mul_gammaPDFReal hm hK hΔ0 hΔ1 hσ x).tsum_pos
    (fun j ↦ mul_nonneg (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j)
      (gammaPDFReal_nonneg (by positivity) (by positivity) x)) 0 ?_
  have hg0 : 0 < gammaPDFReal (((0 : ℕ) : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]; norm_num; positivity
  exact mul_pos (fluctuatingTwoRayWeight_zero_pos hm hK hΔ0 hΔ1) hg0

/-- Extended nonnegative (`ℝ≥0∞`) probability density function of the FTR distribution. -/
def fluctuatingTwoRayPDF (m K sigmaSq Δ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (fluctuatingTwoRayPDFReal m K sigmaSq Δ x)

/-- Functional defining equation for `fluctuatingTwoRayPDF`. -/
theorem fluctuatingTwoRayPDF_def (m K sigmaSq Δ : ℝ) : fluctuatingTwoRayPDF m K sigmaSq Δ =
    fun x ↦ ENNReal.ofReal (fluctuatingTwoRayPDFReal m K sigmaSq Δ x) := by rfl

/-- Pointwise defining equation for `fluctuatingTwoRayPDF`. -/
theorem fluctuatingTwoRayPDF_apply (m K sigmaSq Δ x : ℝ) : fluctuatingTwoRayPDF m K sigmaSq Δ x =
    ENNReal.ofReal (fluctuatingTwoRayPDFReal m K sigmaSq Δ x) := by rfl

/-- Below the support (`x < 0`), `fluctuatingTwoRayPDF` vanishes identically. -/
@[simp]
theorem fluctuatingTwoRayPDF_of_neg {m K sigmaSq Δ x : ℝ} (hx : x < 0) :
    fluctuatingTwoRayPDF m K sigmaSq Δ x = 0 := by
  simp [fluctuatingTwoRayPDF_apply, fluctuatingTwoRayPDFReal_of_neg hx]

/-- Series expansion of the `ℝ≥0∞`-valued FTR density in terms of `gammaPDF`. -/
theorem fluctuatingTwoRayPDF_eq_tsum {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (x : ℝ) :
    fluctuatingTwoRayPDF m K sigmaSq Δ x = ∑' j : ℕ,
      ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) *
        gammaPDF ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by
  rw [fluctuatingTwoRayPDF_apply, fluctuatingTwoRayPDFReal_apply, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j)
      (gammaPDFReal_nonneg (by positivity) (by positivity) x))
    (summable_fluctuatingTwoRayWeight_mul_gammaPDFReal hm hK hΔ0 hΔ1 hσ x)]
  exact tsum_congr fun j ↦ by
    rw [ENNReal.ofReal_mul (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j), gammaPDF]

/-- `fluctuatingTwoRayPDFReal m K sigmaSq Δ` is Borel measurable. -/
@[fun_prop]
theorem measurable_fluctuatingTwoRayPDFReal (m K sigmaSq Δ : ℝ) :
    Measurable (fluctuatingTwoRayPDFReal m K sigmaSq Δ) := by
  rw [fluctuatingTwoRayPDFReal_def]
  exact Measurable.tsum fun j ↦
    measurable_const.mul (measurable_gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹))

/-- `fluctuatingTwoRayPDF m K sigmaSq Δ` is measurable. -/
@[fun_prop]
theorem measurable_fluctuatingTwoRayPDF (m K sigmaSq Δ : ℝ) :
    Measurable (fluctuatingTwoRayPDF m K sigmaSq Δ) := by
  rw [fluctuatingTwoRayPDF_def]
  exact (measurable_fluctuatingTwoRayPDFReal m K sigmaSq Δ).ennreal_ofReal

/-! ### 2. Countable Gamma-Mixture Measure and Density Interface -/

/-- The FTR probability measure on `ℝ` defined as the countable Gamma mixture
`∑' j, ENNReal.ofReal (w_j(m, K, Δ)) • gammaMeasure (j + 1) ((2 * sigmaSq)⁻¹)`. -/
def fluctuatingTwoRayMeasure (m K sigmaSq Δ : ℝ) : Measure ℝ :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) •
    gammaMeasure ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹)

/-- Defining equation for `fluctuatingTwoRayMeasure`. -/
theorem fluctuatingTwoRayMeasure_def (m K sigmaSq Δ : ℝ) :
    fluctuatingTwoRayMeasure m K sigmaSq Δ = Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) •
        gammaMeasure ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) := by rfl

/-- Set-evaluation formula for `fluctuatingTwoRayMeasure`. -/
theorem fluctuatingTwoRayMeasure_apply (m K sigmaSq Δ : ℝ) (s : Set ℝ) :
    fluctuatingTwoRayMeasure m K sigmaSq Δ s = ∑' j : ℕ,
      ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) *
        gammaMeasure ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) s := by
  rw [fluctuatingTwoRayMeasure_def, Measure.sum_apply_of_countable]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- Equivalence between `Measure.sum` and the Giry monad `Measure.bind` presentation. -/
theorem fluctuatingTwoRayMeasure_eq_bind (m K sigmaSq Δ : ℝ) :
    fluctuatingTwoRayMeasure m K sigmaSq Δ =
      (Measure.sum fun j : ℕ ↦ ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) •
        Measure.dirac j).bind (fun j ↦ gammaMeasure ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹)) := by
  ext s hs
  rw [fluctuatingTwoRayMeasure_apply, Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    lintegral_sum_measure]; simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- `fluctuatingTwoRayMeasure m K sigmaSq Δ` is a probability measure in the physical domain. -/
theorem isProbabilityMeasure_fluctuatingTwoRayMeasure {m K sigmaSq Δ : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    IsProbabilityMeasure (fluctuatingTwoRayMeasure m K sigmaSq Δ) := by
  refine ⟨?_⟩; rw [fluctuatingTwoRayMeasure_apply]
  have h1 (j : ℕ) : gammaMeasure ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) univ = 1 :=
    have := isProbabilityMeasure_gammaMeasure (a := (j : ℝ) + 1) (r := (2 * sigmaSq)⁻¹)
      (by positivity) (by positivity)
    measure_univ
  simp_rw [h1, mul_one, ← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j)
    (summable_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1),
    tsum_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1, ENNReal.ofReal_one]

/-- An FTR random variable is almost surely strictly positive. -/
theorem ae_pos_fluctuatingTwoRayMeasure (m K sigmaSq Δ : ℝ) :
    ∀ᵐ x ∂fluctuatingTwoRayMeasure m K sigmaSq Δ, 0 < x := by
  rw [fluctuatingTwoRayMeasure_def]
  exact Measure.ae_sum_iff.2 fun j ↦
    Measure.ae_smul_measure (TauCeti.Probability.ae_pos_gammaMeasure _ _) _

/-- `fluctuatingTwoRayMeasure` has no atoms. -/
theorem nullSingletonClass_fluctuatingTwoRayMeasure (m K sigmaSq Δ : ℝ) :
    NullSingletonClass (fluctuatingTwoRayMeasure m K sigmaSq Δ) :=
  ⟨fun x ↦ by rw [fluctuatingTwoRayMeasure_apply]
              exact tsum_eq_zero_iff.2 fun j ↦ by rw [measure_singleton, mul_zero]⟩

/-- Representation of `fluctuatingTwoRayMeasure` as `volume.withDensity fluctuatingTwoRayPDF`. -/
theorem fluctuatingTwoRayMeasure_eq_withDensity {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    fluctuatingTwoRayMeasure m K sigmaSq Δ =
      volume.withDensity (fluctuatingTwoRayPDF m K sigmaSq Δ) := by
  have hpdf : fluctuatingTwoRayPDF m K sigmaSq Δ = ∑' j : ℕ, fun x ↦
      ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) *
        gammaPDF ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by
    ext x; rw [fluctuatingTwoRayPDF_eq_tsum hm hK hΔ0 hΔ1 hσ x,
      Pi.tsum_apply (Pi.summable.2 fun _ ↦ CompleteLattice.summable)]
  rw [hpdf, withDensity_tsum (f := fun j x ↦ ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) *
      gammaPDF ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x) fun j ↦
    measurable_const.mul (TauCeti.Probability.measurable_gammaPDF _ _),
    fluctuatingTwoRayMeasure_def]
  refine Measure.sum_congr fun j ↦ ?_
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    show (fun x ↦ ENNReal.ofReal (gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x)) =
      gammaPDF ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) from funext fun x ↦ by rw [gammaPDF]]
  exact (withDensity_smul (ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j))
    (TauCeti.Probability.measurable_gammaPDF ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹))).symm

/-- A random variable with law `fluctuatingTwoRayMeasure` has a Lebesgue PDF. -/
theorem hasPDF_fluctuatingTwoRayMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hσ : 0 < sigmaSq) (hX : HasLaw X (fluctuatingTwoRayMeasure m K sigmaSq Δ) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_fluctuatingTwoRayPDF m K sigmaSq Δ).aemeasurable
    (by rwa [← fluctuatingTwoRayMeasure_eq_withDensity hm hK hΔ0 hΔ1 hσ])

/-- The canonical PDF of a random variable with law `fluctuatingTwoRayMeasure` agrees a.e.
with `fluctuatingTwoRayPDF`. -/
theorem pdf_fluctuatingTwoRayMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hσ : 0 < sigmaSq) (hX : HasLaw X (fluctuatingTwoRayMeasure m K sigmaSq Δ) P) :
    pdf X P volume =ᵐ[volume] fluctuatingTwoRayPDF m K sigmaSq Δ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_fluctuatingTwoRayPDF m K sigmaSq Δ).aemeasurable
    (by rwa [← fluctuatingTwoRayMeasure_eq_withDensity hm hK hΔ0 hΔ1 hσ])

/-- The real-valued FTR density integrates to `1` over `ℝ`. -/
theorem integral_fluctuatingTwoRayPDFReal_eq_one {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    ∫ x, fluctuatingTwoRayPDFReal m K sigmaSq Δ x = 1 := by
  have := isProbabilityMeasure_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ
  have h : fluctuatingTwoRayMeasure m K sigmaSq Δ univ = 1 := measure_univ
  rw [fluctuatingTwoRayMeasure_eq_withDensity hm hK hΔ0 hΔ1 hσ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _
      (fluctuatingTwoRayPDFReal_nonneg hm hK hΔ0 hΔ1 hσ))
    (measurable_fluctuatingTwoRayPDFReal m K sigmaSq Δ).aestronglyMeasurable]
  simp_rw [← fluctuatingTwoRayPDF_apply]; rw [h, ENNReal.toReal_one]

/-! ### 3. Cumulative Distribution Function and Finite-Sum Truncations -/

/-- Unconditional series convergence of the regularized-Gamma mixture to the FTR CDF. -/
theorem hasSum_cdf_fluctuatingTwoRayMeasure {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (x : ℝ) :
    HasSum (fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ j *
        TauCeti.regularizedGamma ((j : ℝ) + 1) (x / (2 * sigmaSq)))
      (cdf (fluctuatingTwoRayMeasure m K sigmaSq Δ) x) := by
  have := isProbabilityMeasure_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ
  have hsum := (CompleteLattice.summable.hasSum_iff.mpr
    (fluctuatingTwoRayMeasure_apply m K sigmaSq Δ (Iic x)).symm).toReal (measure_ne_top _ _)
  rw [← measureReal_def, ← cdf_eq_real] at hsum; refine hsum.congr_fun fun j ↦ ?_
  have := isProbabilityMeasure_gammaMeasure (a := (j : ℝ) + 1) (r := (2 * sigmaSq)⁻¹)
    (by positivity) (by positivity)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j),
    ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) (by positivity) x, inv_mul_eq_div]

/-- Closed-form series expansion of the FTR cumulative distribution function. -/
theorem cdf_fluctuatingTwoRayMeasure_eq {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (x : ℝ) :
    cdf (fluctuatingTwoRayMeasure m K sigmaSq Δ) x = ∑' j : ℕ, fluctuatingTwoRayWeight m K Δ j *
      TauCeti.regularizedGamma ((j : ℝ) + 1) (x / (2 * sigmaSq)) :=
  (hasSum_cdf_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ x).tsum_eq.symm

/-- For `x ≤ 0`, the FTR cumulative distribution function vanishes identically. -/
@[simp]
theorem cdf_fluctuatingTwoRayMeasure_of_nonpos {m K sigmaSq Δ x : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (hx : x ≤ 0) :
    cdf (fluctuatingTwoRayMeasure m K sigmaSq Δ) x = 0 := by
  have h0 (j : ℕ) : fluctuatingTwoRayWeight m K Δ j *
      TauCeti.regularizedGamma ((j : ℝ) + 1) (x / (2 * sigmaSq)) = 0 := by
    rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
      (div_nonpos_of_nonpos_of_nonneg hx (by positivity)), mul_zero]
  simp [cdf_fluctuatingTwoRayMeasure_eq hm hK hΔ0 hΔ1 hσ x, h0]

/-- The FTR cumulative distribution function is continuous on `ℝ`. -/
theorem continuous_cdf_fluctuatingTwoRayMeasure {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    Continuous (cdf (fluctuatingTwoRayMeasure m K sigmaSq Δ)) := by
  have := isProbabilityMeasure_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ
  have := nullSingletonClass_fluctuatingTwoRayMeasure m K sigmaSq Δ
  exact Measure.continuous_cdf_of_noAtoms _

/-- Finite-sum truncation (retaining `j = 0, ..., M`) of the FTR PDF. -/
def fluctuatingTwoRayPDFTrunc (m K sigmaSq Δ : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1),
    fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x

/-- Functional defining equation for `fluctuatingTwoRayPDFTrunc`. -/
theorem fluctuatingTwoRayPDFTrunc_def (m K sigmaSq Δ : ℝ) (M : ℕ) :
    fluctuatingTwoRayPDFTrunc m K sigmaSq Δ M = fun x ↦ ∑ j ∈ Finset.range (M + 1),
      fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by rfl

/-- Pointwise defining equation for `fluctuatingTwoRayPDFTrunc`. -/
theorem fluctuatingTwoRayPDFTrunc_apply (m K sigmaSq Δ : ℝ) (M : ℕ) (x : ℝ) :
    fluctuatingTwoRayPDFTrunc m K sigmaSq Δ M x = ∑ j ∈ Finset.range (M + 1),
      fluctuatingTwoRayWeight m K Δ j * gammaPDFReal ((j : ℝ) + 1) ((2 * sigmaSq)⁻¹) x := by rfl

/-- For `x < 0`, `fluctuatingTwoRayPDFTrunc` vanishes identically. -/
@[simp]
theorem fluctuatingTwoRayPDFTrunc_of_neg {m K sigmaSq Δ : ℝ} (M : ℕ) {x : ℝ} (hx : x < 0) :
    fluctuatingTwoRayPDFTrunc m K sigmaSq Δ M x = 0 := by
  simp [fluctuatingTwoRayPDFTrunc_apply, gammaPDFReal, not_le.mpr hx]

/-- The finite PDF truncation never exceeds the full FTR PDF. -/
theorem fluctuatingTwoRayPDFTrunc_le_fluctuatingTwoRayPDFReal {m K sigmaSq Δ : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (M : ℕ) (x : ℝ) :
    fluctuatingTwoRayPDFTrunc m K sigmaSq Δ M x ≤ fluctuatingTwoRayPDFReal m K sigmaSq Δ x := by
  rw [fluctuatingTwoRayPDFTrunc_apply, fluctuatingTwoRayPDFReal_apply]
  exact (summable_fluctuatingTwoRayWeight_mul_gammaPDFReal hm hK hΔ0 hΔ1 hσ x).sum_le_tsum
    (Finset.range (M + 1)) fun j _ ↦ mul_nonneg
    (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j)
    (gammaPDFReal_nonneg (by positivity) (by positivity) x)

private lemma summable_ftr_weight_shift {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1) (M : ℕ) : Summable fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ (M + 1 + j) := by
  simpa only [add_comm (M + 1)] using (summable_nat_add_iff (M + 1)).mpr
    (summable_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1)

/-- Finite-sum truncation (retaining `j = 0, ..., M`) of the FTR CDF. -/
def fluctuatingTwoRayCDFTrunc (m K sigmaSq Δ : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1),
    fluctuatingTwoRayWeight m K Δ j * TauCeti.regularizedGamma ((j : ℝ) + 1) (x / (2 * sigmaSq))

/-- Functional defining equation for `fluctuatingTwoRayCDFTrunc`. -/
theorem fluctuatingTwoRayCDFTrunc_def (m K sigmaSq Δ : ℝ) (M : ℕ) :
    fluctuatingTwoRayCDFTrunc m K sigmaSq Δ M = fun x ↦ ∑ j ∈ Finset.range (M + 1),
      fluctuatingTwoRayWeight m K Δ j *
        TauCeti.regularizedGamma ((j : ℝ) + 1) (x / (2 * sigmaSq)) := by rfl

/-- Pointwise defining equation for `fluctuatingTwoRayCDFTrunc`. -/
theorem fluctuatingTwoRayCDFTrunc_apply (m K sigmaSq Δ : ℝ) (M : ℕ) (x : ℝ) :
    fluctuatingTwoRayCDFTrunc m K sigmaSq Δ M x = ∑ j ∈ Finset.range (M + 1),
      fluctuatingTwoRayWeight m K Δ j *
        TauCeti.regularizedGamma ((j : ℝ) + 1) (x / (2 * sigmaSq)) := by rfl

/-- For `x ≤ 0` and `0 < sigmaSq`, `fluctuatingTwoRayCDFTrunc` vanishes identically. -/
@[simp]
theorem fluctuatingTwoRayCDFTrunc_of_nonpos {m K sigmaSq Δ : ℝ} (hσ : 0 < sigmaSq)
    (M : ℕ) {x : ℝ} (hx : x ≤ 0) : fluctuatingTwoRayCDFTrunc m K sigmaSq Δ M x = 0 := by
  rw [fluctuatingTwoRayCDFTrunc_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
      (div_nonpos_of_nonpos_of_nonneg hx (by positivity)), mul_zero]

/-- The CDF truncation error `cdf FTR x - fluctuatingTwoRayCDFTrunc m K sigmaSq Δ M x` is
nonnegative. -/
theorem cdf_fluctuatingTwoRayMeasure_sub_trunc_nonneg {m K sigmaSq Δ : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (M : ℕ) (x : ℝ) :
    0 ≤ cdf (fluctuatingTwoRayMeasure m K sigmaSq Δ) x -
      fluctuatingTwoRayCDFTrunc m K sigmaSq Δ M x := by
  have hsum := (hasSum_cdf_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ x).summable
  rw [cdf_fluctuatingTwoRayMeasure_eq hm hK hΔ0 hΔ1 hσ x, fluctuatingTwoRayCDFTrunc_apply,
    sub_nonneg]
  exact hsum.sum_le_tsum (Finset.range (M + 1)) fun j _ ↦ mul_nonneg
    (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j) (TauCeti.regularizedGamma_nonneg _ _)

/-- Exact geometric truncation error bound for the FTR cumulative distribution function. -/
theorem cdf_fluctuatingTwoRayMeasure_sub_trunc_le {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (M : ℕ) (x : ℝ) :
    cdf (fluctuatingTwoRayMeasure m K sigmaSq Δ) x -
      fluctuatingTwoRayCDFTrunc m K sigmaSq Δ M x ≤
        (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * ((m + 4 * K) / m) *
          (4 * K / (m + 4 * K)) ^ (M + 1) := by
  have hsum := (hasSum_cdf_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ x).summable
  rw [cdf_fluctuatingTwoRayMeasure_eq hm hK hΔ0 hΔ1 hσ x, fluctuatingTwoRayCDFTrunc_apply,
    ← hsum.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left]
  have hterm (j : ℕ) : fluctuatingTwoRayWeight m K Δ (j + (M + 1)) *
      TauCeti.regularizedGamma ((↑(j + (M + 1)) : ℝ) + 1) (x / (2 * sigmaSq)) ≤
      fluctuatingTwoRayWeight m K Δ (M + 1 + j) := by
    rw [add_comm j (M + 1)]
    exact mul_le_of_le_one_right (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 _)
      (TauCeti.regularizedGamma_le_one _ _)
  exact (((summable_nat_add_iff (M + 1)).mpr hsum).tsum_le_tsum hterm
    (summable_ftr_weight_shift hm hK hΔ0 hΔ1 M)).trans
    (tsum_fluctuatingTwoRayWeight_tail_le hm hK hΔ0 hΔ1 M)

/-! ### 4. Special Cases, Scaling, Exponential Integrability, and Moments -/

/-- Rayleigh fading limit (`K = 0`): the FTR law reduces to `gammaMeasure 1 ((2 * sigmaSq)⁻¹)`. -/
@[simp]
theorem fluctuatingTwoRayMeasure_zero_K {m : ℝ} (hm : 0 < m) (sigmaSq Δ : ℝ) :
    fluctuatingTwoRayMeasure m 0 sigmaSq Δ = gammaMeasure 1 ((2 * sigmaSq)⁻¹) := by
  ext s hs; rw [fluctuatingTwoRayMeasure_apply, tsum_eq_single 0]
  · simp [fluctuatingTwoRayWeight_zero_K_zero hm Δ]
  · intro j hj; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp

/-- Rayleigh fading limit (`K = 0`) for the real PDF. -/
@[simp]
theorem fluctuatingTwoRayPDFReal_zero_K {m : ℝ} (hm : 0 < m) (sigmaSq Δ x : ℝ) :
    fluctuatingTwoRayPDFReal m 0 sigmaSq Δ x = gammaPDFReal 1 ((2 * sigmaSq)⁻¹) x := by
  rw [fluctuatingTwoRayPDFReal_apply, tsum_eq_single 0]
  · simp [fluctuatingTwoRayWeight_zero_K_zero hm Δ]
  · intro j hj; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp

/-- Positive scaling of an FTR random variable multiplies the diffuse power `sigmaSq` by `c`. -/
theorem fluctuatingTwoRayMeasure_map_const_mul {c : ℝ} (hc : 0 < c) (m K sigmaSq Δ : ℝ) :
    (fluctuatingTwoRayMeasure m K sigmaSq Δ).map (c * ·) =
      fluctuatingTwoRayMeasure m K (c * sigmaSq) Δ := by
  have hT : Measurable fun x : ℝ ↦ c * x := measurable_const_mul c
  ext s hs; rw [Measure.map_apply hT hs, fluctuatingTwoRayMeasure_apply,
    fluctuatingTwoRayMeasure_apply]
  refine tsum_congr fun j ↦ ?_
  rw [← Measure.map_apply hT hs, TauCeti.Probability.gammaMeasure_map_const_mul hc,
    show (2 * sigmaSq)⁻¹ / c = (2 * (c * sigmaSq))⁻¹ by rw [div_eq_mul_inv, ← mul_inv]; ring_nf]

private lemma fluctuatingTwoRayWeight_le_multichoose_one_add {m K Δ : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (j : ℕ) : fluctuatingTwoRayWeight m K Δ j ≤
      Ring.multichoose m j * (K * (1 + Δ) / (m + K * (1 + Δ))) ^ j := by
  rw [fluctuatingTwoRayWeight_eq_integral hm hK hΔ0 hΔ1 j]
  set uM : ℝ := K * (1 + Δ)
  have hmU : 0 < m + uM := by linarith [mul_nonneg hK (by linarith : 0 ≤ 1 + Δ)]
  have hmc0 := multichoose_nonneg hm j
  have hle := intervalIntegral.integral_mono_on (by positivity)
    ((ftr_integrand_cont hm hK hΔ0 hΔ1 j).intervalIntegrable 0 (2 * π))
    (intervalIntegrable_const (μ := volume) (c := Ring.multichoose m j * (uM / (m + uM)) ^ j))
    fun θ _ ↦ by
      rw [ftr_integrand_eq hm hK hΔ0 hΔ1 j θ]; set u : ℝ := K * (1 + Δ * Real.cos θ)
      have hmu : 0 < m + u := ftr_den_pos hm hK hΔ0 hΔ1 θ
      have hu0 : 0 ≤ u := mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ])
      have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hΔ0
      have hu_le : u ≤ uM := by dsimp only [u, uM]; nlinarith
      have hpow : (u / (m + u)) ^ j ≤ (uM / (m + uM)) ^ j :=
        pow_le_pow_left₀ (div_nonneg hu0 hmu.le) (by rw [div_le_div_iff₀ hmu hmU]; nlinarith) j
      have hm_le : (m / (m + u)) ^ m ≤ 1 :=
        Real.rpow_le_one (div_nonneg hm.le hmu.le) ((div_le_one hmu).mpr (by linarith)) hm.le
      exact (mul_le_mul hm_le (mul_le_mul_of_nonneg_left hpow hmc0) (by positivity)
        zero_le_one).trans_eq (one_mul _)
  have hpi : (1 / (2 * π)) * (∫ _ in (0 : ℝ)..2 * π, Ring.multichoose m j *
      (uM / (m + uM)) ^ j) = Ring.multichoose m j * (uM / (m + uM)) ^ j := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero; field_simp
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hpi

/-- Exponential integrability of `exp (t * x)` under `fluctuatingTwoRayMeasure` for
`t < (m / (m + K * (1 + Δ))) * (2 * sigmaSq)⁻¹`. -/
theorem integrable_exp_mul_fluctuatingTwoRayMeasure {m K sigmaSq Δ t : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq)
    (ht : t < (m / (m + K * (1 + Δ))) * (2 * sigmaSq)⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (fluctuatingTwoRayMeasure m K sigmaSq Δ) := by
  set r : ℝ := (2 * sigmaSq)⁻¹; set uM : ℝ := K * (1 + Δ)
  have hr : 0 < r := by positivity
  have huM : 0 ≤ uM := mul_nonneg hK (by linarith)
  have hmU : 0 < m + uM := by linarith
  have htr : t < r := lt_of_lt_of_le ht (mul_le_of_le_one_left hr.le
    ((div_le_one hmU).mpr (by linarith)))
  have h1tr : 0 < 1 - t / r := sub_pos.mpr ((div_lt_one hr).mpr htr)
  set ρ : ℝ := (1 - t / r)⁻¹; set q : ℝ := (uM / (m + uM)) * ρ
  have habs_q : |q| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg huM hmU.le) (inv_pos.mpr h1tr).le),
      ← div_eq_mul_inv, div_lt_one h1tr]
    have ht_div : t / r < m / (m + uM) := (div_lt_iff₀ hr).mpr ht
    linarith [show 1 - m / (m + uM) = uM / (m + uM) by rw [one_sub_div hmU.ne']; congr 1; ring]
  rw [fluctuatingTwoRayMeasure_def]
  refine integrable_sum_measure (fun j ↦ (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure
        (by positivity) hr htr).smul_measure ENNReal.ofReal_ne_top)
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m) habs_q).summable.mul_left
        ρ))
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (a := (j : ℝ) + 1) (r := r)
    (by positivity) hr htr
  simp only [mgf, id_eq] at hmgf
  rw [show (fun x : ℝ ↦ ‖Real.exp (t * x)‖) = fun x : ℝ ↦ Real.exp (t * x) from
      funext fun x ↦ Real.norm_of_nonneg (Real.exp_pos _).le,
    integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j), hmgf,
    show -((j : ℝ) + 1) = (-1 : ℝ) + -(j : ℝ) by ring, Real.rpow_add h1tr, Real.rpow_neg_one,
    Real.rpow_neg h1tr.le, Real.rpow_natCast, ← inv_pow]
  have hw_le := fluctuatingTwoRayWeight_le_multichoose_one_add hm hK hΔ0 hΔ1 j
  exact (mul_le_mul_of_nonneg_right hw_le (by positivity)).trans_eq
    (by dsimp [q]; rw [mul_pow]; ring)

/-- Membership in `integrableExpSet id (fluctuatingTwoRayMeasure m K sigmaSq Δ)` below the
critical rate. -/
theorem mem_integrableExpSet_fluctuatingTwoRayMeasure {m K sigmaSq Δ t : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq)
    (ht : t < (m / (m + K * (1 + Δ))) * (2 * sigmaSq)⁻¹) :
    t ∈ integrableExpSet id (fluctuatingTwoRayMeasure m K sigmaSq Δ) :=
  integrable_exp_mul_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ ht

/-- Series formula for the MGF of the FTR distribution below the critical rate. -/
theorem mgf_id_fluctuatingTwoRayMeasure {m K sigmaSq Δ t : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq)
    (ht : t < (m / (m + K * (1 + Δ))) * (2 * sigmaSq)⁻¹) :
    mgf id (fluctuatingTwoRayMeasure m K sigmaSq Δ) t = ∑' j : ℕ,
      fluctuatingTwoRayWeight m K Δ j * (1 - 2 * sigmaSq * t) ^ (-((j : ℝ) + 1)) := by
  have hint := integrable_exp_mul_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ ht
  rw [fluctuatingTwoRayMeasure_def] at hint ⊢
  rw [show (id : ℝ → ℝ) = fun x ↦ x from rfl, mgf_sum_measure hint]; refine tsum_congr fun j ↦ ?_
  have hr : 0 < (2 * sigmaSq)⁻¹ := by positivity
  have htr : t < (2 * sigmaSq)⁻¹ := lt_of_lt_of_le ht (mul_le_of_le_one_left hr.le
    ((div_le_one (by positivity)).mpr (by linarith [mul_nonneg hK (by linarith : 0 ≤ 1 + Δ)])))
  rw [mgf_smul_measure, ENNReal.toReal_ofReal (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j),
    show (fun ω : ℝ ↦ ω) = id from rfl,
    TauCeti.Probability.mgf_id_gammaMeasure (by positivity) hr htr,
    show t / (2 * sigmaSq)⁻¹ = 2 * sigmaSq * t by rw [div_inv_eq_mul, mul_comm]]

private lemma fluctuatingTwoRayWeight_le_geometric_of_pos {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) {j : ℕ} (hj : 1 ≤ j) : fluctuatingTwoRayWeight m K Δ j ≤
      (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * ((m + 4 * K) / m) *
        (4 * K / (m + 4 * K)) ^ j := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hle0 : fluctuatingTwoRayWeight m K Δ (M + 1) ≤
      ∑' k : ℕ, fluctuatingTwoRayWeight m K Δ (M + 1 + k) := by
    simpa [add_comm (M + 1)] using (summable_ftr_weight_shift hm hK hΔ0 hΔ1 M).le_tsum 0
      fun k _ ↦ fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 _
  exact hle0.trans (tsum_fluctuatingTwoRayWeight_tail_le hm hK hΔ0 hΔ1 M)

/-- A real power `x ^ q` is integrable under `fluctuatingTwoRayMeasure` iff `-1 < q`. -/
theorem integrable_rpow_fluctuatingTwoRayMeasure_iff {m K sigmaSq Δ q : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    Integrable (fun x : ℝ ↦ x ^ q) (fluctuatingTwoRayMeasure m K sigmaSq Δ) ↔ -1 < q := by
  set r : ℝ := (2 * sigmaSq)⁻¹; have hr : 0 < r := by positivity
  constructor
  · intro hint
    have h0 : ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ 0) • gammaMeasure 1 r ≤
        fluctuatingTwoRayMeasure m K sigmaSq Δ := by
      rw [fluctuatingTwoRayMeasure_def]
      simpa only [Nat.cast_zero, zero_add] using Measure.le_sum (fun j : ℕ ↦
        ENNReal.ofReal (fluctuatingTwoRayWeight m K Δ j) • gammaMeasure ((j : ℝ) + 1) r) 0
    have hint0 := (integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (fluctuatingTwoRayWeight_zero_pos hm hK hΔ0 hΔ1))
      ENNReal.ofReal_ne_top).mp (hint.mono_measure h0)
    rwa [TauCeti.Probability.integrable_rpow_gammaMeasure_iff one_pos hr q] at hint0
  · intro hq; rw [fluctuatingTwoRayMeasure_def]
    refine integrable_sum_measure (fun j ↦ ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff
        (by positivity) hr q).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])).smul_measure
        ENNReal.ofReal_ne_top) ((summable_nat_add_iff 2).mp ?_)
    obtain ⟨N, hqN⟩ := exists_nat_ge q
    let C : ℝ := (2 * (m + 2 * K) / m) ^ (Nat.ceil m - 1) * ((m + 4 * K) / m)
    let ρ : ℝ := 4 * K / (m + 4 * K)
    have habs_ρ : |ρ| < 1 := by
      rw [abs_of_nonneg (by dsimp [ρ]; positivity)]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff 2).mpr (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
        (r := (N : ℝ) + 1) habs_ρ).summable).mul_left (C * r ^ (-q) * (N ! : ℝ)))
    have hae : (fun x : ℝ ↦ ‖x ^ q‖) =ᵐ[gammaMeasure ((↑(k + 2) : ℝ) + 1) r]
        fun x : ℝ ↦ x ^ q := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((↑(k + 2) : ℝ) + 1) r]
        with x hx; exact Real.norm_of_nonneg (Real.rpow_nonneg hx.le q)
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 (k + 2)),
      integral_congr_ae hae, TauCeti.Probability.integral_rpow_gammaMeasure (by positivity) hr
      (by linarith [Nat.cast_nonneg (α := ℝ) (k + 2)])]
    have hw_le := fluctuatingTwoRayWeight_le_geometric_of_pos hm hK hΔ0 hΔ1
      (j := k + 2) (by omega)
    have hG_mono := Real.Gamma_strictMonoOn_Ici.monotoneOn
      (by simp only [mem_Ici]; push_cast; linarith : (↑(k + 2) : ℝ) + 1 + q ∈ Ici (2 : ℝ))
      (by simp only [mem_Ici]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N] :
        (↑(k + 2) : ℝ) + 1 + (N : ℝ) ∈ Ici (2 : ℝ)) (by linarith)
    have hG_div : Real.Gamma ((↑(k + 2) : ℝ) + 1 + (N : ℝ)) / Real.Gamma ((↑(k + 2) : ℝ) + 1) =
        (N ! : ℝ) * Ring.multichoose ((N : ℝ) + 1) (k + 2) := by
      rw [multichoose_eq_gamma_div (by positivity) (k + 2),
        show (N : ℝ) + 1 + ↑(k + 2) = ↑(k + 2) + 1 + (N : ℝ) by ring,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
    have hGam0 : 0 ≤ Real.Gamma ((↑(k + 2) : ℝ) + 1 + q) :=
      Real.Gamma_nonneg_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (k + 2)])
    have hGam_le := (div_le_div_of_nonneg_right hG_mono
      (Real.Gamma_pos_of_pos (by positivity)).le).trans_eq hG_div
    calc fluctuatingTwoRayWeight m K Δ (k + 2) *
          (r ^ (-q) * Real.Gamma ((↑(k + 2) : ℝ) + 1 + q) / Real.Gamma ((↑(k + 2) : ℝ) + 1))
        = fluctuatingTwoRayWeight m K Δ (k + 2) * (r ^ (-q) *
            (Real.Gamma ((↑(k + 2) : ℝ) + 1 + q) / Real.Gamma ((↑(k + 2) : ℝ) + 1))) := by ring
      _ ≤ (C * ρ ^ (k + 2)) *
          (r ^ (-q) * ((N ! : ℝ) * Ring.multichoose ((N : ℝ) + 1) (k + 2))) := by gcongr
      _ = C * r ^ (-q) * (N ! : ℝ) *
          (Ring.multichoose ((N : ℝ) + 1) (k + 2) * ρ ^ (k + 2)) := by ring

/-- Any real power `x ^ q` with `-1 < q` is integrable under `fluctuatingTwoRayMeasure`. -/
theorem integrable_rpow_fluctuatingTwoRayMeasure {m K sigmaSq Δ q : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (hq : -1 < q) :
    Integrable (fun x : ℝ ↦ x ^ q) (fluctuatingTwoRayMeasure m K sigmaSq Δ) :=
  (integrable_rpow_fluctuatingTwoRayMeasure_iff hm hK hΔ0 hΔ1 hσ).mpr hq

/-- Series for the `q`-th real-power moment of `fluctuatingTwoRayMeasure` (`-1 < q`). -/
theorem integral_rpow_fluctuatingTwoRayMeasure {m K sigmaSq Δ q : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) (hq : -1 < q) :
    ∫ x : ℝ, x ^ q ∂fluctuatingTwoRayMeasure m K sigmaSq Δ =
      (2 * sigmaSq) ^ q * ∑' j : ℕ, fluctuatingTwoRayWeight m K Δ j *
        (Real.Gamma ((j : ℝ) + 1 + q) / Real.Gamma ((j : ℝ) + 1)) := by
  have hint := integrable_rpow_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ hq
  rw [fluctuatingTwoRayMeasure_def] at hint ⊢
  rw [integral_sum_measure hint, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  have hr : 0 < (2 * sigmaSq)⁻¹ := by positivity
  rw [integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (fluctuatingTwoRayWeight_nonneg hm hK hΔ0 hΔ1 j),
    TauCeti.Probability.integral_rpow_gammaMeasure (by positivity) hr
      (by linarith [Nat.cast_nonneg (α := ℝ) j]),
    Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]; ring

/-- The identity map is integrable under `fluctuatingTwoRayMeasure`. -/
theorem integrable_id_fluctuatingTwoRayMeasure {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    Integrable id (fluctuatingTwoRayMeasure m K sigmaSq Δ) := by
  simpa only [Real.rpow_one, Function.id_def] using
    integrable_rpow_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ (q := 1) (by norm_num)

private lemma tsum_fluctuatingTwoRayWeight_mul_succ {m K Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∑' j : ℕ, fluctuatingTwoRayWeight m K Δ j * ((j : ℝ) + 1) = 1 + K := by
  let u (θ : ℝ) : ℝ := K * (1 + Δ * Real.cos θ)
  let w (j : ℕ) (θ : ℝ) : ℝ := (1 / (2 * π)) * m * ((m / (m + u θ)) ^ m * (u θ / (m + u θ))) *
    (Ring.multichoose (m + 1) j * (u θ / (m + u θ)) ^ j)
  have hm2K : 0 < m + 2 * K := by linarith
  have hrew (j : ℕ) : ((j : ℝ) + 1) * fluctuatingTwoRayWeight m K Δ (j + 1) =
      ∫ θ in (0 : ℝ)..2 * π, w j θ := by
    rw [fluctuatingTwoRayWeight_eq_integral hm hK hΔ0 hΔ1 (j + 1),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [ftr_integrand_eq hm hK hΔ0 hΔ1 (j + 1) θ]
    have hmc : ((j : ℝ) + 1) * Ring.multichoose m (j + 1) = m * Ring.multichoose (m + 1) j := by
      rw [multichoose_eq_gamma_div hm (j + 1), multichoose_eq_gamma_div (by positivity) j,
        Real.Gamma_add_one hm.ne', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        show m + ((j : ℝ) + 1) = m + 1 + (j : ℝ) by ring]
      field_simp [(Real.Gamma_pos_of_pos hm).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
    dsimp only [w, u]; rw [pow_succ', show ((j : ℝ) + 1) * ((1 / (2 * π)) *
      ((m / (m + u θ)) ^ m * (Ring.multichoose m (j + 1) * (u θ / (m + u θ) *
        (u θ / (m + u θ)) ^ j)))) = (1 / (2 * π)) * ((m / (m + u θ)) ^ m * (u θ / (m + u θ))) *
      ((((j : ℝ) + 1) * Ring.multichoose m (j + 1)) * (u θ / (m + u θ)) ^ j) by ring, hmc]; ring
  have habs : |2 * K / (m + 2 * K)| < 1 := by
    rw [abs_of_nonneg (div_nonneg (by positivity) hm2K.le), div_lt_one hm2K]; linarith
  have hmaj := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m + 1)
    habs).summable.mul_left ((1 / (2 * π)) * m * (2 * K / (m + 2 * K)))
  have hint_K : ∫ θ in (0 : ℝ)..2 * π, (1 / (2 * π)) * u θ = K := by
    dsimp only [u]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero; field_simp
  have hcont (j : ℕ) : Continuous (w j) := by
    have hden : ∀ θ, m + u θ ≠ 0 := fun θ ↦ (ftr_den_pos hm hK hΔ0 hΔ1 θ).ne'
    exact Continuous.mul (Continuous.mul continuous_const (Continuous.mul
      (Continuous.rpow_const (Continuous.div continuous_const (by fun_prop) hden)
        fun θ ↦ Or.inl (div_pos hm (ftr_den_pos hm hK hΔ0 hΔ1 θ)).ne')
      (Continuous.div (by fun_prop) (by fun_prop) hden)))
      (Continuous.mul continuous_const ((Continuous.div (by fun_prop) (by fun_prop) hden).pow j))
  have hsum_succ : HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) * fluctuatingTwoRayWeight m K Δ (j + 1))
      K := by
    suffices HasSum (fun j : ℕ ↦ ∫ θ in (0 : ℝ)..2 * π, w j θ)
        (∫ θ in (0 : ℝ)..2 * π, (1 / (2 * π)) * u θ) by
      rw [hint_K] at this; exact this.congr_fun fun j ↦ hrew j
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ ↦ (1 / (2 * π)) *
        m * (2 * K / (m + 2 * K)) * (Ring.multichoose (m + 1) j * (2 * K / (m + 2 * K)) ^ j))
      (fun j ↦ (hcont j).aestronglyMeasurable) (fun j ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hmaj) (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun θ _ ↦ ?_)
    · have hmu : 0 < m + u θ := ftr_den_pos hm hK hΔ0 hΔ1 θ
      have hu0 : 0 ≤ u θ := mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ])
      have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hΔ0
      have hu2K : u θ ≤ 2 * K := by dsimp only [u]; nlinarith
      have hmc0 := multichoose_nonneg (by positivity : 0 < m + 1) j
      have hratio : u θ / (m + u θ) ≤ 2 * K / (m + 2 * K) := by
        rw [div_le_div_iff₀ hmu hm2K]; nlinarith
      have hpow := pow_le_pow_left₀ (div_nonneg hu0 hmu.le) hratio j
      have hm_le : (m / (m + u θ)) ^ m ≤ 1 :=
        Real.rpow_le_one (div_nonneg hm.le hmu.le) ((div_le_one hmu).mpr (by linarith)) hm.le
      have hnonneg : 0 ≤ w j θ := by
        dsimp only [w]; have := Real.rpow_nonneg (div_nonneg hm.le hmu.le) m; positivity
      rw [Real.norm_of_nonneg hnonneg]; dsimp only [w]
      have h1 : (m / (m + u θ)) ^ m * (u θ / (m + u θ)) ≤ 2 * K / (m + 2 * K) :=
        (mul_le_mul hm_le hratio (div_nonneg hu0 hmu.le) zero_le_one).trans_eq (one_mul _)
      gcongr
    · have hmu : 0 < m + u θ := ftr_den_pos hm hK hΔ0 hΔ1 θ
      have hu0 : 0 ≤ u θ := mul_nonneg hK (by nlinarith [Real.neg_one_le_cos θ])
      have habs_u : |u θ / (m + u θ)| < 1 := by
        rw [abs_of_nonneg (div_nonneg hu0 hmu.le), div_lt_one hmu]; linarith
      have hgeom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := m + 1)
        habs_u).mul_left ((1 / (2 * π)) * m * ((m / (m + u θ)) ^ m * (u θ / (m + u θ))))
      have hsub : 1 - u θ / (m + u θ) = m / (m + u θ) := by field_simp; ring
      have heq : (1 / (2 * π)) * m * ((m / (m + u θ)) ^ m * (u θ / (m + u θ))) *
          (1 / (1 - u θ / (m + u θ)) ^ (m + 1)) = (1 / (2 * π)) * u θ := by
        rw [hsub, Real.rpow_add (div_pos hm hmu), Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos (div_pos hm hmu) m).ne']
      rw [← heq]; exact hgeom.congr_fun fun _ ↦ by dsimp only [w]
  have hsum_j : HasSum (fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ j * (j : ℝ)) K := by
    rw [← hasSum_nat_add_iff' 1 (f := fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ j * (j : ℝ))]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    exact hsum_succ.congr_fun fun j ↦ by push_cast; ring
  exact (((hasSum_fluctuatingTwoRayWeight hm hK hΔ0 hΔ1).add hsum_j).congr_fun
    fun j ↦ by ring).tsum_eq

/-- Closed-form mean of `fluctuatingTwoRayMeasure`: `E[X] = 2 * sigmaSq * (1 + K)`. -/
@[simp]
theorem integral_id_fluctuatingTwoRayMeasure {m K sigmaSq Δ : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ : 0 < sigmaSq) :
    ∫ x : ℝ, x ∂fluctuatingTwoRayMeasure m K sigmaSq Δ = 2 * sigmaSq * (1 + K) := by
  have h := integral_rpow_fluctuatingTwoRayMeasure hm hK hΔ0 hΔ1 hσ (q := 1) (by norm_num)
  simp only [Real.rpow_one] at h
  have hrew : (fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ j *
      (Real.Gamma ((j : ℝ) + 1 + 1) / Real.Gamma ((j : ℝ) + 1))) =
      fun j : ℕ ↦ fluctuatingTwoRayWeight m K Δ j * ((j : ℝ) + 1) := by
    ext j; rw [Real.Gamma_add_one (by positivity),
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne']
  rw [h, hrew, tsum_fluctuatingTwoRayWeight_mul_succ hm hK hΔ0 hΔ1]

end ProbabilityTheory
