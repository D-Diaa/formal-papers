module

public import PaperLib.Probability.FreeConvolution.LevyKhintchine
public import PaperLib.Probability.Moments.Hamburger
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.FreeProbability.Cumulant.Series
public import TauCeti.Probability.FreeProbability.Law.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Probability.Distributions.Semicircle.Moments
import TauCeti.Probability.FreeProbability.Cumulant.Exponential
import TauCeti.Probability.FreeProbability.Semicircular.Law
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Free Cumulants of Measures, Laurent Expansions, and Cumulant Additivity

This module develops real free cumulants `κ_n(μ)` for Borel measures on `ℝ`, connects them to
Speicher's algebraic free cumulants on unital $C^*$-probability spaces via `PositiveLinearMap.law`,
proves convergent Laurent expansions at infinity for the Cauchy and Voiculescu transforms of
compactly supported probability measures, and derives the free-cumulant additivity characterization
of free additive convolution `freeAddConv`.

## Main declarations

* `ProbabilityTheory.measureFreeCumulant`, `ProbabilityTheory.measureFreeCumulant_zero`,
  `ProbabilityTheory.measureFreeCumulant_one`, `ProbabilityTheory.measureFreeCumulant_two`,
  `ProbabilityTheory.measureFreeCumulant_two_eq_variance`,
  `PositiveLinearMap.ofReal_measureFreeCumulant_law`,
  `ProbabilityTheory.abs_measureFreeCumulant_le_mul_pow`,
  `ProbabilityTheory.exists_pos_abs_measureFreeCumulant_le_pow`: real free cumulants of Borel
  measures on `ℝ`, low-order formulas, $C^*$-law compatibility, and exponential bounds under
  compact support.
* `ProbabilityTheory.hasSum_cauchyTransform_of_support_subset_Icc`,
  `ProbabilityTheory.cauchyTransform_eq_tsum_of_support_subset_Icc`,
  `ProbabilityTheory.voiculescuTransform_eq_tsum_measureFreeCumulant`: convergent Laurent
  expansions of `cauchyTransform` and `voiculescuTransform` at infinity.
* `ProbabilityTheory.eq_freeAddConv_iff_forall_measureFreeCumulant_add`,
  `PositiveLinearMap.law_eq_freeAddConv_iff_freeCumulant_add`,
  `PositiveLinearMap.law_add_eq_freeAddConv_of_isFreelyIndependent`: free-cumulant additivity
  criteria for `freeAddConv`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set Polynomial
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal PowerSeries ComplexOrder

namespace ProbabilityTheory

/-! ### Part 1: Free cumulants of Borel measures on `ℝ` -/

/-- The `n`-th real free cumulant `κ_n(μ)` of a Borel measure `μ` on `ℝ`. For `n ≥ 1`, this is the
`n`-th coefficient of the formal free cumulant series of `X ∈ ℝ[X]` with respect to the monomial
moment functional `X ^ k ↦ ∫ x ^ k ∂μ`; at `n = 0` it is set to `0` by convention. -/
def measureFreeCumulant (μ : Measure ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else PowerSeries.coeff n
    (TauCeti.freeCumulantSeries (momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ) Polynomial.X)

/-- Unfolding formula for `ProbabilityTheory.measureFreeCumulant`. -/
theorem measureFreeCumulant_def (μ : Measure ℝ) (n : ℕ) :
    measureFreeCumulant μ n =
      if n = 0 then 0
      else PowerSeries.coeff n
        (TauCeti.freeCumulantSeries (momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ) Polynomial.X) := by
  rw [measureFreeCumulant]

/-- By convention, the order-zero free cumulant `measureFreeCumulant μ 0` is `0`. -/
@[simp, grind =]
theorem measureFreeCumulant_zero (μ : Measure ℝ) : measureFreeCumulant μ 0 = 0 := by
  simp [measureFreeCumulant_def]

/-- For `n ≠ 0`, `measureFreeCumulant μ n` agrees with the `n`-th coefficient of the formal free
cumulant series of `μ`. -/
theorem measureFreeCumulant_of_ne_zero (μ : Measure ℝ) {n : ℕ} (hn : n ≠ 0) :
    measureFreeCumulant μ n =
      PowerSeries.coeff n
        (TauCeti.freeCumulantSeries (momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ) Polynomial.X) := by
  simp [measureFreeCumulant_def, hn]

/-- For every `n : ℕ`, `measureFreeCumulant μ (n + 1)` is the `n`-th coefficient of the formal
`R`-series of `μ`. -/
theorem measureFreeCumulant_succ_eq_coeff_rSeries (μ : Measure ℝ) (n : ℕ) :
    measureFreeCumulant μ (n + 1) =
      PowerSeries.coeff n
        (TauCeti.rSeries (momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ) Polynomial.X) := by
  rw [measureFreeCumulant_of_ne_zero μ (Nat.succ_ne_zero n), TauCeti.coeff_succ_freeCumulantSeries]

/-- All free cumulants of the zero measure vanish. -/
@[simp, grind =]
theorem measureFreeCumulant_zero_measure (n : ℕ) : measureFreeCumulant 0 n = 0 := by
  rcases n with _ | n
  · simp
  · rw [measureFreeCumulant_succ_eq_coeff_rSeries, TauCeti.coeff_rSeries,
      TauCeti.freeCumulant_eq_sum_mu_mul_partitionMoment]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨B, hB⟩ := σ.1.parts_nonempty Finset.univ_nonempty.ne_empty
    rw [TauCeti.partitionMoment_const, Finset.prod_eq_zero hB]
    · simp
    · rw [momentLinearMap_X_pow]; simp

/-- The first free cumulant `κ_1(μ)` is the mean `∫ x ∂μ`. -/
@[simp]
theorem measureFreeCumulant_one (μ : Measure ℝ) :
    measureFreeCumulant μ 1 = ∫ x : ℝ, x ∂μ := by
  rw [measureFreeCumulant_of_ne_zero μ one_ne_zero, TauCeti.coeff_one_freeCumulantSeries]
  simpa using momentLinearMap_X_pow (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) 1

/-- The second free cumulant `κ_2(μ)` equals `∫ x ^ 2 ∂μ - (∫ x ∂μ) ^ 2`. -/
theorem measureFreeCumulant_two (μ : Measure ℝ) :
    measureFreeCumulant μ 2 = (∫ x : ℝ, x ^ 2 ∂μ) - (∫ x : ℝ, x ∂μ) ^ 2 := by
  rw [measureFreeCumulant_of_ne_zero μ two_ne_zero, TauCeti.coeff_two_freeCumulantSeries,
    momentLinearMap_X_pow]
  have h1 : momentLinearMap (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) Polynomial.X = ∫ x : ℝ, x ∂μ := by
    simpa using momentLinearMap_X_pow (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) 1
  rw [h1]

/-- For a probability measure `μ` with finite second moment, `κ_2(μ)` is the variance of `μ`. -/
theorem measureFreeCumulant_two_eq_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    measureFreeCumulant μ 2 = variance id μ := by
  have hmem : MemLp id 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h2
  rw [measureFreeCumulant_two, variance_eq_sub hmem]
  simp [Pi.pow_apply]

/-- Two measures with identical polynomial moments have identical free cumulants. -/
theorem measureFreeCumulant_congr_moments {μ ν : Measure ℝ}
    (h : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂μ = ∫ x : ℝ, x ^ k ∂ν) (n : ℕ) :
    measureFreeCumulant μ n = measureFreeCumulant ν n := by
  simp only [measureFreeCumulant_def, funext h]

private lemma map_subst_of_constantCoeff_zero {R S : Type*} [CommRing R] [CommRing S]
    (ι : R →+* S) (f g : R⟦X⟧) (hg0 : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map ι (f.subst g) = (PowerSeries.map ι f).subst (PowerSeries.map ι g) := by
  have hg0' : PowerSeries.constantCoeff (PowerSeries.map ι g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, map_zero]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_eq_sum_range f hg0 n,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.map ι f) hg0' n, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [smul_eq_mul, map_mul, PowerSeries.coeff_map, ← map_pow]

private lemma momentLinearMap_one_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    momentLinearMap (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) 1 = 1 := by
  simpa using momentLinearMap_X_pow (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) 0

private lemma ae_abs_le_of_compl_Icc_eq_zero {μ : Measure ℝ} {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) : ∀ᵐ x : ℝ ∂μ, |x| ≤ R := by
  filter_upwards [ae_iff.mpr hsupp] with x hx
  exact abs_le.mpr hx

private lemma abs_integral_pow_le_of_support_subset_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (k : ℕ) :
    |∫ x : ℝ, x ^ k ∂μ| ≤ R ^ k := by
  calc |∫ x : ℝ, x ^ k ∂μ| = ‖∫ x : ℝ, x ^ k ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, ‖x ^ k‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, R ^ k ∂μ := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · refine (integrable_const (R ^ k)).mono (by fun_prop) ?_
          filter_upwards [ae_abs_le_of_compl_Icc_eq_zero hsupp] with x hx
          simp only [Real.norm_eq_abs, abs_pow, abs_abs, abs_of_nonneg (pow_nonneg hR k)]
          exact pow_le_pow_left₀ (abs_nonneg x) hx k
        · filter_upwards [ae_abs_le_of_compl_Icc_eq_zero hsupp] with x hx
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg x) hx k
    _ = R ^ k := by simp

/-- **Exponential growth bound for free cumulants of compactly supported probability measures.**
If `μ` is a probability measure supported in `[-R, R]` (`R ≥ 0`), then
`|measureFreeCumulant μ n| ≤ (16 * R) ^ n` for every `n : ℕ`. -/
theorem abs_measureFreeCumulant_le_mul_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (n : ℕ) :
    |measureFreeCumulant μ n| ≤ (16 * R) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [measureFreeCumulant_of_ne_zero μ hn, TauCeti.coeff_freeCumulantSeries, ← Real.norm_eq_abs]
    have hbound := TauCeti.norm_freeCumulant_const_le_pow
      (momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ) Polynomial.X
      (s := (Finset.univ : Finset (Fin n))) hR fun k _ _ ↦ by
        rw [momentLinearMap_X_pow, Real.norm_eq_abs]
        exact abs_integral_pow_le_of_support_subset_Icc μ hR hsupp k
    simpa using hbound

/-- Every compactly supported probability measure `μ` on `ℝ` has exponentially bounded free
cumulants: there exists `C > 0` such that `|measureFreeCumulant μ n| ≤ C ^ n` for all `n ≥ 1`. -/
theorem exists_pos_abs_measureFreeCumulant_le_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |measureFreeCumulant μ n| ≤ C ^ n := by
  refine ⟨16 * (R + 1), by positivity, fun n _ ↦ ?_⟩
  exact (abs_measureFreeCumulant_le_mul_pow μ hR hsupp n).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) n)

end ProbabilityTheory

namespace PositiveLinearMap

/-- **Compatibility of measure free cumulants with algebraic free cumulants.** For any state
`φ` (`φ 1 = 1`) on a unital $C^*$-algebra `A`, any selfadjoint element `a : A`, and any `n ≥ 1`,
the `n`-th free cumulant of the spectral law `φ.law a` coincides (in `ℂ`) with Speicher's free
cumulant `TauCeti.freeCumulant φ.toLinearMap (fun _ : Fin n ↦ a) Finset.univ`. -/
theorem ofReal_measureFreeCumulant_law {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) {a : A} (ha : IsSelfAdjoint a)
    {n : ℕ} (hn : 1 ≤ n) :
    ((ProbabilityTheory.measureFreeCumulant (φ.law a) n : ℝ) : ℂ) =
      TauCeti.freeCumulant φ.toLinearMap (fun _ : Fin n ↦ a) Finset.univ := by
  have hprob : IsProbabilityMeasure (φ.law a) := φ.isProbabilityMeasure_law hφ ha
  let ψ : ℝ[X] →ₗ[ℝ] ℝ := momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂(φ.law a)
  have hψ1 : ψ 1 = 1 := ProbabilityTheory.momentLinearMap_one_prob (φ.law a)
  have hmom_map : PowerSeries.map (algebraMap ℝ ℂ) (TauCeti.momentSeries ψ Polynomial.X) =
      TauCeti.momentSeries φ.toLinearMap a := by
    ext k
    rw [PowerSeries.coeff_map, TauCeti.coeff_momentSeries, TauCeti.coeff_momentSeries]
    simpa [ψ] using φ.ofReal_integral_pow_law ha k
  have hsubst_R := TauCeti.freeCumulantSeries_subst_X_mul_momentSeries (φ := ψ) Polynomial.X hψ1
  have hsubst_C :
      (PowerSeries.map (algebraMap ℝ ℂ) (TauCeti.freeCumulantSeries ψ Polynomial.X)).subst
        (PowerSeries.X * TauCeti.momentSeries φ.toLinearMap a) =
        TauCeti.momentSeries φ.toLinearMap a := by
    have hXM : PowerSeries.map (algebraMap ℝ ℂ)
        (PowerSeries.X * TauCeti.momentSeries ψ Polynomial.X) =
        PowerSeries.X * TauCeti.momentSeries φ.toLinearMap a := by
      rw [map_mul, PowerSeries.map_X, hmom_map]
    rw [← hXM, ← ProbabilityTheory.map_subst_of_constantCoeff_zero (algebraMap ℝ ℂ) _ _ (by simp),
      hsubst_R, hmom_map]
  have hseries := TauCeti.eq_freeCumulantSeries_of_subst_eq (φ := φ.toLinearMap) a hφ hsubst_C
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [ProbabilityTheory.measureFreeCumulant_of_ne_zero (φ.law a) hn0]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  simpa [PowerSeries.coeff_map, TauCeti.coeff_freeCumulantSeries, ψ] using hcoeff

/-- Shifted `R`-series form of `PositiveLinearMap.ofReal_measureFreeCumulant_law`. -/
theorem ofReal_measureFreeCumulant_succ_law {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) {a : A} (ha : IsSelfAdjoint a) (n : ℕ) :
    ((ProbabilityTheory.measureFreeCumulant (φ.law a) (n + 1) : ℝ) : ℂ) =
      PowerSeries.coeff n (TauCeti.rSeries φ.toLinearMap a) := by
  rw [ofReal_measureFreeCumulant_law φ hφ ha (Nat.succ_le_succ (Nat.zero_le n)),
    TauCeti.coeff_rSeries]

end PositiveLinearMap

namespace ProbabilityTheory

/-! ### Part 2: Convergent Laurent expansions of `cauchyTransform` and `voiculescuTransform` -/

/-- **Convergent Laurent expansion of the Cauchy transform.** If `μ` is a finite measure on `ℝ`
supported in `[-R, R]` and `R < ‖z‖`, then `∑_{n ≥ 0} (∫ x ^ n ∂μ) z ^ (-(n + 1))` converges to
`cauchyTransform μ z`. -/
theorem hasSum_cauchyTransform_of_support_subset_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun n : ℕ ↦ ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ) * z⁻¹ ^ (n + 1))
      (cauchyTransform μ z) := by
  have hae : ∀ᵐ x : ℝ ∂μ, ‖(x : ℂ) - 0‖ ≤ R := by
    filter_upwards [ae_abs_le_of_compl_Icc_eq_zero hsupp] with x hx
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hres := (hasSum_resolventTransform_of_ae_norm_le (μ := μ) hae (by simpa using hz)).neg
  rw [← cauchyTransform_def] at hres
  refine hres.congr_fun fun n ↦ ?_
  have hint : ∫ x : ℝ, ((x : ℂ) - 0) ^ n ∂μ = ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ) := by
    simp only [sub_zero, ← Complex.ofReal_pow, integral_complex_ofReal]
  rw [hint, sub_zero, neg_mul, neg_neg]

/-- `tsum` form of `ProbabilityTheory.hasSum_cauchyTransform_of_support_subset_Icc`. -/
theorem cauchyTransform_eq_tsum_of_support_subset_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {z : ℂ} (hz : R < ‖z‖) :
    cauchyTransform μ z = ∑' n : ℕ, ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ) * z⁻¹ ^ (n + 1) :=
  (hasSum_cauchyTransform_of_support_subset_Icc μ hsupp hz).tsum_eq.symm

private lemma hasFPowerSeriesOnBall_ofScalars_of_le_pow {c : ℕ → ℂ} {B C : ℝ}
    (hC : 0 < C) (hc : ∀ n : ℕ, ‖c n‖ ≤ B * C ^ n) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal C⁻¹) := by
  have hrad : ENNReal.ofReal C⁻¹ ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    have hnn : ENNReal.ofReal C⁻¹ = ((Real.toNNReal C⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal]
    rw [hnn]
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound B fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ (by positivity)]
    calc ‖c n‖ * C⁻¹ ^ n ≤ (B * C ^ n) * C⁻¹ ^ n :=
          mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = B * (C * C⁻¹) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = B := by rw [mul_inv_cancel₀ hC.ne', one_pow, mul_one]
  have hpos : 0 < ENNReal.ofReal C⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)
  exact ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (hpos.trans_le hrad)).mono hpos hrad

private lemma eq_formalMultilinearSeries_of_taylorSeries_eq {f g : ℂ → ℂ}
    {p q : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0)
    (ht : TauCeti.taylorSeries f 0 = TauCeti.taylorSeries g 0) :
    f =ᶠ[𝓝 0] g := by
  have hpq : p = q := by
    funext n
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    have hcoeff : p.coeff n = q.coeff n := by
      rw [← hf.coeff_taylorSeries, ← hg.coeff_taylorSeries, ht]
    have hv : v = fun i ↦ v i • (1 : ℂ) := by ext i; simp
    rw [hv, (p n).map_smul_univ, (q n).map_smul_univ]
    exact congrArg ((∏ i, v i) • ·) hcoeff
  subst hpq
  obtain ⟨r₁, hr₁⟩ := hf
  obtain ⟨r₂, hr₂⟩ := hg
  have hpos : 0 < min r₁ r₂ := lt_min hr₁.r_pos hr₂.r_pos
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hpos] with w hw
  have hw₁ : w ∈ Metric.eball (0 : ℂ) r₁ :=
    Metric.eball_subset_eball (min_le_left _ _) hw
  have hw₂ : w ∈ Metric.eball (0 : ℂ) r₂ :=
    Metric.eball_subset_eball (min_le_right _ _) hw
  have h1 := hr₁.hasSum (by simpa using hw₁)
  have h2 := hr₂.hasSum (by simpa using hw₂)
  simp only [zero_add] at h1 h2
  exact h1.unique h2

private lemma moment_cumulant_analytic_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    let C₀ : ℝ := 16 * (R + 1)
    let m : ℕ → ℂ := fun n ↦ ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ)
    let κ : ℕ → ℂ := fun n ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ)
    let M_fn : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum m
    let r_fn : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum κ
    ∀ w : ℂ, ‖w‖ < (4 * C₀)⁻¹ →
      ‖w * M_fn w‖ < C₀⁻¹ ∧ M_fn w = 1 + (w * M_fn w) * r_fn (w * M_fn w) := by
  intro C₀ m κ M_fn r_fn
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hRC₀ : R ≤ C₀ := by dsimp [C₀]; linarith
  have hm_bd (n : ℕ) : ‖m n‖ ≤ 1 * C₀ ^ n := by
    rw [one_mul]
    calc ‖m n‖ = |∫ x : ℝ, x ^ n ∂μ| := by simp [m]
      _ ≤ R ^ n := abs_integral_pow_le_of_support_subset_Icc μ hR hsupp n
      _ ≤ C₀ ^ n := pow_le_pow_left₀ hR hRC₀ n
  have hκ_bd (n : ℕ) : ‖κ n‖ ≤ C₀ * C₀ ^ n := by
    have h1 := abs_measureFreeCumulant_le_mul_pow μ hR hsupp (n + 1)
    calc ‖κ n‖ = |measureFreeCumulant μ (n + 1)| := by simp [κ]
      _ ≤ (16 * R) ^ (n + 1) := h1
      _ ≤ C₀ ^ (n + 1) := pow_le_pow_left₀ (by positivity) (by dsimp [C₀]; linarith) _
      _ = C₀ * C₀ ^ n := by rw [pow_succ']
  have hM_ball := hasFPowerSeriesOnBall_ofScalars_of_le_pow hC₀ hm_bd
  have hr_ball := hasFPowerSeriesOnBall_ofScalars_of_le_pow hC₀ hκ_bd
  let ρ : ℝ := (4 * C₀)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < C₀⁻¹ := by
    dsimp [ρ]; rw [inv_lt_inv₀ (by positivity) hC₀]; linarith
  have hM_an_ball : AnalyticOnNhd ℂ M_fn (Metric.ball 0 C₀⁻¹) := fun w hw ↦ by
    refine hM_ball.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hC₀)).mpr (by simpa using hw)
  have hr_an_ball : AnalyticOnNhd ℂ r_fn (Metric.ball 0 C₀⁻¹) := fun u hu ↦ by
    refine hr_ball.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hC₀)).mpr (by simpa using hu)
  let u_fn : ℂ → ℂ := fun w ↦ w * M_fn w
  have hu_norm : ∀ w : ℂ, ‖w‖ < ρ → ‖u_fn w‖ < C₀⁻¹ := fun w hw ↦ by
    have hq0 : 0 ≤ C₀ * ‖w‖ := by positivity
    have hq1 : C₀ * ‖w‖ < 1 / 4 := by
      have : C₀ * ‖w‖ < C₀ * (4 * C₀)⁻¹ := mul_lt_mul_of_pos_left hw hC₀
      field_simp [hC₀.ne'] at this ⊢; linarith
    have hterm_le (n : ℕ) : ‖m n • w ^ n‖ ≤ (C₀ * ‖w‖) ^ n := by
      rw [smul_eq_mul, norm_mul, norm_pow]
      calc ‖m n‖ * ‖w‖ ^ n ≤ (1 * C₀ ^ n) * ‖w‖ ^ n :=
            mul_le_mul_of_nonneg_right (hm_bd n) (by positivity)
        _ = (C₀ * ‖w‖) ^ n := by rw [one_mul, ← mul_pow]
    have hsum_norm : Summable (fun n : ℕ ↦ ‖m n • w ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
        (summable_geometric_of_lt_one hq0 (hq1.trans (by norm_num)))
    have hMw_le : ‖M_fn w‖ ≤ (1 - C₀ * ‖w‖)⁻¹ := by
      dsimp only [M_fn]
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      calc ‖∑' n : ℕ, m n • w ^ n‖
          ≤ ∑' n : ℕ, ‖m n • w ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' n : ℕ, (C₀ * ‖w‖) ^ n :=
            hsum_norm.tsum_le_tsum hterm_le
              (summable_geometric_of_lt_one hq0 (hq1.trans (by norm_num)))
        _ = (1 - C₀ * ‖w‖)⁻¹ := tsum_geometric_of_lt_one hq0 (hq1.trans (by norm_num))
    have hinv_le : (1 - C₀ * ‖w‖)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by positivity)]; linarith
    calc ‖u_fn w‖ = ‖w‖ * ‖M_fn w‖ := norm_mul w _
      _ ≤ ρ * (4 / 3) := mul_le_mul hw.le (hMw_le.trans hinv_le) (norm_nonneg _) hρ.le
      _ < C₀⁻¹ := by
          dsimp [ρ]
          have : (4 * C₀)⁻¹ * (4 / 3 : ℝ) = (3 : ℝ)⁻¹ * C₀⁻¹ := by field_simp [hC₀.ne']
          rw [this]
          exact mul_lt_of_lt_one_left (inv_pos.mpr hC₀) (by norm_num)
  let rhs : ℂ → ℂ := fun w ↦ 1 + u_fn w * r_fn (u_fn w)
  have hu_an_ball : AnalyticOnNhd ℂ u_fn (Metric.ball 0 ρ) := fun w hw ↦
    analyticAt_id.mul (hM_an_ball w (Metric.ball_subset_ball hρ_lt.le hw))
  have hrhs_an_ball : AnalyticOnNhd ℂ rhs (Metric.ball 0 ρ) := fun w hw ↦ by
    have huw : u_fn w ∈ Metric.ball (0 : ℂ) C₀⁻¹ := by
      simpa using hu_norm w (by simpa using hw)
    exact analyticAt_const.add ((hu_an_ball w hw).mul ((hr_an_ball _ huw).comp (hu_an_ball w hw)))
  let ψ : ℝ[X] →ₗ[ℝ] ℝ := momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ
  let M_ps : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℝ ℂ) (TauCeti.momentSeries ψ Polynomial.X)
  let r_ps : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℝ ℂ) (TauCeti.rSeries ψ Polynomial.X)
  let U_ps : ℂ⟦X⟧ := PowerSeries.X * M_ps
  have hM_ts : TauCeti.taylorSeries M_fn 0 = M_ps := by
    ext n
    rw [hM_ball.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      PowerSeries.coeff_map, TauCeti.coeff_momentSeries]
    simp [ψ, m]
  have hu_ts : TauCeti.taylorSeries u_fn 0 = U_ps := by
    have hid : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
    have hX : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = PowerSeries.X := by
      simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
    change TauCeti.taylorSeries ((fun w : ℂ ↦ w) * M_fn) 0 = PowerSeries.X * M_ps
    rw [TauCeti.taylorSeries_mul hid (hM_an_ball 0 (Metric.mem_ball_self (inv_pos.mpr hC₀))),
      hX, hM_ts]
  have hfeq_ps : M_ps = 1 + U_ps * r_ps.subst U_ps := by
    have hψ1 : ψ 1 = 1 := momentLinearMap_one_prob μ
    have hR_eq := TauCeti.momentSeries_eq_one_add_X_mul_momentSeries_mul_rSeries_subst
      (φ := ψ) Polynomial.X hψ1
    have hmap := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) hR_eq
    have hXM : PowerSeries.map (algebraMap ℝ ℂ)
        (PowerSeries.X * TauCeti.momentSeries ψ Polynomial.X) = U_ps := by
      rw [map_mul, PowerSeries.map_X]
    rw [map_add, map_one, map_mul, map_subst_of_constantCoeff_zero (algebraMap ℝ ℂ) _ _ (by simp),
      hXM] at hmap
    exact hmap
  have hrhs_ts : TauCeti.taylorSeries rhs 0 = M_ps := by
    ext n
    let tail_fn : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum fun j ↦ κ (j + n)
    have htail_ball : HasFPowerSeriesOnBall tail_fn
        (FormalMultilinearSeries.ofScalars ℂ fun j ↦ κ (j + n)) 0 (ENNReal.ofReal C₀⁻¹) :=
      hasFPowerSeriesOnBall_ofScalars_of_le_pow hC₀ fun j ↦ by
        calc ‖κ (j + n)‖ ≤ C₀ * C₀ ^ (j + n) := hκ_bd (j + n)
          _ = C₀ ^ (n + 1) * C₀ ^ j := by rw [pow_add, pow_succ']; ring
    have hu0 : u_fn 0 = 0 := by simp [u_fn]
    have hu0_an : AnalyticAt ℂ u_fn 0 := hu_an_ball 0 (Metric.mem_ball_self hρ)
    have htail_comp_an : AnalyticAt ℂ (tail_fn ∘ u_fn) 0 :=
      (hu0.symm ▸ htail_ball.hasFPowerSeriesAt.analyticAt).comp hu0_an
    let poly_fn : ℂ → ℂ := fun w ↦ 1 + u_fn w * ∑ k ∈ Finset.range n, κ k * (u_fn w) ^ k
    let rem_fn : ℂ → ℂ := fun w ↦ (u_fn w) ^ (n + 1) * tail_fn (u_fn w)
    have hrhs_decomp : rhs =ᶠ[𝓝 0] poly_fn + rem_fn := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with w hw
      have huw : ‖u_fn w‖ < C₀⁻¹ := hu_norm w (by simpa using hw)
      have hsum_κ : Summable (fun k : ℕ ↦ κ k * (u_fn w) ^ k) := by
        have hm_eb : u_fn w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal C₀⁻¹) := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
          exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hC₀)).mpr huw
        have hs := hr_ball.hasSum (by simpa using hm_eb)
        simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
        exact hs.summable
      dsimp only [rhs, poly_fn, rem_fn, Pi.add_apply, r_fn, tail_fn]
      rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
      simp only [smul_eq_mul]
      rw [← hsum_κ.sum_add_tsum_nat_add n]
      have hfactor : (∑' j : ℕ, κ (j + n) * (u_fn w) ^ (j + n)) =
          (u_fn w) ^ n * ∑' j : ℕ, κ (j + n) * (u_fn w) ^ j := by
        rw [← tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [pow_add]; ring
      rw [hfactor]
      ring
    have hpoly_an : AnalyticAt ℂ poly_fn 0 := by
      refine analyticAt_const.add (hu0_an.mul ?_)
      have hsum_an : AnalyticAt ℂ (∑ k ∈ Finset.range n, fun w ↦ κ k * (u_fn w) ^ k) 0 :=
        Finset.analyticAt_sum (Finset.range n) fun k _ ↦ analyticAt_const.mul (hu0_an.pow k)
      exact hsum_an.congr (Eventually.of_forall fun w ↦ by simp)
    have hrem_an : AnalyticAt ℂ rem_fn 0 := (hu0_an.pow (n + 1)).mul htail_comp_an
    have hrem_coeff : PowerSeries.coeff n (TauCeti.taylorSeries rem_fn 0) = 0 := by
      change PowerSeries.coeff n (TauCeti.taylorSeries (u_fn ^ (n + 1) * (tail_fn ∘ u_fn)) 0) = 0
      rw [TauCeti.taylorSeries_mul (hu0_an.pow (n + 1)) htail_comp_an,
        TauCeti.taylorSeries_pow hu0_an (n + 1), hu_ts]
      have hpow : U_ps ^ (n + 1) * TauCeti.taylorSeries (tail_fn ∘ u_fn) 0 =
          PowerSeries.X ^ (n + 1) * (M_ps ^ (n + 1) * TauCeti.taylorSeries (tail_fn ∘ u_fn) 0) := by
        dsimp [U_ps]; rw [mul_pow, mul_assoc]
      rw [hpow, PowerSeries.coeff_X_pow_mul']
      simp
    have hpoly_ts : TauCeti.taylorSeries poly_fn 0 =
        1 + U_ps * ∑ k ∈ Finset.range n, PowerSeries.C (κ k) * U_ps ^ k := by
      have hsum_ts : ∀ m : ℕ,
          AnalyticAt ℂ (fun w ↦ ∑ k ∈ Finset.range m, κ k * (u_fn w) ^ k) 0 ∧
          TauCeti.taylorSeries (fun w ↦ ∑ k ∈ Finset.range m, κ k * (u_fn w) ^ k) 0 =
            ∑ k ∈ Finset.range m, PowerSeries.C (κ k) * U_ps ^ k := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact ⟨analyticAt_const, by simp⟩
        | succ m ihm =>
          have hterm_an : AnalyticAt ℂ (fun w ↦ κ m * (u_fn w) ^ m) 0 :=
            analyticAt_const.mul (hu0_an.pow m)
          have hfn_eq : (fun w ↦ ∑ k ∈ Finset.range (m + 1), κ k * (u_fn w) ^ k) =
              (fun w ↦ ∑ k ∈ Finset.range m, κ k * (u_fn w) ^ k) +
                (fun w ↦ κ m * (u_fn w) ^ m) := by
            ext w; simp [Finset.sum_range_succ]
          refine ⟨hfn_eq ▸ ihm.1.add hterm_an, ?_⟩
          rw [hfn_eq, TauCeti.taylorSeries_add ihm.1 hterm_an, ihm.2, Finset.sum_range_succ]
          congr 1
          change TauCeti.taylorSeries ((fun _ ↦ κ m) * u_fn ^ m) 0 = _
          rw [TauCeti.taylorSeries_mul analyticAt_const (hu0_an.pow m),
            TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hu0_an m, hu_ts]
      change TauCeti.taylorSeries
        ((fun _ ↦ (1 : ℂ)) + u_fn * (fun w ↦ ∑ k ∈ Finset.range n, κ k * (u_fn w) ^ k)) 0 = _
      rw [TauCeti.taylorSeries_add analyticAt_const (hu0_an.mul (hsum_ts n).1),
        TauCeti.taylorSeries_const, map_one, TauCeti.taylorSeries_mul hu0_an (hsum_ts n).1,
        hu_ts, (hsum_ts n).2]
    rw [TauCeti.taylorSeries_congr hrhs_decomp, TauCeti.taylorSeries_add hpoly_an hrem_an,
      map_add, hrem_coeff, add_zero, hpoly_ts, hfeq_ps]
    rcases n with _ | m_idx
    · simp [U_ps]
    · have h1_0 : PowerSeries.coeff (m_idx + 1) (1 : ℂ⟦X⟧) = 0 := by simp
      rw [map_add, map_add, h1_0, zero_add, zero_add]
      have hU_mul (f : ℂ⟦X⟧) : PowerSeries.coeff (m_idx + 1) (U_ps * f) =
          PowerSeries.coeff m_idx (M_ps * f) := by
        dsimp [U_ps]; rw [mul_assoc, PowerSeries.coeff_succ_X_mul]
      rw [hU_mul, hU_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq ↦ congrArg (PowerSeries.coeff pq.1 M_ps * ·) ?_
      have hpq2 : pq.2 ≤ m_idx := by
        have := Finset.mem_antidiagonal.mp hpq; omega
      rw [PowerSeries.coeff_subst_eq_sum_range r_ps (by simp [U_ps]) pq.2, map_sum]
      have hsub : Finset.range (pq.2 + 1) ⊆ Finset.range (m_idx + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hκd : PowerSeries.coeff d r_ps = κ d := by
          simp [r_ps, κ, ψ, measureFreeCumulant_succ_eq_coeff_rSeries]
        rw [PowerSeries.coeff_C_mul, smul_eq_mul, hκd]
      · intro d _ hd_not
        have hd_gt : pq.2 < d := by simp only [Finset.mem_range, not_lt] at hd_not; omega
        have hdvd : PowerSeries.X ^ d ∣ PowerSeries.C (κ d) * U_ps ^ d := by
          dsimp [U_ps]; rw [mul_pow]
          exact ⟨PowerSeries.C (κ d) * M_ps ^ d, by ring⟩
        rcases hdvd with ⟨q_ps, hq_ps⟩
        rw [hq_ps, PowerSeries.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hd_gt]
  obtain ⟨p_rhs, hp_rhs⟩ := hrhs_an_ball 0 (Metric.mem_ball_self hρ)
  have hev := eq_formalMultilinearSeries_of_taylorSeries_eq hM_ball.hasFPowerSeriesAt hp_rhs
    (hM_ts.trans hrhs_ts.symm)
  have heqOn :=
    (hM_an_ball.mono (Metric.ball_subset_ball hρ_lt.le)).eqOn_of_preconnected_of_eventuallyEq
      hrhs_an_ball (convex_ball 0 ρ).isPreconnected (Metric.mem_ball_self hρ) hev
  intro w hw
  exact ⟨hu_norm w hw, heqOn (mem_ball_zero_iff.mpr hw)⟩

/-- **Convergent Laurent expansion of the Voiculescu transform at infinity.** If `μ` is a
probability measure on `ℝ` supported in `[-R, R]` (`R ≥ 0`), then for every aperture `α > 0` there
exists a height `β > 0` such that on `uhpTruncCone α β`, the series
`∑_{n ≥ 0} κ_{n + 1}(μ) z ^ (-n)` is summable and equals `voiculescuTransform μ z`. -/
theorem voiculescuTransform_eq_tsum_measureFreeCumulant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform μ z =
        ∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * z⁻¹ ^ n := by
  let C₀ : ℝ := 16 * (R + 1)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hid := moment_cumulant_analytic_identity μ hR hsupp
  obtain ⟨β₁, hβ₁, -, -, hspec⟩ := exists_cone_recipCauchyInv_of_isTightMeasureSet
    (fun _ : Unit ↦ μ) (by simpa [Set.range_const] using isTightMeasureSet_singleton (μ := μ))
    hα one_pos
  let β : ℝ := max β₁ (8 * C₀ + 2)
  have hβ : 0 < β := lt_max_of_lt_left hβ₁
  refine ⟨β, hβ, fun ζ hζ ↦ ?_⟩
  have hζ₁ : ζ ∈ uhpTruncCone α β₁ :=
    uhpTruncCone_mono le_rfl (le_max_left _ _) hβ.le hζ
  obtain ⟨-, hw_ball, hw_cone, hw_eq⟩ := hspec () ζ hζ₁
  let z := recipCauchyInv μ ζ
  have hζ_im : 8 * C₀ + 2 < ζ.im :=
    lt_of_le_of_lt (le_max_right _ _) (mem_uhpTruncCone_iff.mp hζ).1
  have hz_im_pos : 0 < z.im := (half_pos hβ₁).trans (mem_uhpTruncCone_iff.mp hw_cone).1
  have hz_im_gt : 4 * C₀ < z.im := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw_ball
    have him := (abs_le.mp ((Complex.abs_im_le_norm (z - ζ)).trans hw_ball)).1
    rw [Complex.sub_im] at him
    linarith
  have hz_norm_gt : 4 * C₀ < ‖z‖ :=
    hz_im_gt.trans_le (by simpa [abs_of_pos hz_im_pos] using Complex.abs_im_le_norm z)
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 4 * C₀).trans hz_norm_gt)
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hζ_im; linarith
  have hw_small : ‖z⁻¹‖ < (4 * C₀)⁻¹ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hz_ne) (by positivity)).mpr hz_norm_gt
  have hR_lt_z : R < ‖z‖ := by
    have : R < 4 * C₀ := by dsimp [C₀]; linarith
    exact this.trans hz_norm_gt
  have hGz_tsum : z⁻¹ * FormalMultilinearSeries.ofScalarsSum
      (fun n : ℕ ↦ ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ)) z⁻¹ = cauchyTransform μ z := by
    rw [cauchyTransform_eq_tsum_of_support_subset_Icc μ hsupp hR_lt_z,
      FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by simp only [smul_eq_mul, pow_succ]; ring
  have hfeq := (hid z⁻¹ hw_small).2
  have hmul_z := congrArg (z⁻¹ * ·) hfeq
  rw [hGz_tsum] at hmul_z
  have hG_eq_inv : cauchyTransform μ z = ζ⁻¹ := by
    have hF : (cauchyTransform μ z)⁻¹ = ζ := by rwa [← recipCauchyTransform_def]
    rw [← hF, inv_inv]
  have hz_eq : z = ζ + FormalMultilinearSeries.ofScalarsSum
      (fun n : ℕ ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ)) ζ⁻¹ := by
    let r_ζ : ℂ := FormalMultilinearSeries.ofScalarsSum
      (fun n : ℕ ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ)) ζ⁻¹
    have h1 : z * ζ⁻¹ = 1 + ζ⁻¹ * r_ζ := by
      have h1' : z * cauchyTransform μ z =
          1 + cauchyTransform μ z * FormalMultilinearSeries.ofScalarsSum
            (fun n : ℕ ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ)) (cauchyTransform μ z) := by
        conv_lhs => rw [hmul_z]
        rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
      simpa only [hG_eq_inv, r_ζ] using h1'
    calc z = (z * ζ⁻¹) * ζ := by rw [mul_assoc, inv_mul_cancel₀ hζ_ne, mul_one]
      _ = (1 + ζ⁻¹ * r_ζ) * ζ := by rw [h1]
      _ = ζ + (ζ * ζ⁻¹) * r_ζ := by ring
      _ = ζ + r_ζ := by rw [mul_inv_cancel₀ hζ_ne, one_mul]
  rw [voiculescuTransform_def]
  change z - ζ = _
  rw [hz_eq, add_sub_cancel_left, FormalMultilinearSeries.ofScalars_sum_eq]
  simp [smul_eq_mul]

private lemma summable_measureFreeCumulant_mul_inv_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {z : ℂ}
    (hz : 16 * (R + 1) < ‖z‖) :
    Summable (fun n : ℕ ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * z⁻¹ ^ n) := by
  let C₀ : ℝ := 16 * (R + 1)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hz0 : 0 < ‖z‖ := hC₀.trans hz
  have hq : C₀ * ‖z⁻¹‖ < 1 := by
    rw [norm_inv, ← div_eq_mul_inv, div_lt_one hz0]
    exact hz
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hq).mul_left C₀)
    fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |measureFreeCumulant μ (n + 1)| * ‖z⁻¹‖ ^ n
      ≤ (16 * R) ^ (n + 1) * ‖z⁻¹‖ ^ n :=
        mul_le_mul_of_nonneg_right (abs_measureFreeCumulant_le_mul_pow μ hR hsupp (n + 1))
          (by positivity)
    _ ≤ C₀ ^ (n + 1) * ‖z⁻¹‖ ^ n :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by dsimp [C₀]; linarith) _) (by positivity)
    _ = C₀ * (C₀ * ‖z⁻¹‖) ^ n := by rw [pow_succ', mul_assoc, ← mul_pow]

/-! ### Part 3: Free-cumulant additivity criterion for `freeAddConv` -/

/-- **Free-cumulant additivity criterion for `freeAddConv`.** For compactly supported Borel
probability measures `μ, ν, τ` on `ℝ`, `τ = freeAddConv μ ν` if and only if
`measureFreeCumulant τ n = measureFreeCumulant μ n + measureFreeCumulant ν n` for all `n ≥ 1`. -/
theorem eq_freeAddConv_iff_forall_measureFreeCumulant_add {μ ν τ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hμ : ∃ R ≥ 0, μ (Set.Icc (-R) R)ᶜ = 0)
    (hν : ∃ R ≥ 0, ν (Set.Icc (-R) R)ᶜ = 0)
    (hτ : ∃ R ≥ 0, τ (Set.Icc (-R) R)ᶜ = 0) :
    τ = freeAddConv μ ν ↔
      ∀ n : ℕ, 1 ≤ n →
        measureFreeCumulant τ n = measureFreeCumulant μ n + measureFreeCumulant ν n := by
  rcases hμ with ⟨Rμ, hRμ, hsupp_μ⟩
  rcases hν with ⟨Rν, hRν, hsupp_ν⟩
  rcases hτ with ⟨Rτ, hRτ, hsupp_τ⟩
  obtain ⟨βμ, _, hexp_μ⟩ := voiculescuTransform_eq_tsum_measureFreeCumulant μ hRμ hsupp_μ one_pos
  obtain ⟨βν, _, hexp_ν⟩ := voiculescuTransform_eq_tsum_measureFreeCumulant ν hRν hsupp_ν one_pos
  obtain ⟨βτ, _, hexp_τ⟩ := voiculescuTransform_eq_tsum_measureFreeCumulant τ hRτ hsupp_τ one_pos
  let Rmax : ℝ := max Rμ (max Rν Rτ)
  let Cmax : ℝ := 16 * (Rmax + 1)
  have hCmax : 0 < Cmax := by
    have : 0 ≤ Rmax := le_trans hRμ (le_max_left _ _)
    dsimp [Cmax]; positivity
  let B₀ : ℝ := max (max βμ (max βν βτ)) (Cmax + 1)
  have hB₀ : 0 < B₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨fun h_eq n hn ↦ ?_, fun hadd ↦ ?_⟩
  · obtain ⟨β_add, _, hphi_add⟩ := voiculescuTransform_freeAddConv μ ν one_pos
    let B : ℝ := max B₀ β_add
    have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
    let c_τ : ℕ → ℂ := fun k ↦ ((measureFreeCumulant τ (k + 1) : ℝ) : ℂ)
    let c_μν : ℕ → ℂ := fun k ↦
      ((measureFreeCumulant μ (k + 1) + measureFreeCumulant ν (k + 1) : ℝ) : ℂ)
    have hc_τ_bd (k : ℕ) : ‖c_τ k‖ ≤ Cmax * Cmax ^ k := by
      have h1 := abs_measureFreeCumulant_le_mul_pow τ hRτ hsupp_τ (k + 1)
      have hR_le : Rτ ≤ Rmax := le_trans (le_max_right _ _) (le_max_right _ _)
      calc ‖c_τ k‖ = |measureFreeCumulant τ (k + 1)| := by simp [c_τ]
        _ ≤ (16 * Rτ) ^ (k + 1) := h1
        _ ≤ Cmax ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by dsimp [Cmax]; linarith) _
        _ = Cmax * Cmax ^ k := by rw [pow_succ']
    have hc_μν_bd (k : ℕ) : ‖c_μν k‖ ≤ (2 * Cmax) * Cmax ^ k := by
      have h1 := abs_measureFreeCumulant_le_mul_pow μ hRμ hsupp_μ (k + 1)
      have h2 := abs_measureFreeCumulant_le_mul_pow ν hRν hsupp_ν (k + 1)
      have hR1 : Rμ ≤ Rmax := le_max_left _ _
      have hR2 : Rν ≤ Rmax := le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖c_μν k‖ = |measureFreeCumulant μ (k + 1) + measureFreeCumulant ν (k + 1)| := by
            dsimp only [c_μν]; rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |measureFreeCumulant μ (k + 1)| + |measureFreeCumulant ν (k + 1)| := abs_add_le _ _
        _ ≤ (16 * Rμ) ^ (k + 1) + (16 * Rν) ^ (k + 1) := add_le_add h1 h2
        _ ≤ Cmax ^ (k + 1) + Cmax ^ (k + 1) := add_le_add
            (pow_le_pow_left₀ (by positivity) (by dsimp [Cmax]; linarith) _)
            (pow_le_pow_left₀ (by positivity) (by dsimp [Cmax]; linarith) _)
        _ = (2 * Cmax) * Cmax ^ k := by rw [pow_succ']; ring
    have hf_τ := hasFPowerSeriesOnBall_ofScalars_of_le_pow hCmax hc_τ_bd
    have hf_μν := hasFPowerSeriesOnBall_ofScalars_of_le_pow hCmax hc_μν_bd
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
        FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_τ w =
          FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_μν w := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let y : ℝ := max (B + 1) (2 / δ + 1)
      have hyB : B < y := lt_of_lt_of_le (lt_add_one B) (le_max_left _ _)
      have hy0 : 0 < y := hB.trans hyB
      let z : ℂ := (y : ℂ) * I
      have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') I_ne_zero
      have hnorm_z : ‖z‖ = y := by simp [z, abs_of_pos hy0]
      refine ⟨z⁻¹, hball ⟨?_, inv_ne_zero hz_ne⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_inv, hnorm_z]
        have hyδ : 2 / δ < y := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        rw [inv_lt_comm₀ hy0 hδ]
        have : δ⁻¹ < 2 / δ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hδ]
        exact this.trans hyδ
      · have hz_cone_B₀ : z ∈ uhpTruncCone 1 B₀ :=
          mul_I_mem_uhpTruncCone one_pos hy0 (lt_of_le_of_lt (le_max_left _ _) hyB)
        have hz_add : z ∈ uhpTruncCone 1 β_add :=
          mul_I_mem_uhpTruncCone one_pos hy0 (lt_of_le_of_lt (le_max_right _ _) hyB)
        have hz_μ : z ∈ uhpTruncCone 1 βμ := uhpTruncCone_mono le_rfl
          (le_trans (le_max_left _ _) (le_max_left _ _)) hB₀.le hz_cone_B₀
        have hz_ν : z ∈ uhpTruncCone 1 βν := uhpTruncCone_mono le_rfl
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          hB₀.le hz_cone_B₀
        have hz_τ : z ∈ uhpTruncCone 1 βτ := uhpTruncCone_mono le_rfl
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          hB₀.le hz_cone_B₀
        have hv : voiculescuTransform τ z = voiculescuTransform μ z + voiculescuTransform ν z := by
          rw [h_eq]; exact hphi_add z hz_add
        rw [hexp_τ z hz_τ, hexp_μ z hz_μ, hexp_ν z hz_ν] at hv
        have hC_lt_z : Cmax < ‖z‖ := by
          rw [hnorm_z]
          have : Cmax + 1 ≤ B₀ := le_max_right _ _
          linarith [le_max_left B₀ β_add]
        have hRμ_le : 16 * (Rμ + 1) ≤ Cmax := by
          dsimp [Cmax]; linarith [le_max_left Rμ (max Rν Rτ)]
        have hRν_le : 16 * (Rν + 1) ≤ Cmax := by
          dsimp [Cmax]; linarith [le_trans (le_max_left Rν Rτ) (le_max_right Rμ (max Rν Rτ))]
        have hsum_μ := summable_measureFreeCumulant_mul_inv_pow μ hRμ hsupp_μ
          (hRμ_le.trans_lt hC_lt_z)
        have hsum_ν := summable_measureFreeCumulant_mul_inv_pow ν hRν hsupp_ν
          (hRν_le.trans_lt hC_lt_z)
        rw [← hsum_μ.tsum_add hsum_ν] at hv
        rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
        simpa [c_τ, c_μν, smul_eq_mul, add_mul] using hv
    have han_τ : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_τ)
        (Metric.ball 0 Cmax⁻¹) := fun w hw ↦ by
      refine hf_τ.analyticAt_of_mem ?_
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hCmax)).mpr (by simpa using hw)
    have han_μν : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_μν)
        (Metric.ball 0 Cmax⁻¹) := fun w hw ↦ by
      refine hf_μν.analyticAt_of_mem ?_
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hCmax)).mpr (by simpa using hw)
    have heqOn := han_τ.eqOn_of_preconnected_of_frequently_eq han_μν
      (convex_ball 0 Cmax⁻¹).isPreconnected (Metric.mem_ball_self (inv_pos.mpr hCmax)) hfreq
    have hev : FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_τ =ᶠ[𝓝 0]
        FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_μν :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hCmax))
        fun w hw ↦ heqOn hw
    have hts := TauCeti.taylorSeries_congr hev
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have hk := congrArg (PowerSeries.coeff k) hts
    rw [hf_τ.hasFPowerSeriesAt.coeff_taylorSeries, hf_μν.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_ofScalars] at hk
    exact Complex.ofReal_injective (by simpa [c_τ, c_μν] using hk)
  · refine eq_freeAddConv_of_voiculescuTransform_eq (β := B₀) fun y hy ↦ ?_
    have hy0 : 0 < y := hB₀.trans hy
    let z : ℂ := (y : ℂ) * I
    have hz_B₀ : z ∈ uhpTruncCone 1 B₀ := mul_I_mem_uhpTruncCone one_pos hy0 hy
    have hz_μ : z ∈ uhpTruncCone 1 βμ := uhpTruncCone_mono le_rfl
      (le_trans (le_max_left _ _) (le_max_left _ _)) hB₀.le hz_B₀
    have hz_ν : z ∈ uhpTruncCone 1 βν := uhpTruncCone_mono le_rfl
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      hB₀.le hz_B₀
    have hz_τ : z ∈ uhpTruncCone 1 βτ := uhpTruncCone_mono le_rfl
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      hB₀.le hz_B₀
    have hC_lt_z : Cmax < ‖z‖ := by
      have hnorm_z : ‖z‖ = y := by simp [z, abs_of_pos hy0]
      rw [hnorm_z]; linarith [le_max_right (max βμ (max βν βτ)) (Cmax + 1)]
    have hRμ_le : 16 * (Rμ + 1) ≤ Cmax := by
      dsimp [Cmax]; linarith [le_max_left Rμ (max Rν Rτ)]
    have hRν_le : 16 * (Rν + 1) ≤ Cmax := by
      dsimp [Cmax]; linarith [le_trans (le_max_left Rν Rτ) (le_max_right Rμ (max Rν Rτ))]
    have hsum_μ := summable_measureFreeCumulant_mul_inv_pow μ hRμ hsupp_μ
      (hRμ_le.trans_lt hC_lt_z)
    have hsum_ν := summable_measureFreeCumulant_mul_inv_pow ν hRν hsupp_ν
      (hRν_le.trans_lt hC_lt_z)
    rw [hexp_τ z hz_τ, hexp_μ z hz_μ, hexp_ν z hz_ν, ← hsum_μ.tsum_add hsum_ν]
    refine tsum_congr fun k ↦ ?_
    rw [hadd (k + 1) (Nat.succ_le_succ (Nat.zero_le k)), Complex.ofReal_add, add_mul]

end ProbabilityTheory

namespace PositiveLinearMap

private lemma exists_law_compl_Icc_eq_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) (a : A) :
    ∃ R ≥ 0, (φ.law a) (Set.Icc (-R) R)ᶜ = 0 := by
  obtain ⟨R, hR⟩ :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right _ _, measure_mono_null (Set.compl_subset_compl.mpr ?_)
    (φ.law_compl_spectrum a)⟩
  intro x hx
  have hx' := hR hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx'
  exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩

/-- **$C^*$-algebra free-cumulant criterion for `freeAddConv` of spectral laws.** For states
`φ₁, φ₂, φ₃` (`φᵢ 1 = 1`) on unital $C^*$-algebras `A₁, A₂, A₃` and selfadjoint elements
`a, b, c`, `φ₃.law c = freeAddConv (φ₁.law a) (φ₂.law b)` if and only if the univariate free
cumulants of `c` equal the sum of those of `a` and `b` at every order `n ≥ 1`. -/
theorem law_eq_freeAddConv_iff_freeCumulant_add {A₁ A₂ A₃ : Type*}
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [CStarAlgebra A₃] [PartialOrder A₃] [StarOrderedRing A₃]
    (φ₁ : A₁ →ₚ[ℂ] ℂ) (φ₂ : A₂ →ₚ[ℂ] ℂ) (φ₃ : A₃ →ₚ[ℂ] ℂ)
    (hφ₁ : φ₁ 1 = 1) (hφ₂ : φ₂ 1 = 1) (hφ₃ : φ₃ 1 = 1)
    {a : A₁} {b : A₂} {c : A₃}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hc : IsSelfAdjoint c) :
    φ₃.law c = ProbabilityTheory.freeAddConv (φ₁.law a) (φ₂.law b) ↔
      ∀ n : ℕ, 1 ≤ n →
        TauCeti.freeCumulant φ₃.toLinearMap (fun _ : Fin n ↦ c) Finset.univ =
          TauCeti.freeCumulant φ₁.toLinearMap (fun _ : Fin n ↦ a) Finset.univ +
            TauCeti.freeCumulant φ₂.toLinearMap (fun _ : Fin n ↦ b) Finset.univ := by
  have _ : IsProbabilityMeasure (φ₁.law a) := φ₁.isProbabilityMeasure_law hφ₁ ha
  have _ : IsProbabilityMeasure (φ₂.law b) := φ₂.isProbabilityMeasure_law hφ₂ hb
  have _ : IsProbabilityMeasure (φ₃.law c) := φ₃.isProbabilityMeasure_law hφ₃ hc
  rw [ProbabilityTheory.eq_freeAddConv_iff_forall_measureFreeCumulant_add
    (exists_law_compl_Icc_eq_zero φ₁ a) (exists_law_compl_Icc_eq_zero φ₂ b)
    (exists_law_compl_Icc_eq_zero φ₃ c)]
  refine forall₂_congr fun n hn ↦ ?_
  rw [← ofReal_measureFreeCumulant_law φ₁ hφ₁ ha hn,
    ← ofReal_measureFreeCumulant_law φ₂ hφ₂ hb hn,
    ← ofReal_measureFreeCumulant_law φ₃ hφ₃ hc hn, ← Complex.ofReal_add]
  exact Complex.ofReal_inj.symm

/-- If `a` and `b` are selfadjoint elements in freely independent subalgebras of a unital
$C^*$-probability space `(A, φ)` (`φ 1 = 1`), then the spectral law of `a + b` is
`freeAddConv (φ.law a) (φ.law b)`. -/
theorem law_add_eq_freeAddConv_of_isFreelyIndependent {A ι : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) {B : ι → Subalgebra ℂ A}
    (hfree : TauCeti.IsFreelyIndependent φ.toLinearMap B) {i j : ι} (hij : i ≠ j)
    {a b : A} (haB : a ∈ B i) (hbB : b ∈ B j) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    φ.law (a + b) = ProbabilityTheory.freeAddConv (φ.law a) (φ.law b) := by
  refine (law_eq_freeAddConv_iff_freeCumulant_add φ φ φ hφ hφ hφ ha hb (ha.add hb)).mpr
    fun n hn ↦ ?_
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact hfree.freeCumulant_add hφ hij (fun _ _ ↦ haB) (fun _ _ ↦ hbB) Finset.univ_nonempty

end PositiveLinearMap
