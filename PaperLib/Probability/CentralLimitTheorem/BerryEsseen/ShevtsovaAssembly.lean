module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaAssemblyCore1

/-!
# Quantitative i.i.d. Berry-Esseen Assembly

This module combines Fourier smoothing inequalities with third-moment characteristic-function
estimates and explicit Gaussian integral bounds to establish a quantitative i.i.d. Berry-Esseen
inequality for standardized sums of independent, identically distributed real random variables
with finite third absolute moment.
-/

@[expose] public section

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaAssembly

open MeasureTheory ProbabilityTheory Real
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

/-- Real-variable Esseen smoothing lemma: if the Fejér-smoothed CDF difference
`|∫ y, (cdf μ (z - y) - cdf (gaussianReal 0 1) (z - y)) * fejerDensity T y|` is bounded
uniformly in `z` by `B`, then for every `x : ℝ`,
`|cdf μ x - cdf (gaussianReal 0 1) x| ≤ 2 * B + 24 / (π * √(2π) * T)`. -/
lemma esseen_smoothing_of_smoothed_bound (μ : Measure ℝ)
    {T B : ℝ} (hT : 0 < T)
    (hB : ∀ z : ℝ,
      |∫ y : ℝ, (cdf μ (z - y) - cdf (gaussianReal 0 1) (z - y)) * fejerDensity T y| ≤ B)
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
      2 * B + 24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) := by
  set m : ℝ := 1 / Real.sqrt (2 * Real.pi)
  set a : ℝ := 16 / (Real.pi * T)
  have ha : 0 < a := by positivity
  have hm : 0 ≤ m := by positivity
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hK_meas : Measurable (fejerDensity T) := by
    unfold fejerDensity
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hK_int : Integrable (fejerDensity T) := by
    by_contra h
    have h0 : ∫ y : ℝ, fejerDensity T y = 0 := integral_undef h
    linarith [integral_fejerDensity hT]
  have hK_even : ∀ y : ℝ, fejerDensity T (-y) = fejerDensity T y := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      simp [fejerDensity, hy, hny, Real.cos_neg]
  set A : Set ℝ := {y : ℝ | |y| < a}
  have hA_meas : MeasurableSet A := measurableSet_lt continuous_abs.measurable measurable_const
  have hAc_eq : Aᶜ = {y : ℝ | a ≤ |y|} := by
    ext y
    simp [A, not_lt]
  have hAc_meas : MeasurableSet Aᶜ := hA_meas.compl
  set q : ℝ := ∫ y in Aᶜ, fejerDensity T y
  have hq_nonneg : 0 ≤ q :=
    setIntegral_nonneg hAc_meas (fun y _ => fejerDensity_nonneg hT y)
  have hq_le : q ≤ 1 / 4 := by
    have htail : q ≤ 4 / (Real.pi * T * a) := by
      simpa only [q, hAc_eq] using setIntegral_fejerDensity_tail_le hT ha
    have hval : 4 / (Real.pi * T * a) = 1 / 4 := by
      simp only [a]
      field_simp [Real.pi_pos.ne', hT.ne']
      ring
    linarith
  have hA_int_K : ∫ y in A, fejerDensity T y = 1 - q := by
    have hsplit := integral_add_compl hA_meas hK_int
    linarith [integral_fejerDensity hT]
  have hA_int_yK_int : IntegrableOn (fun y : ℝ => y * fejerDensity T y) A := by
    refine (hK_int.const_mul a).integrableOn.mono'
      (measurable_id.mul hK_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA_meas] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerDensity_nonneg hT y)]
    exact mul_le_mul_of_nonneg_right (le_of_lt hy) (fejerDensity_nonneg hT y)
  have hA_int_yK : ∫ y in A, y * fejerDensity T y = 0 := by
    rw [← integral_indicator hA_meas]
    have hneg :
        (fun y : ℝ => A.indicator (fun t => t * fejerDensity T t) (-y)) =
          fun y : ℝ => -(A.indicator (fun t => t * fejerDensity T t) y) := by
      ext y
      by_cases hy : y ∈ A
      · have hny : -y ∈ A := by simpa [A] using hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hny, hK_even y]
      · have hny : -y ∉ A := by simpa [A] using hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny]
    have h1 : ∫ y : ℝ, A.indicator (fun t => t * fejerDensity T t) y =
        -(∫ y : ℝ, A.indicator (fun t => t * fejerDensity T t) y) := by
      calc ∫ y : ℝ, A.indicator (fun t => t * fejerDensity T t) y
          = ∫ y : ℝ, A.indicator (fun t => t * fejerDensity T t) (-y) :=
            (integral_neg_eq_self _ _).symm
        _ = ∫ y : ℝ, -(A.indicator (fun t => t * fejerDensity T t) y) := by rw [hneg]
        _ = -(∫ y : ℝ, A.indicator (fun t => t * fejerDensity T t) y) := integral_neg _
    linarith
  set Δ : ℝ → ℝ := fun u => cdf μ u - cdf (gaussianReal 0 1) u
  have hΔ_le_one : ∀ u : ℝ, |Δ u| ≤ 1 := abs_cdf_sub_cdf_le_one μ (gaussianReal 0 1)
  have hΔ_bdd : BddAbove (Set.range (fun u : ℝ => |Δ u|)) :=
    ⟨1, by rintro _ ⟨u, rfl⟩; exact hΔ_le_one u⟩
  set M : ℝ := ⨆ u : ℝ, |Δ u|
  have hΔ_le_M : ∀ u : ℝ, |Δ u| ≤ M := fun u => le_ciSup hΔ_bdd u
  have hprod_int : ∀ z : ℝ, Integrable (fun y : ℝ => Δ (z - y) * fejerDensity T y) := by
    intro z
    have hmeas : Measurable (fun y : ℝ => Δ (z - y) * fejerDensity T y) := by
      have hsub : Measurable (fun y : ℝ => z - y) := measurable_const.sub measurable_id
      have h1 : Measurable (fun y : ℝ => cdf μ (z - y)) := (cdf μ).mono.measurable.comp hsub
      have h2 : Measurable (fun y : ℝ => cdf (gaussianReal 0 1) (z - y)) :=
        (cdf (gaussianReal 0 1)).mono.measurable.comp hsub
      exact (h1.sub h2).mul hK_meas
    refine hK_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerDensity_nonneg hT y)]
    calc |Δ (z - y)| * fejerDensity T y
        ≤ 1 * fejerDensity T y :=
          mul_le_mul_of_nonneg_right (hΔ_le_one (z - y)) (fejerDensity_nonneg hT y)
      _ = fejerDensity T y := one_mul _
  have hstep : ∀ u : ℝ, (|Δ u| - m * a) * (1 - q) - M * q ≤ B := by
    intro u
    have hpos_side : (Δ u - m * a) * (1 - q) - M * q ≤ B := by
      set z : ℝ := u + a
      have h1 : ∫ y in A, (Δ u - m * a) * fejerDensity T y + m * (y * fejerDensity T y) ≤
          ∫ y in A, Δ (z - y) * fejerDensity T y := by
        refine setIntegral_mono_on
          (((hK_int.const_mul (Δ u - m * a)).integrableOn).add (hA_int_yK_int.const_mul m))
          (hprod_int z).integrableOn hA_meas ?_
        intro y hy
        have hya : y < a := (abs_lt.mp hy).2
        have hle : u ≤ z - y := by simp only [z]; linarith
        have hF : cdf μ u ≤ cdf μ (z - y) := (cdf μ).mono hle
        have hG : cdf (gaussianReal 0 1) (z - y) - cdf (gaussianReal 0 1) u ≤ m * (a - y) := by
          have habs := le_trans (le_abs_self _) (abs_cdf_gaussianReal_sub_le (z - y) u)
          have hsub_eq : (z - y) - u = a - y := by simp only [z]; ring
          rw [hsub_eq, abs_of_nonneg (by linarith)] at habs
          exact habs
        have hΔ_ge : Δ u - m * (a - y) ≤ Δ (z - y) := by
          simp only [Δ]; linarith
        have hmul := mul_le_mul_of_nonneg_right hΔ_ge (fejerDensity_nonneg hT y)
        linarith
      have h1_eval :
          ∫ y in A, (Δ u - m * a) * fejerDensity T y + m * (y * fejerDensity T y) =
            (Δ u - m * a) * (1 - q) := by
        rw [integral_add ((hK_int.const_mul (Δ u - m * a)).integrableOn)
          (hA_int_yK_int.const_mul m), integral_const_mul, integral_const_mul,
          hA_int_K, hA_int_yK, mul_zero, add_zero]
      have h2 : ∫ y in Aᶜ, (-M) * fejerDensity T y ≤ ∫ y in Aᶜ, Δ (z - y) * fejerDensity T y := by
        refine setIntegral_mono_on (hK_int.const_mul (-M)).integrableOn
          (hprod_int z).integrableOn hAc_meas ?_
        intro y _
        have hge : -M ≤ Δ (z - y) := neg_le_of_abs_le (hΔ_le_M (z - y))
        exact mul_le_mul_of_nonneg_right hge (fejerDensity_nonneg hT y)
      have h2_eval : ∫ y in Aᶜ, (-M) * fejerDensity T y = -(M * q) := by
        rw [integral_const_mul]
        ring
      have hsplit := integral_add_compl hA_meas (hprod_int z)
      have hBz : ∫ y : ℝ, Δ (z - y) * fejerDensity T y ≤ B :=
        le_trans (le_abs_self _) (hB z)
      linarith
    have hneg_side : (-Δ u - m * a) * (1 - q) - M * q ≤ B := by
      set z : ℝ := u - a
      have h1 : ∫ y in A, Δ (z - y) * fejerDensity T y ≤
          ∫ y in A, (Δ u + m * a) * fejerDensity T y + m * (y * fejerDensity T y) := by
        refine setIntegral_mono_on (hprod_int z).integrableOn
          (((hK_int.const_mul (Δ u + m * a)).integrableOn).add (hA_int_yK_int.const_mul m))
          hA_meas ?_
        intro y hy
        have hya : -a < y := (abs_lt.mp hy).1
        have hle : z - y ≤ u := by simp only [z]; linarith
        have hF : cdf μ (z - y) ≤ cdf μ u := (cdf μ).mono hle
        have hG : cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) (z - y) ≤ m * (a + y) := by
          have habs := le_trans (le_abs_self _) (abs_cdf_gaussianReal_sub_le u (z - y))
          have hsub_eq : u - (z - y) = a + y := by simp only [z]; ring
          rw [hsub_eq, abs_of_nonneg (by linarith)] at habs
          exact habs
        have hΔ_le : Δ (z - y) ≤ Δ u + m * (a + y) := by
          simp only [Δ]; linarith
        have hmul := mul_le_mul_of_nonneg_right hΔ_le (fejerDensity_nonneg hT y)
        linarith
      have h1_eval :
          ∫ y in A, (Δ u + m * a) * fejerDensity T y + m * (y * fejerDensity T y) =
            (Δ u + m * a) * (1 - q) := by
        rw [integral_add ((hK_int.const_mul (Δ u + m * a)).integrableOn)
          (hA_int_yK_int.const_mul m), integral_const_mul, integral_const_mul,
          hA_int_K, hA_int_yK, mul_zero, add_zero]
      have h2 : ∫ y in Aᶜ, Δ (z - y) * fejerDensity T y ≤ ∫ y in Aᶜ, M * fejerDensity T y := by
        refine setIntegral_mono_on (hprod_int z).integrableOn
          (hK_int.const_mul M).integrableOn hAc_meas ?_
        intro y _
        have hle : Δ (z - y) ≤ M := le_trans (le_abs_self _) (hΔ_le_M (z - y))
        exact mul_le_mul_of_nonneg_right hle (fejerDensity_nonneg hT y)
      have h2_eval : ∫ y in Aᶜ, M * fejerDensity T y = M * q := by
        rw [integral_const_mul]
      have hsplit := integral_add_compl hA_meas (hprod_int z)
      have hBz : -B ≤ ∫ y : ℝ, Δ (z - y) * fejerDensity T y := by
        have := neg_abs_le (∫ y : ℝ, Δ (z - y) * fejerDensity T y)
        linarith [hB z]
      linarith
    rcases le_or_gt 0 (Δ u) with hdu | hdu
    · rwa [abs_of_nonneg hdu]
    · rwa [abs_of_neg hdu]
  have h1q_pos : 0 < 1 - q := by linarith
  have hM_le : M ≤ (B + m * a * (1 - q) + M * q) / (1 - q) := by
    refine ciSup_le fun u => ?_
    rw [le_div_iff₀ h1q_pos]
    linarith [hstep u]
  have hM_mul : M * (1 - 2 * q) ≤ B + m * a * (1 - q) := by
    have hmul : M * (1 - q) ≤ B + m * a * (1 - q) + M * q :=
      (le_div_iff₀ h1q_pos).mp hM_le
    linarith
  have h12q_pos : 0 < 1 - 2 * q := by linarith
  have hB_bound : B ≤ 2 * B * (1 - 2 * q) := by nlinarith
  have hma_bound : m * a * (1 - q) ≤ (3 / 2 * (m * a)) * (1 - 2 * q) := by
    have hma_nonneg : 0 ≤ m * a := mul_nonneg hm ha.le
    have hq_ineq : 1 - q ≤ 3 / 2 * (1 - 2 * q) := by linarith
    calc m * a * (1 - q)
        ≤ m * a * (3 / 2 * (1 - 2 * q)) := mul_le_mul_of_nonneg_left hq_ineq hma_nonneg
      _ = (3 / 2 * (m * a)) * (1 - 2 * q) := by ring
  have hM_final : M ≤ 2 * B + 3 / 2 * (m * a) := by
    have hcomb : M * (1 - 2 * q) ≤ (2 * B + 3 / 2 * (m * a)) * (1 - 2 * q) := by
      linarith
    exact le_of_mul_le_mul_right hcomb h12q_pos
  have hconst : 3 / 2 * (m * a) = 24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) := by
    simp only [m, a]
    field_simp [Real.pi_pos.ne', hT.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ)
        < 2 * Real.pi)).ne']
    ring
  calc |cdf μ x - cdf (gaussianReal 0 1) x|
      = |Δ x| := rfl
    _ ≤ M := hΔ_le_M x
    _ ≤ 2 * B + 3 / 2 * (m * a) := hM_final
    _ = 2 * B + 24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) := by rw [hconst]

/-- Esseen smoothing inequality against the standard normal distribution `gaussianReal 0 1`:
for any cutoff `T > 0` and probability measure `μ` with integrable `(‖φ_μ(t) - φ_N(t)‖ / t)`
on `(0, T]`, `|F_μ(x) - Φ(x)| ≤ (2/π) ∫_0^T ‖φ_μ(t) - φ_N(t)‖ / t dt + 24 / (π √(2π) T)`. -/
theorem esseen_smoothing_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
      2 / Real.pi *
        (∫ t in Set.Ioc 0 T,
          ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) +
      24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) := by
  have h := esseen_smoothing_of_smoothed_bound μ hT
    (fun z ↦ abs_integral_cdf_sub_gaussianReal_mul_fejerDensity_le μ hT hint z) x
  have hmul : 2 * ((1 / Real.pi) *
      ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) =
      2 / Real.pi *
        (∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) := by
    ring
  linarith

/-- Explicit Gaussian second-moment tail bound on `[0, T]`: for any `a > 0` and `T ≥ 0`,
`∫ t in 0..T, t ^ 2 * exp (-a * t ^ 2) ≤ √π / (4 * a ^ (3 / 2))`. -/
lemma integral_sq_mul_exp_neg_le {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-(a * t ^ 2)) ≤
      Real.sqrt Real.pi / (4 * a ^ ((3 : ℝ) / 2)) := by
  let F : ℝ → ℝ := fun t ↦ -(t / (2 * a)) * Real.exp (-(a * t ^ 2))
  have hF : ∀ t : ℝ, HasDerivAt F
      (t ^ 2 * Real.exp (-(a * t ^ 2)) - (1 / (2 * a)) * Real.exp (-(a * t ^ 2))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x / (2 * a))) (-(1 / (2 * a))) t :=
      ((hasDerivAt_id t).div_const (2 * a)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(a * x ^ 2)))
        (Real.exp (-(a * t ^ 2)) * -(a * (2 * t ^ (2 - 1)))) t :=
      (((hasDerivAt_pow 2 t).const_mul a).neg).exp
    refine (h1.mul h2).congr_deriv ?_
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  have hcont1 : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp (-(a * t ^ 2))) := by fun_prop
  have hcont2 : Continuous (fun t : ℝ ↦ (1 / (2 * a)) * Real.exp (-(a * t ^ 2))) := by fun_prop
  have hftc :
      ∫ t in (0 : ℝ)..T, (t ^ 2 * Real.exp (-(a * t ^ 2)) -
        (1 / (2 * a)) * Real.exp (-(a * t ^ 2))) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      ((hcont1.sub hcont2).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 T) (hcont2.intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp [F]
  have hFT : F T ≤ 0 := by
    dsimp only [F]
    have h1 : 0 ≤ T / (2 * a) := by positivity
    have h2 : 0 ≤ Real.exp (-(a * T ^ 2)) := (Real.exp_pos _).le
    nlinarith
  have hle1 : ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-(a * t ^ 2)) ≤
      (1 / (2 * a)) * ∫ t in (0 : ℝ)..T, Real.exp (-(a * t ^ 2)) := by
    linarith
  have hle2 : ∫ t in (0 : ℝ)..T, Real.exp (-(a * t ^ 2)) ≤ Real.sqrt (Real.pi / a) / 2 := by
    rw [intervalIntegral.integral_of_le hT]
    have hrew : (fun t : ℝ ↦ Real.exp (-(a * t ^ 2))) = (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) := by
      ext t; rw [neg_mul]
    rw [hrew]
    calc
      ∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-a * t ^ 2)
          ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq ha).integrableOn
          (ae_of_all _ fun t ↦ (Real.exp_pos _).le)
          (ae_of_all _ fun _ h ↦ h.1)
      _ = Real.sqrt (Real.pi / a) / 2 := integral_gaussian_Ioi a
  have hle3 : (1 / (2 * a)) * ∫ t in (0 : ℝ)..T, Real.exp (-(a * t ^ 2)) ≤
      (1 / (2 * a)) * (Real.sqrt (Real.pi / a) / 2) :=
    mul_le_mul_of_nonneg_left hle2 (by positivity)
  have heq : (1 / (2 * a)) * (Real.sqrt (Real.pi / a) / 2) =
      Real.sqrt Real.pi / (4 * a ^ ((3 : ℝ) / 2)) := by
    have ha_pow : a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [ha_pow, Real.sqrt_div Real.pi_pos.le]
    have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
    ring
  linarith

/-- Third-moment approximation of a standardized characteristic function by `exp (-s^2 / 2)`
on the central interval `|s| ≤ (7 / 5) / β₃`. -/
lemma norm_charFun_sub_exp_le_of_le_seven_fifths {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {s : ℝ} (hs : |s| ≤ (7 / 5 : ℝ) / (∫ x : ℝ, |x| ^ 3 ∂μ)) :
    ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤
      (41 / 120 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |s| ^ 3 := by
  have h1 := norm_charFun_sub_exp_neg_sq_div_two_le hint hmean hvar s
  have hβ : 1 ≤ ∫ x : ℝ, |x| ^ 3 ∂μ := one_le_integral_abs_cube hint hvar
  have hβpos : 0 < ∫ x : ℝ, |x| ^ 3 ∂μ := by linarith
  have hs' : |s| ≤ (7 / 5 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) := by
    have hdiv : (7 / 5 : ℝ) / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ (7 / 5 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) := by
      rw [div_le_iff₀ hβpos]
      nlinarith
    exact hs.trans hdiv
  have hs4 : s ^ 4 ≤ (7 / 5 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |s| ^ 3 := by
    have hpow : s ^ 4 = |s| * |s| ^ 3 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (|s| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |s| * |s| ^ 3 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hs' (by positivity)
  have hpow4 : |s| ^ 4 = s ^ 4 := by
    calc |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
      _ = (s ^ 2) ^ 2 := by rw [sq_abs]
      _ = s ^ 4 := by ring
  ring_nf at h1 hs4 ⊢
  linarith

/-- Exponential decay of a standardized characteristic function on `|s| ≤ (7 / 5) / β₃`. -/
lemma norm_charFun_le_exp_four_fifteenths {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {s : ℝ} (hs : |s| ≤ (7 / 5 : ℝ) / (∫ x : ℝ, |x| ^ 3 ∂μ)) :
    ‖charFun μ s‖ ≤ Real.exp (-(4 / 15 : ℝ) * s ^ 2) := by
  have hsq_le : ∀ x : ℝ, x ^ 2 ≤ (1 / 3 : ℝ) + (2 / 3 : ℝ) * |x| ^ 3 := by
    intro x
    have h1 : 0 ≤ (|x| - 1) ^ 2 * (2 * |x| + 1) := by positivity
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    refine ((integrable_const (1 / 3 : ℝ)).add (hint.const_mul (2 / 3 : ℝ))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    exact hsq_le x
  have hβ1 : 1 ≤ ∫ x : ℝ, |x| ^ 3 ∂μ := by
    have hle := integral_mono hint2
      ((integrable_const (1 / 3 : ℝ)).add (hint.const_mul (2 / 3 : ℝ))) hsq_le
    simp only [Pi.add_apply] at hle
    rw [hvar, integral_add (integrable_const _) (hint.const_mul _),
      integral_const, integral_const_mul] at hle
    simp at hle
    linarith
  have hβ_pos : 0 < ∫ x : ℝ, |x| ^ 3 ∂μ := by linarith
  have hs_le : |s| ≤ 7 / 5 := by
    calc |s| ≤ (7 / 5 : ℝ) / (∫ x : ℝ, |x| ^ 3 ∂μ) := hs
      _ ≤ (7 / 5 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hβ1
      _ = 7 / 5 := div_one _
  have hs_sqrt : |s| ≤ Real.sqrt 2 := by
    calc |s| ≤ 7 / 5 := hs_le
      _ ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
  calc ‖charFun μ s‖
      ≤ Real.exp (-(s ^ 2 / 2) + (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |s| ^ 3) :=
        norm_charFun_le_exp_of_abs_le_sqrt_two hint hmean hvar hs_sqrt
    _ ≤ Real.exp (-(4 / 15 : ℝ) * s ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hβs : (∫ x : ℝ, |x| ^ 3 ∂μ) * |s| ≤ 7 / 5 := by
          rw [mul_comm]
          exact (le_div_iff₀ hβ_pos).mp hs
        have habs3 : |s| ^ 3 = |s| * s ^ 2 := by
          rw [pow_succ', sq_abs]
        rw [habs3]
        nlinarith [sq_nonneg s]

/-- Characteristic-function power approximation for `n ≥ 10` standardized i.i.d. summands
on the central frequency interval `0 ≤ t ≤ (7 / 5) * √n / β₃`. -/
lemma norm_charFun_pow_sub_exp_le_six_twentyfifths {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 10 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (7 / 5 : ℝ) * Real.sqrt n / (∫ x : ℝ, |x| ^ 3 ∂μ)) :
    ‖charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      (41 / 120 : ℝ) * ((∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt n) *
        t ^ 3 * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set s : ℝ := t / Real.sqrt n
  have hs0 : 0 ≤ s := div_nonneg ht0 hsq_pos.le
  have hs : |s| ≤ (7 / 5 : ℝ) / (∫ x : ℝ, |x| ^ 3 ∂μ) := by
    rw [abs_of_nonneg hs0]
    calc t / Real.sqrt n
        ≤ ((7 / 5 : ℝ) * Real.sqrt n / (∫ x : ℝ, |x| ^ 3 ∂μ)) / Real.sqrt n :=
          div_le_div_of_nonneg_right ht hsq_pos.le
      _ = (7 / 5 : ℝ) / (∫ x : ℝ, |x| ^ 3 ∂μ) := by
          field_simp [hsq_pos.ne']
  have hpow : ∀ (a b : ℂ) (M : ℝ) (k : ℕ), ‖a‖ ≤ M → ‖b‖ ≤ M →
      ‖a ^ k - b ^ k‖ ≤ k * M ^ (k - 1) * ‖a - b‖ := by
    intro a b M k ha hb
    induction k with
    | zero => simp
    | succ k ih =>
      have hM0 : 0 ≤ M := le_trans (norm_nonneg a) ha
      calc ‖a ^ (k + 1) - b ^ (k + 1)‖
          = ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖ := by ring_nf
        _ ≤ ‖a * (a ^ k - b ^ k)‖ + ‖(a - b) * b ^ k‖ := norm_add_le _ _
        _ = ‖a‖ * ‖a ^ k - b ^ k‖ + ‖a - b‖ * ‖b‖ ^ k := by simp [norm_pow]
        _ ≤ M * (k * M ^ (k - 1) * ‖a - b‖) + ‖a - b‖ * M ^ k := by gcongr
        _ = (↑(k + 1) : ℝ) * M ^ k * ‖a - b‖ := by
            cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              ring
  have hb_pow : Complex.exp (-((s : ℂ) ^ 2 / 2)) ^ n = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hsq_sq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt hn_pos.le
    have hsq_ne : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
    simp only [s, Complex.ofReal_div]
    field_simp [hsq_ne]
    rw [hsq_sq]
    ring
  set M : ℝ := Real.exp (-(4 / 15 : ℝ) * s ^ 2)
  have ha : ‖charFun μ s‖ ≤ M := norm_charFun_le_exp_four_fifteenths hint hmean hvar hs
  have hb : ‖Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤ M := by
    have hcast : (-((s : ℂ) ^ 2 / 2)) = ((-(s ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_exp, Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg s]
  have hsub : ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤
      (41 / 120 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |s| ^ 3 :=
    norm_charFun_sub_exp_le_of_le_seven_fifths hint hmean hvar hs
  have h1 : ‖charFun μ s ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      (n : ℝ) * M ^ (n - 1) * ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ := by
    rw [← hb_pow]
    exact hpow _ _ M n ha hb
  have hM_pow : M ^ (n - 1) ≤ Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hs_sq : s ^ 2 = t ^ 2 / n := by
      simp only [s, div_pow, Real.sq_sqrt hn_pos.le]
    rw [hs_sq]
    have hn1 : (9 : ℝ) / 10 * n ≤ ((n - 1 : ℕ) : ℝ) := by
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hmul : (6 / 25 : ℝ) * t ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * ((4 / 15 : ℝ) * (t ^ 2 / n)) := by
      calc (6 / 25 : ℝ) * t ^ 2
          = ((9 : ℝ) / 10 * n) * ((4 / 15 : ℝ) * (t ^ 2 / n)) := by
              field_simp [hn_pos.ne']
              ring
        _ ≤ ((n - 1 : ℕ) : ℝ) * ((4 / 15 : ℝ) * (t ^ 2 / n)) := by gcongr
    linarith
  calc ‖charFun μ s ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
      ≤ (n : ℝ) * M ^ (n - 1) * ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ := h1
    _ ≤ (n : ℝ) * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) *
          ((41 / 120 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |s| ^ 3) := by gcongr
    _ = (41 / 120 : ℝ) * ((∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt n) *
          t ^ 3 * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := by
        rw [abs_of_nonneg hs0]
        simp only [s, div_pow]
        have hsq3 : Real.sqrt n ^ 3 = n * Real.sqrt n := by
          rw [pow_succ, Real.sq_sqrt hn_pos.le]
        rw [hsq3]
        field_simp [hn_pos.ne', hsq_pos.ne']

/-- Explicit bound on the Esseen characteristic-function integral for `n ≥ 10`
at cutoff `T = (7 / 5) * √n / β₃`. -/
lemma esseen_main_integral_bound_of_ge_ten {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 10 ≤ n)
    (hcf : ∀ t : ℝ, charFun ν t = charFun μ (t / Real.sqrt n) ^ n) :
    ∫ t in Set.Ioc 0 ((7 / 5 : ℝ) * Real.sqrt n / (∫ x : ℝ, |x| ^ 3 ∂μ)),
        ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t ≤
      (41 / 120 : ℝ) * ((∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt n) *
        (Real.sqrt Real.pi / (4 * (6 / 25 : ℝ) ^ ((3 : ℝ) / 2))) := by
  set β₃ : ℝ := ∫ x : ℝ, |x| ^ 3 ∂μ
  set T : ℝ := (7 / 5 : ℝ) * Real.sqrt n / β₃
  have hβ₃_one : 1 ≤ β₃ := one_le_integral_abs_cube hint hvar
  have hβ₃_pos : 0 < β₃ := lt_of_lt_of_le zero_lt_one hβ₃_one
  have hT_nonneg : 0 ≤ T := by positivity
  have hbound : ∀ t ∈ Set.Ioc 0 T,
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t ≤
        (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
          (t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htT : t ≤ T := ht.2
    have hcf_eq : charFun ν t - charFun (gaussianReal 0 1) t =
        charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
      rw [hcf t, charFun_gaussianReal]
      congr 2
      simp
    rw [hcf_eq, div_le_iff₀ ht0]
    have hpow := norm_charFun_pow_sub_exp_le_six_twentyfifths hint hmean hvar hn ht0.le htT
    calc
      ‖charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
          ≤ (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
              t ^ 3 * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := hpow
      _ = (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
            (t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2))) * t := by ring
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
        (t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2))))
      (Set.Ioc 0 T) := by
    refine Continuous.integrableOn_Ioc ?_
    fun_prop
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T) := by
    refine hint_rhs.mono' ?_ ?_
    · exact ((stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.div
        stronglyMeasurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
      exact hbound t ht
  calc
    ∫ t in Set.Ioc 0 T, ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t
        ≤ ∫ t in Set.Ioc 0 T,
            (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
              (t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2))) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hbound
    _ = (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
          ∫ t in Set.Ioc 0 T, t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := by
          rw [integral_const_mul]
    _ = (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
          ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := by
          rw [intervalIntegral.integral_of_le hT_nonneg]
    _ ≤ (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
          (Real.sqrt Real.pi / (4 * (6 / 25 : ℝ) ^ ((3 : ℝ) / 2))) := by
          gcongr
          exact integral_sq_mul_exp_neg_le (by norm_num) hT_nonneg

/-- Explicit numerical inequality combining the Esseen main integral constant and the
Gaussian smoothing constant into the absolute bound `3`. -/
lemma numerical_berry_esseen_constant_le :
    (41 / (240 * Real.sqrt Real.pi)) * ((25 / 6 : ℝ) ^ ((3 : ℝ) / 2)) +
      120 / (7 * Real.pi * Real.sqrt (2 * Real.pi)) ≤ 3 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsqpi : (1.772 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hsq2pi : (2.506 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hsq256 : Real.sqrt (25 / 6 : ℝ) < 2.042 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpow : (25 / 6 : ℝ) ^ ((3 : ℝ) / 2) = (25 / 6 : ℝ) * Real.sqrt (25 / 6) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow]
  calc
    (41 / (240 * Real.sqrt Real.pi)) * ((25 / 6 : ℝ) * Real.sqrt (25 / 6)) +
        120 / (7 * Real.pi * Real.sqrt (2 * Real.pi))
      ≤ (41 / (240 * (1.772 : ℝ))) * ((25 / 6 : ℝ) * (2.042 : ℝ)) +
          120 / (7 * (3.1415 : ℝ) * (2.506 : ℝ)) := by
        gcongr
    _ ≤ 3 := by norm_num

/-- Quantitative Berry-Esseen inequality for standardized i.i.d. sums when `n ≥ 10`. -/
lemma berry_esseen_standardized_iid_of_ge_ten {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 10 ≤ n)
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, by omega⟩) P P)
    (hint : Integrable (fun ω ↦ |X ⟨0, by omega⟩ ω| ^ 3) P)
    (hmean : ∫ ω, X ⟨0, by omega⟩ ω ∂P = 0)
    (hvar : ∫ ω, (X ⟨0, by omega⟩ ω) ^ 2 ∂P = 1) (x : ℝ) :
    |cdf (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) x -
      cdf (gaussianReal 0 1) x| ≤
      3 * ((∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / Real.sqrt n) := by
  set μ : Measure ℝ := P.map (X ⟨0, by omega⟩)
  set ν : Measure ℝ := P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)
  have hμ_meas : AEMeasurable (X ⟨0, by omega⟩) P := hmeas ⟨0, by omega⟩
  have hν_meas : AEMeasurable (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas i).div_const _
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμ_meas).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hν_meas).mpr inferInstance
  have hμ_int : Integrable (fun y : ℝ ↦ |y| ^ 3) μ :=
    (integrable_map_measure (by fun_prop) hμ_meas).mpr hint
  have hμ_mean : ∫ y : ℝ, y ∂μ = 0 := by
    rw [integral_map hμ_meas (by fun_prop)]
    exact hmean
  have hμ_var : ∫ y : ℝ, y ^ 2 ∂μ = 1 := by
    rw [integral_map hμ_meas (by fun_prop)]
    exact hvar
  have hβ₃_eq : ∫ y : ℝ, |y| ^ 3 ∂μ = ∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P := by
    rw [integral_map hμ_meas (by fun_prop)]
  have hcf : ∀ t : ℝ, charFun ν t = charFun μ (t / Real.sqrt n) ^ n := fun t ↦
    charFun_map_stdSum_eq_pow (by omega) hmeas hindep hident t
  set β₃ : ℝ := ∫ y : ℝ, |y| ^ 3 ∂μ
  set T : ℝ := (7 / 5 : ℝ) * Real.sqrt n / β₃
  have hβ₃_one : 1 ≤ β₃ := one_le_integral_abs_cube hμ_int hμ_var
  have hβ₃_pos : 0 < β₃ := lt_of_lt_of_le zero_lt_one hβ₃_one
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hT_pos : 0 < T := by positivity
  have hint_cf : IntegrableOn
      (fun t : ℝ ↦ ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T) := by
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
          (t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2))))
        (Set.Ioc 0 T) :=
      Continuous.integrableOn_Ioc (by fun_prop)
    refine hint_rhs.mono' ?_ ?_
    · exact ((stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.div
        stronglyMeasurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
      have hcf_eq : charFun ν t - charFun (gaussianReal 0 1) t =
          charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
        rw [hcf t, charFun_gaussianReal]
        congr 2
        simp
      rw [hcf_eq, div_le_iff₀ ht.1]
      have hpow :=
        norm_charFun_pow_sub_exp_le_six_twentyfifths hμ_int hμ_mean hμ_var hn ht.1.le ht.2
      calc ‖charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
          ≤ (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
              t ^ 3 * Real.exp (-((6 / 25 : ℝ) * t ^ 2)) := hpow
        _ = (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
              (t ^ 2 * Real.exp (-((6 / 25 : ℝ) * t ^ 2))) * t := by ring
  have hsm : |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      (2 / Real.pi) * (∫ t in Set.Ioc 0 T,
          ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t) +
        24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) :=
    esseen_smoothing_gaussianReal ν hT_pos hint_cf x
  have hmain : ∫ t in Set.Ioc 0 T,
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t ≤
    (41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
      (Real.sqrt Real.pi / (4 * (6 / 25 : ℝ) ^ ((3 : ℝ) / 2))) :=
    esseen_main_integral_bound_of_ge_ten hμ_int hμ_mean hμ_var hn hcf
  have hrpow : ((6 / 25 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = (25 / 6 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6 / 25)]
    norm_num
  have hterm1 : (2 / Real.pi) *
      ((41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
        (Real.sqrt Real.pi / (4 * (6 / 25 : ℝ) ^ ((3 : ℝ) / 2)))) =
      (41 / (240 * Real.sqrt Real.pi)) * ((25 / 6 : ℝ) ^ ((3 : ℝ) / 2)) *
        (β₃ / Real.sqrt n) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [← hrpow]
    field_simp [hpi_ne, hsqpi_ne, hsq_pos.ne']
    nlinarith [hsqpi_sq]
  have hterm2 : 24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) =
      (120 / (7 * Real.pi * Real.sqrt (2 * Real.pi))) * (β₃ / Real.sqrt n) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [T]
    field_simp [hpi_ne, hsq2pi_ne, hsq_pos.ne', hβ₃_pos.ne']
    ring
  calc |cdf ν x - cdf (gaussianReal 0 1) x|
      ≤ (2 / Real.pi) * (∫ t in Set.Ioc 0 T,
            ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t) +
          24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) := hsm
    _ ≤ (2 / Real.pi) * ((41 / 120 : ℝ) * (β₃ / Real.sqrt n) *
            (Real.sqrt Real.pi / (4 * (6 / 25 : ℝ) ^ ((3 : ℝ) / 2)))) +
          24 / (Real.pi * Real.sqrt (2 * Real.pi) * T) := by gcongr
    _ = ((41 / (240 * Real.sqrt Real.pi)) * ((25 / 6 : ℝ) ^ ((3 : ℝ) / 2)) +
          120 / (7 * Real.pi * Real.sqrt (2 * Real.pi))) * (β₃ / Real.sqrt n) := by
        rw [hterm1, hterm2]; ring
    _ ≤ 3 * (β₃ / Real.sqrt n) := by
        gcongr
        exact numerical_berry_esseen_constant_le
    _ = 3 * ((∫ ω, |X ⟨0, by omega⟩ ω| ^ 3 ∂P) / Real.sqrt n) := by
        rw [hβ₃_eq]

/-- Quantitative Berry-Esseen inequality for standardized i.i.d. sums when `1 ≤ n < 10`. -/
lemma berry_esseen_standardized_iid_of_lt_ten {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (hn10 : n < 10)
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hint : Integrable (fun ω ↦ |X ⟨0, hn⟩ ω| ^ 3) P)
    (hvar : ∫ ω, (X ⟨0, hn⟩ ω) ^ 2 ∂P = 1) (x : ℝ) :
    |cdf (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) x -
      cdf (gaussianReal 0 1) x| ≤
      3 * ((∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P) / Real.sqrt n) := by
  have hmeas_sum : AEMeasurable (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n) P := by
    simpa [Finset.sum_apply] using
      (Finset.aemeasurable_sum Finset.univ fun i _ ↦ hmeas i).div_const (Real.sqrt n)
  have : IsProbabilityMeasure (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sum).mpr inferInstance
  have h1 :
      |cdf (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) x -
        cdf (gaussianReal 0 1) x| ≤ 1 :=
    abs_cdf_sub_cdf_le_one _ _ x
  set μ : Measure ℝ := P.map (X ⟨0, hn⟩)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hmeas ⟨0,
      hn⟩)).mpr inferInstance
  have hint_μ : Integrable (fun y : ℝ ↦ |y| ^ 3) μ :=
    (integrable_map_measure (by fun_prop) (hmeas ⟨0, hn⟩)).mpr hint
  have hvar_μ : ∫ y : ℝ, y ^ 2 ∂μ = 1 := by
    rw [integral_map (hmeas ⟨0, hn⟩) (by fun_prop)]
    exact hvar
  have hβ₃ : 1 ≤ ∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P := by
    have h := one_le_integral_abs_cube hint_μ hvar_μ
    rwa [integral_map (hmeas ⟨0, hn⟩) (by fun_prop)] at h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq_le : Real.sqrt n ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
    exact_mod_cast (by omega : n ≤ 9)
  calc
    |cdf (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) x -
      cdf (gaussianReal 0 1) x|
        ≤ 1 := h1
    _ = Real.sqrt n / Real.sqrt n := (div_self hsq_pos.ne').symm
    _ ≤ 3 / Real.sqrt n := div_le_div_of_nonneg_right hsq_le hsq_pos.le
    _ = 3 * (1 / Real.sqrt n) := by ring
    _ ≤ 3 * ((∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P) / Real.sqrt n) := by gcongr

/-- Quantitative Berry-Esseen inequality for standardized i.i.d. random variables:
for any `n ≥ 1` and i.i.d. real random variables `X_0, ..., X_{n-1}` with mean `0`,
variance `1`, and finite third absolute moment `β₃`,
`|P((∑ X_i) / √n ≤ x) - Φ(x)| ≤ 3 * β₃ / √n`. -/
theorem berry_esseen_standardized_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (hint : Integrable (fun ω ↦ |X ⟨0, hn⟩ ω| ^ 3) P)
    (hmean : ∫ ω, X ⟨0, hn⟩ ω ∂P = 0)
    (hvar : ∫ ω, (X ⟨0, hn⟩ ω) ^ 2 ∂P = 1) (x : ℝ) :
    |cdf (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) x -
      cdf (gaussianReal 0 1) x| ≤
      3 * ((∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P) / Real.sqrt n) := by
  by_cases h10 : 10 ≤ n
  · exact berry_esseen_standardized_iid_of_ge_ten h10 hmeas hindep hident hint hmean hvar x
  · exact berry_esseen_standardized_iid_of_lt_ten hn (by omega) hmeas hint hvar x

/-- Quantitative i.i.d. Berry-Esseen inequality for general zero-mean summands with
positive standard deviation `σ` and finite third absolute moment `ρ = E[|X_0|^3]`:
`|P((∑ X_i) / (σ √n) ≤ x) - Φ(x)| ≤ 3 * ρ / (σ^3 √n)`. -/
theorem berry_esseen_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (hint : Integrable (fun ω ↦ |X ⟨0, hn⟩ ω| ^ 3) P)
    (hmean : ∫ ω, X ⟨0, hn⟩ ω ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ ω, (X ⟨0, hn⟩ ω) ^ 2 ∂P = σ ^ 2) (x : ℝ) :
    |cdf (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / (σ * Real.sqrt n))) x -
      cdf (gaussianReal 0 1) x| ≤
      3 * ((∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P) / (σ ^ 3 * Real.sqrt n)) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω / σ
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hmeas i).div_const σ
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ t ↦ t / σ) (fun _ ↦ measurable_id.div_const σ)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) P P :=
    fun i ↦ (hident i).comp (measurable_id.div_const σ)
  have hY_abs : (fun ω ↦ |Y ⟨0, hn⟩ ω| ^ 3) = fun ω ↦ |X ⟨0, hn⟩ ω| ^ 3 / σ ^ 3 := by
    funext ω
    simp only [Y, abs_div, abs_of_pos hσ, div_pow]
  have hY_int : Integrable (fun ω ↦ |Y ⟨0, hn⟩ ω| ^ 3) P := by
    rw [hY_abs]
    exact hint.div_const (σ ^ 3)
  have hY_mean : ∫ ω, Y ⟨0, hn⟩ ω ∂P = 0 := by
    simp only [Y, integral_div, hmean, zero_div]
  have hY_var : ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P = 1 := by
    simp only [Y, div_pow, integral_div, hvar, div_self (pow_ne_zero 2 hσ.ne')]
  have hsum : (fun ω ↦ (∑ i : Fin n, Y i ω) / Real.sqrt n) =
      fun ω ↦ (∑ i : Fin n, X i ω) / (σ * Real.sqrt n) := by
    funext ω
    simp only [Y, ← Finset.sum_div, div_div]
  have h := berry_esseen_standardized_iid hn hY_meas hY_indep hY_ident hY_int hY_mean hY_var x
  rw [hsum, hY_abs, integral_div, div_div] at h
  exact h

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaAssembly
