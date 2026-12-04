/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.SubGamma

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Factorial-Moment Bernstein Inequalities and Triangular-Array Borel–Cantelli Rates

This module develops two-sided sub-gamma moment-generating bridges, Bernstein exponential tail and
quantile inequalities, finite-union covering bounds, and triangular-array Borel–Cantelli almost-sure
convergence rates for centered random variables satisfying factorial or power-growth (Ferraty–Vieu)
moment bounds, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Factorial-moment and Ferraty–Vieu bridges**: conversion from `∫ |X|^m ≤ (m!/2) * v * c^(m-2)`
   and `∫ |X|^m ≤ m! * C^m * a^(2m-2)` (plus `a^2 = φ⁻¹`) to `HasTwoSidedSubGammaMGF`.
2. **Independent-sum Bernstein inequalities**: two-sided sub-gamma MGF stability, rational
   Bernstein tails, and strict/weak quantile tail bounds for independent sums.
3. **Triangular-array Borel–Cantelli rates and covering bounds**: almost-sure `√(log n / (n φ n))`
   rates and finite-union / finite-supremum covering inequalities.
4. **Positive and sharpness witnesses**: centered unit exponential (`expMeasure 1`) and product
   witnesses, plus a non-centered `δ₁` counterexample.

## Main results

* `ProbabilityTheory.hasTwoSidedSubGammaMGF_of_factorial_moment_le`
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_of_moment_growth`
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_of_moment_growth_inv`
* `ProbabilityTheory.iIndepFun.hasTwoSidedSubGammaMGF_sum_of_factorial_moment_le`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_factorial_moment_le`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_gt_quantile_le_of_factorial_moment_le`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_quantile_le_of_factorial_moment_le`
* `ProbabilityTheory.iIndepFun.hasTwoSidedSubGammaMGF_sum_of_moment_growth`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_moment_growth`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_gt_quantile_le_of_moment_growth`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_quantile_le_of_moment_growth`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_moment_growth_inv`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_gt_quantile_le_of_moment_growth_inv`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_quantile_le_of_moment_growth_inv`
* `ProbabilityTheory.exists_ae_eventually_abs_sum_div_le_sqrt_log_of_moment_growth`
* `ProbabilityTheory.ae_eventually_abs_sum_div_le_sqrt_log_of_moment_growth`
* `ProbabilityTheory.measureReal_exists_abs_sum_div_gt_le_of_moment_growth`
* `ProbabilityTheory.measureReal_sSup_finset_abs_sum_div_gt_le_of_moment_growth`
* `ProbabilityTheory.measureReal_exists_abs_sum_div_gt_le_of_moment_growth_inv`
* `ProbabilityTheory.measureReal_sSup_finset_abs_sum_div_gt_le_of_moment_growth_inv`
* `ProbabilityTheory.measureReal_exists_abs_sum_div_ge_le_of_moment_growth`
* `ProbabilityTheory.measureReal_sSup_finset_abs_sum_div_ge_le_of_moment_growth`
* `ProbabilityTheory.integrable_abs_sub_one_pow_expMeasure`
* `ProbabilityTheory.integral_abs_sub_one_pow_expMeasure_le`
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_one_expMeasure`
* `ProbabilityTheory.exists_nontrivial_exp_momentBernstein_witness`
* `ProbabilityTheory.exists_nontrivial_noncentered_factorial_moment_not_hasTwoSidedSubGammaMGF`

## References

* G. Bennett (1962), *Probability Inequalities for the Sum of Independent Random Variables*,
  Journal of the American Statistical Association **57**, no. 297, 33–45,
  doi:10.1080/01621459.1962.10482149.
* S. Boucheron, G. Lugosi, and P. Massart (2013), *Concentration Inequalities: A Nonasymptotic
  Theory of Independence*, Oxford University Press, doi:10.1093/acprof:oso/9780199535255.001.0001.
* F. Ferraty and P. Vieu (2006), *Nonparametric Functional Data Analysis: Theory and Practice*,
  Springer Series in Statistics, Springer.
* D. Kh. Fuk and S. V. Nagaev (1971), *Probability Inequalities for Sums of Independent Random
  Variables*, Theory of Probability & Its Applications, doi:10.1137/1116071.
* S. V. Nagaev (1979), *Large Deviations of Sums of Independent Random Variables*, The Annals of
  Probability, doi:10.1214/aop/1176994938.
* M. J. Wainwright (2019), *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, doi:10.1017/9781108627771.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Factorial-moment and Ferraty–Vieu moment-growth bridges -/

section MomentBridges

private lemma hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma abs_pow_div_factorial (x : ℝ) (m : ℕ) :
    |x ^ m / (m.factorial : ℝ)| = |x| ^ m / (m.factorial : ℝ) := by
  rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]

private lemma integrable_abs_pow_of_ge_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (h2 : Integrable (fun ω ↦ |X ω| ^ 2) μ)
    (hm_ge : ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X ω| ^ m) μ) :
    ∀ m : ℕ, Integrable (fun ω ↦ |X ω| ^ m) μ
  | 0 => by simpa only [pow_zero] using integrable_const (1 : ℝ)
  | 1 => ((integrable_const (1 : ℝ)).add h2).mono'
      ((continuous_abs.measurable.comp_aemeasurable hX).pow_const 1).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [pow_one, Real.norm_eq_abs, abs_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|X ω| - 1)])
  | k + 2 => hm_ge (k + 2) (by omega)

/-- **Factorial-moment to two-sided sub-gamma MGF bridge**: on a probability space, a centered
a.e.-measurable real random variable `X` satisfying `Integrable (fun ω ↦ |X ω| ^ m) μ` and
`∫ ω, |X ω| ^ m ∂μ ≤ (m! / 2) * v * c ^ (m - 2)` for all `m ≥ 2` (`0 ≤ v`, `0 ≤ c`) has a
two-sided sub-gamma MGF with parameters `(v.toNNReal, c.toNNReal)`. -/
theorem hasTwoSidedSubGammaMGF_of_factorial_moment_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {v c : ℝ} (hX : AEMeasurable X μ) (hmean : μ[X] = 0)
    (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X ω| ^ m) μ ∧
        ∫ ω, |X ω| ^ m ∂μ ≤ (m.factorial : ℝ) / 2 * v * c ^ (m - 2)) :
    HasTwoSidedSubGammaMGF X v.toNNReal c.toNNReal μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs, Real.coe_toNNReal v hv, Real.coe_toNNReal c hc]
  -- Step 1: deduce integrability of `|X| ^ m` for every `m : ℕ` and set up the Taylor majorant.
  have h_abs_int : ∀ m : ℕ, Integrable (fun ω ↦ |X ω| ^ m) μ :=
    integrable_abs_pow_of_ge_two hX (hmom 2 le_rfl).1 fun m hm ↦ (hmom m hm).1
  have hstep (t : ℝ) (hct : c * |t| < 1) :
      let F : ℕ → Ω → ℝ := fun m ω ↦ (t * X ω) ^ m / (m.factorial : ℝ)
      (∀ m, Integrable (F m) μ) ∧ Summable (fun m ↦ ∫ ω, ‖F m ω‖ ∂μ) ∧
      ∀ k : ℕ, ∫ ω, ‖F (k + 2) ω‖ ∂μ ≤ v * t ^ 2 / 2 * (c * |t|) ^ k := by
    intro F
    have hF_int (m : ℕ) : Integrable (F m) μ := by
      rw [show F m = fun ω ↦ (t ^ m / (m.factorial : ℝ)) * X ω ^ m by
        funext ω; dsimp [F]; rw [mul_pow]; ring]
      exact ((h_abs_int m).mono' (hX.pow_const m).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])).const_mul _
    have htail (k : ℕ) : ∫ ω, ‖F (k + 2) ω‖ ∂μ ≤ v * t ^ 2 / 2 * (c * |t|) ^ k := by
      rw [show (fun ω ↦ ‖F (k + 2) ω‖) = fun ω ↦ (|t| ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          |X ω| ^ (k + 2) by
        funext ω; dsimp [F]; rw [abs_pow_div_factorial, abs_mul, mul_pow]; ring,
        integral_const_mul]
      have hmk := (hmom (k + 2) (by omega)).2
      simp only [Nat.add_sub_cancel] at hmk
      exact (mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq (by
        rw [pow_add, sq_abs, mul_pow]
        field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'])
    exact ⟨hF_int, (summable_nat_add_iff 2).mp (Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) htail
      ((summable_geometric_of_lt_one (by positivity) hct).mul_left _)), htail⟩
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · -- Step 2: prove integrability of `exp (t * X)` via Tonelli's theorem.
    obtain ⟨hF_int, hsum_norm, _⟩ := hstep t hct
    refine ⟨(Real.continuous_exp.measurable.comp_aemeasurable
      (hX.const_mul t)).aestronglyMeasurable, ((lintegral_mono fun ω ↦ ?_).trans_eq (by
        rw [lintegral_tsum fun m ↦ (hF_int m).norm.aemeasurable.ennreal_ofReal,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
        exact tsum_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int m).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)).symm)).trans_lt ENNReal.ofReal_lt_top⟩
    have hne (m : ℕ) : |t * X ω| ^ m / (m.factorial : ℝ) =
        ‖(t * X ω) ^ m / (m.factorial : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_pow_div_factorial]
    rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _), ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ norm_nonneg _) ((hasSum_real_exp_div |t * X ω|).summable.congr hne),
      ← tsum_congr hne, (hasSum_real_exp_div |t * X ω|).tsum_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_abs_self _))
  · -- Step 3: integrate the exponential series termwise and sum the geometric tail.
    obtain ⟨hF_int, hsum_norm, htail_le⟩ := hstep t hct
    have hsum_F : Summable (fun m : ℕ ↦ ∫ ω, (t * X ω) ^ m / (m.factorial : ℝ) ∂μ) :=
      hsum_norm.of_norm_bounded fun m ↦ norm_integral_le_integral_norm _
    have htail_bound : (∑' k : ℕ, ∫ ω, (t * X ω) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ) ≤
        v * t ^ 2 / (2 * (1 - c * |t|)) :=
      (((summable_nat_add_iff 2).mpr hsum_F).tsum_le_tsum (fun k ↦ (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (htail_le k)))
        ((summable_geometric_of_lt_one (by positivity) hct).mul_left _)).trans_eq (by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hct]
          field_simp [(sub_pos.mpr hct).ne'])
    rw [mgf, show (fun ω ↦ Real.exp (t * X ω)) =
        fun ω ↦ ∑' m : ℕ, (t * X ω) ^ m / (m.factorial : ℝ) from
      funext fun ω ↦ (hasSum_real_exp_div (t * X ω)).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hsum_norm, hsum_F.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum_F).tsum_eq_zero_add]
    have h01 : ∫ ω, (t * X ω) ^ 0 / ((0 : ℕ).factorial : ℝ) ∂μ = 1 ∧
        ∫ ω, (t * X ω) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂μ = 0 := by simp [integral_const_mul, hmean]
    linarith [h01.1, h01.2, Real.add_one_le_exp (v * t ^ 2 / (2 * (1 - c * |t|)))]

private lemma factorial_moment_growth_eq {C a : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2) =
      (m.factorial : ℝ) / 2 * (2 * C ^ 2 * a ^ 2) * (C * a ^ 2) ^ (m - 2) := by
  have hm_pow : C ^ m = C ^ 2 * C ^ (m - 2) := by
    rw [← pow_add, show 2 + (m - 2) = m by omega]
  have ha_pow : a ^ (2 * m - 2) = a ^ 2 * (a ^ 2) ^ (m - 2) := by
    rw [← pow_mul, ← pow_add, show 2 + 2 * (m - 2) = 2 * m - 2 by omega]
  rw [hm_pow, ha_pow, mul_pow]
  ring

/-- **Power-growth (Ferraty–Vieu) moment bridge**: on a probability space, if `X` is centered,
a.e.-measurable, and satisfies `Integrable (fun ω ↦ |X ω| ^ m) μ` and
`∫ ω, |X ω| ^ m ∂μ ≤ m! * C ^ m * a ^ (2 * m - 2)` for all `m ≥ 2` (`0 ≤ C`, `0 ≤ a`), then `X`
has a two-sided sub-gamma MGF with parameters
`((2 * C ^ 2 * a ^ 2).toNNReal, (C * a ^ 2).toNNReal)`. -/
theorem hasTwoSidedSubGammaMGF_of_moment_growth
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {C a : ℝ} (hX : AEMeasurable X μ) (hmean : μ[X] = 0)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X ω| ^ m) μ ∧
        ∫ ω, |X ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) :
    HasTwoSidedSubGammaMGF X (2 * C ^ 2 * a ^ 2).toNNReal (C * a ^ 2).toNNReal μ := by
  exact hasTwoSidedSubGammaMGF_of_factorial_moment_le hX hmean
    (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hC 2)) (pow_nonneg ha 2))
    (mul_nonneg hC (pow_nonneg ha 2))
    fun m hm ↦ ⟨(hmom m hm).1, (hmom m hm).2.trans_eq (factorial_moment_growth_eq hm)⟩

private lemma moment_growth_inv_eq {φ : ℝ} (hφ : 0 < φ) {m : ℕ} (hm : 2 ≤ m) :
    (Real.sqrt (φ⁻¹)) ^ (2 * m - 2) = (φ⁻¹) ^ (m - 1) := by
  rw [show 2 * m - 2 = 2 * (m - 1) by omega, pow_mul, Real.sq_sqrt (inv_nonneg.mpr hφ.le)]

/-- **Inverse-scale Ferraty–Vieu moment bridge**: specialization of
`hasTwoSidedSubGammaMGF_of_moment_growth` with `a ^ 2 = φ⁻¹` (`0 < φ`), deducing
`HasTwoSidedSubGammaMGF X (2 * C ^ 2 * φ⁻¹).toNNReal (C * φ⁻¹).toNNReal μ` from
`∫ ω, |X ω| ^ m ∂μ ≤ m! * C ^ m * (φ⁻¹) ^ (m - 1)` for all `m ≥ 2`. -/
theorem hasTwoSidedSubGammaMGF_of_moment_growth_inv
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {C φ : ℝ} (hX : AEMeasurable X μ) (hmean : μ[X] = 0)
    (hC : 0 ≤ C) (hφ : 0 < φ)
    (hmom : ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X ω| ^ m) μ ∧
        ∫ ω, |X ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * (φ⁻¹) ^ (m - 1)) :
    HasTwoSidedSubGammaMGF X (2 * C ^ 2 * φ⁻¹).toNNReal (C * φ⁻¹).toNNReal μ := by
  have hsq : Real.sqrt φ⁻¹ ^ 2 = φ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hφ.le)
  have hmg := hasTwoSidedSubGammaMGF_of_moment_growth hX hmean hC (Real.sqrt_nonneg φ⁻¹)
    fun m hm ↦ ⟨(hmom m hm).1, by simpa only [moment_growth_inv_eq hφ hm] using (hmom m hm).2⟩
  simpa only [hsq] using hmg

end MomentBridges

/-! ### 2. Independent-sum Bernstein exponential tail and quantile bounds -/

section IndependentSums

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Independent-sum sub-gamma MGF under factorial moments**: if `(X i)` are mutually
independent, a.e.-measurable, centered, and satisfy the factorial moment bound with `(v i, c)` on
`s` (`∑ i ∈ s, v i ≤ V`), then `∑ i ∈ s, X i` has a two-sided sub-gamma MGF with parameters
`(V.toNNReal, c.toNNReal)`. -/
theorem hasTwoSidedSubGammaMGF_sum_of_factorial_moment_le
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {v : ι → ℝ} {V c : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hc : 0 ≤ c)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) / 2 * v i * c ^ (m - 2))
    (hV : ∑ i ∈ s, v i ≤ V) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ s, X i ω) V.toNNReal c.toNNReal μ := by
  have := h_indep.isProbabilityMeasure
  have h_sum_nn : ∑ i ∈ s, (v i).toNNReal ≤ V.toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, v i := Finset.sum_nonneg hv
    simpa [Real.coe_toNNReal _ (hv _ _), Real.coe_toNNReal V (hsum_nonneg.trans hV)] using
      (Finset.sum_congr rfl fun i hi ↦ Real.coe_toNNReal (v i) (hv i hi)).trans_le hV
  exact (HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep (v := fun i ↦ (v i).toNNReal)
    (c := fun _ ↦ c.toNNReal) (s := s) fun i hi ↦
      hasTwoSidedSubGammaMGF_of_factorial_moment_le (hX i hi) (hmean i hi) (hv i hi) hc
        (hmom i hi)).mono h_sum_nn (Finset.sup_le fun _ _ ↦ le_rfl)

/-- **Independent-sum rational Bernstein bound under factorial moments**: for `ε ≥ 0`,
`μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-ε ^ 2 / (2 * (V + c * ε)))`. -/
theorem measureReal_abs_sum_ge_le_of_factorial_moment_le
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {v : ι → ℝ} {V c ε : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hc : 0 ≤ c)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) / 2 * v i * c ^ (m - 2))
    (hV : ∑ i ∈ s, v i ≤ V) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (V + c * ε))) := by
  have hV_nonneg : 0 ≤ V := (Finset.sum_nonneg hv).trans hV
  simpa only [Real.coe_toNNReal V hV_nonneg, Real.coe_toNNReal c hc] using
    (h_indep.hasTwoSidedSubGammaMGF_sum_of_factorial_moment_le hX hmean hv hc hmom hV
      ).measureReal_abs_ge_le hε

/-- **Independent-sum strict quantile bound under factorial moments**: for every `u ≥ 0`,
`μ.real {ω | √(2 * V * u) + c * u < |∑ i ∈ s, X i ω|} ≤ 2 * exp (-u)`. -/
theorem measureReal_abs_sum_gt_quantile_le_of_factorial_moment_le
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {v : ι → ℝ} {V c u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hc : 0 ≤ c)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) / 2 * v i * c ^ (m - 2))
    (hV : ∑ i ∈ s, v i ≤ V) (hu : 0 ≤ u) :
    μ.real {ω | Real.sqrt (2 * V * u) + c * u < |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  have hV_nonneg : 0 ≤ V := (Finset.sum_nonneg hv).trans hV
  simpa only [Real.coe_toNNReal V hV_nonneg, Real.coe_toNNReal c hc] using
    (h_indep.hasTwoSidedSubGammaMGF_sum_of_factorial_moment_le hX hmean hv hc hmom hV
      ).measureReal_abs_gt_quantile_le hu

/-- **Independent-sum weak quantile bound under factorial moments**: when `0 < V ∨ 0 < c`, for
every `u ≥ 0`, `μ.real {ω | √(2 * V * u) + c * u ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-u)`. -/
theorem measureReal_abs_sum_ge_quantile_le_of_factorial_moment_le
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {v : ι → ℝ} {V c u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hc : 0 ≤ c)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) / 2 * v i * c ^ (m - 2))
    (hV : ∑ i ∈ s, v i ≤ V) (hVc : 0 < V ∨ 0 < c) (hu : 0 ≤ u) :
    μ.real {ω | Real.sqrt (2 * V * u) + c * u ≤ |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  have hV_nonneg : 0 ≤ V := (Finset.sum_nonneg hv).trans hV
  have hVc' : 0 < V.toNNReal ∨ 0 < c.toNNReal :=
    hVc.elim (fun h ↦ Or.inl (Real.toNNReal_pos.mpr h))
      (fun h ↦ Or.inr (Real.toNNReal_pos.mpr h))
  simpa only [Real.coe_toNNReal V hV_nonneg, Real.coe_toNNReal c hc] using
    (h_indep.hasTwoSidedSubGammaMGF_sum_of_factorial_moment_le hX hmean hv hc hmom hV
      ).measureReal_abs_ge_quantile_le hVc' hu

/-- **Independent-sum sub-gamma MGF under Ferraty–Vieu moment growth**: `∑ i ∈ s, X i` has a
two-sided sub-gamma MGF with parameters
`((2 * s.card * C ^ 2 * a ^ 2).toNNReal, (C * a ^ 2).toNNReal)`. -/
theorem hasTwoSidedSubGammaMGF_sum_of_moment_growth
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C a : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ s, X i ω)
      (2 * (s.card : ℝ) * C ^ 2 * a ^ 2).toNNReal (C * a ^ 2).toNNReal μ :=
  h_indep.hasTwoSidedSubGammaMGF_sum_of_factorial_moment_le hX hmean
    (fun _ _ ↦ mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hC 2)) (pow_nonneg ha 2))
    (mul_nonneg hC (pow_nonneg ha 2))
    (fun i hi m hm ↦ ⟨(hmom i hi m hm).1,
      (hmom i hi m hm).2.trans_eq (factorial_moment_growth_eq hm)⟩)
    (le_of_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring))

/-- **Independent-sum rational Bernstein bound under Ferraty–Vieu moment growth**: for `ε ≥ 0`,
`μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
  2 * exp (-ε ^ 2 / (2 * (2 * s.card * C ^ 2 * a ^ 2 + C * a ^ 2 * ε)))`. -/
theorem measureReal_abs_sum_ge_le_of_moment_growth
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C a ε : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (2 * (s.card : ℝ) * C ^ 2 * a ^ 2 + C * a ^ 2 * ε))) := by
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (s.card : ℝ) * C ^ 2 * a ^ 2),
      Real.coe_toNNReal _ (by positivity : 0 ≤ C * a ^ 2)] using
    (h_indep.hasTwoSidedSubGammaMGF_sum_of_moment_growth hX hmean hC ha hmom
      ).measureReal_abs_ge_le hε

private lemma sqrt_two_mul_two_card_eq {sCard C a u : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) :
    Real.sqrt (2 * (2 * sCard * C ^ 2 * a ^ 2) * u) = 2 * C * a * Real.sqrt (sCard * u) := by
  rw [show 2 * (2 * sCard * C ^ 2 * a ^ 2) * u = (2 * C * a) ^ 2 * (sCard * u) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Independent-sum strict quantile bound under Ferraty–Vieu moment growth**: for `u ≥ 0`,
`μ.real {ω | 2 * C * a * √(s.card * u) + C * a ^ 2 * u < |∑ i ∈ s, X i ω|} ≤ 2 * exp (-u)`. -/
theorem measureReal_abs_sum_gt_quantile_le_of_moment_growth
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C a u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) (hu : 0 ≤ u) :
    μ.real {ω | 2 * C * a * Real.sqrt ((s.card : ℝ) * u) + C * a ^ 2 * u <
        |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (s.card : ℝ) * C ^ 2 * a ^ 2),
      Real.coe_toNNReal _ (by positivity : 0 ≤ C * a ^ 2),
      sqrt_two_mul_two_card_eq hC ha] using
    (h_indep.hasTwoSidedSubGammaMGF_sum_of_moment_growth hX hmean hC ha hmom
      ).measureReal_abs_gt_quantile_le hu

/-- **Independent-sum weak quantile bound under Ferraty–Vieu moment growth**: when `0 < C` and
`0 < a`, for every `u ≥ 0`,
`μ.real {ω | 2 * C * a * √(s.card * u) + C * a ^ 2 * u ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-u)`. -/
theorem measureReal_abs_sum_ge_quantile_le_of_moment_growth
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C a u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 < C) (ha : 0 < a)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) (hu : 0 ≤ u) :
    μ.real {ω | 2 * C * a * Real.sqrt ((s.card : ℝ) * u) + C * a ^ 2 * u ≤
        |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  have hc_pos : 0 < (C * a ^ 2).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (s.card : ℝ) * C ^ 2 * a ^ 2),
      Real.coe_toNNReal _ (by positivity : 0 ≤ C * a ^ 2),
      sqrt_two_mul_two_card_eq hC.le ha.le] using
    (h_indep.hasTwoSidedSubGammaMGF_sum_of_moment_growth hX hmean hC.le ha.le hmom
      ).measureReal_abs_ge_quantile_le (Or.inr hc_pos) hu

private lemma quantile_inv_eq {C sCard u φ : ℝ} (hφ : 0 < φ) :
    2 * C * Real.sqrt φ⁻¹ * Real.sqrt (sCard * u) + C * Real.sqrt φ⁻¹ ^ 2 * u =
      2 * C * Real.sqrt (sCard * u * φ⁻¹) + C * φ⁻¹ * u := by
  have hsq : Real.sqrt φ⁻¹ ^ 2 = φ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hφ.le)
  have hsqrt : Real.sqrt φ⁻¹ * Real.sqrt (sCard * u) = Real.sqrt (sCard * u * φ⁻¹) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hφ.le), mul_comm]
  rw [mul_assoc (2 * C), hsqrt, hsq]

/-- **Inverse-scale rational Bernstein bound**: specialization of
`measureReal_abs_sum_ge_le_of_moment_growth` with `a ^ 2 = φ⁻¹` (`0 < φ`). -/
theorem measureReal_abs_sum_ge_le_of_moment_growth_inv
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C φ ε : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 ≤ C) (hφ : 0 < φ)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * (φ⁻¹) ^ (m - 1)) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (2 * (s.card : ℝ) * C ^ 2 * φ⁻¹ + C * φ⁻¹ * ε))) := by
  have hsq : Real.sqrt φ⁻¹ ^ 2 = φ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hφ.le)
  have hb := h_indep.measureReal_abs_sum_ge_le_of_moment_growth hX hmean hC (Real.sqrt_nonneg φ⁻¹)
    (fun i hi m hm ↦ ⟨(hmom i hi m hm).1,
      by simpa only [moment_growth_inv_eq hφ hm] using (hmom i hi m hm).2⟩) hε
  simpa only [hsq] using hb

/-- **Inverse-scale strict quantile bound**: specialization of
`measureReal_abs_sum_gt_quantile_le_of_moment_growth` with `a ^ 2 = φ⁻¹` (`0 < φ`). -/
theorem measureReal_abs_sum_gt_quantile_le_of_moment_growth_inv
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C φ u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 ≤ C) (hφ : 0 < φ)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * (φ⁻¹) ^ (m - 1)) (hu : 0 ≤ u) :
    μ.real {ω | 2 * C * Real.sqrt ((s.card : ℝ) * u * φ⁻¹) + C * φ⁻¹ * u <
        |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  have hq := h_indep.measureReal_abs_sum_gt_quantile_le_of_moment_growth hX hmean hC
    (Real.sqrt_nonneg φ⁻¹) (fun i hi m hm ↦ ⟨(hmom i hi m hm).1,
      by simpa only [moment_growth_inv_eq hφ hm] using (hmom i hi m hm).2⟩) hu
  simpa only [quantile_inv_eq hφ] using hq

/-- **Inverse-scale weak quantile bound**: specialization of
`measureReal_abs_sum_ge_quantile_le_of_moment_growth` with `a ^ 2 = φ⁻¹` (`0 < C`, `0 < φ`). -/
theorem measureReal_abs_sum_ge_quantile_le_of_moment_growth_inv
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {C φ u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) (hC : 0 < C) (hφ : 0 < φ)
    (hmom : ∀ i ∈ s, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X i ω| ^ m) μ ∧
      ∫ ω, |X i ω| ^ m ∂μ ≤ (m.factorial : ℝ) * C ^ m * (φ⁻¹) ^ (m - 1)) (hu : 0 ≤ u) :
    μ.real {ω | 2 * C * Real.sqrt ((s.card : ℝ) * u * φ⁻¹) + C * φ⁻¹ * u ≤
        |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-u) := by
  have hq := h_indep.measureReal_abs_sum_ge_quantile_le_of_moment_growth hX hmean hC
    (Real.sqrt_pos.mpr (inv_pos.mpr hφ)) (fun i hi m hm ↦ ⟨(hmom i hi m hm).1,
      by simpa only [moment_growth_inv_eq hφ hm] using (hmom i hi m hm).2⟩) hu
  simpa only [quantile_inv_eq hφ] using hq

end iIndepFun

end IndependentSums

/-! ### 3. Triangular-array Borel–Cantelli rates and finite-union covering bounds -/

section TriangularAndCovering

private lemma measureReal_abs_sum_div_gt_le_of_moment_growth_single
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} {C a u r : ℝ}
    (hn : 1 ≤ n) (hindep : iIndepFun X P)
    (hX : ∀ i ∈ Finset.range n, AEMeasurable (X i) P)
    (hmean : ∀ i ∈ Finset.range n, P[X i] = 0)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hmom : ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X i ω| ^ m) P ∧
        ∫ ω, |X i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2))
    (hr : 2 * C * a * Real.sqrt (u / (n : ℝ)) + C * a ^ 2 * u / (n : ℝ) ≤ r) :
    P.real {ω | r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω|} ≤ 2 * Real.exp (-u) := by
  have := hindep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_thr : 2 * C * a * Real.sqrt ((Finset.range n).card * u) + C * a ^ 2 * u <
      (n : ℝ) * r ∨
      2 * C * a * Real.sqrt ((Finset.range n).card * u) + C * a ^ 2 * u = (n : ℝ) * r := by
    have hsqrt_n : (n : ℝ) * Real.sqrt (u / (n : ℝ)) = Real.sqrt ((n : ℝ) * u) := by
      calc (n : ℝ) * Real.sqrt (u / (n : ℝ))
          = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (u / (n : ℝ)) := by rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * (u / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((n : ℝ) * u) := by congr 1; field_simp
    have hq_eq : (n : ℝ) * (2 * C * a * Real.sqrt (u / (n : ℝ)) + C * a ^ 2 * u / (n : ℝ)) =
        2 * C * a * Real.sqrt ((Finset.range n).card * u) + C * a ^ 2 * u := by
      rw [Finset.card_range, mul_add, ← mul_assoc _ (2 * C * a),
        show (n : ℝ) * (2 * C * a) = 2 * C * a * (n : ℝ) by ring, mul_assoc (2 * C * a),
        hsqrt_n, mul_div_cancel₀ _ hn_pos.ne']
    exact eq_or_lt_of_le (hq_eq ▸ mul_le_mul_of_nonneg_left hr hn_pos.le) |>.symm
  have hsub : {ω | r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω|} ⊆
      {ω | 2 * C * a * Real.sqrt (((Finset.range n).card : ℝ) * u) + C * a ^ 2 * u <
        |∑ i ∈ Finset.range n, X i ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hmul : (n : ℝ) * r < |∑ i ∈ Finset.range n, X i ω| := by
      have h1 := (mul_lt_mul_iff_right₀ hn_pos).mpr hω
      rwa [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
    rcases h_thr with hlt | heq
    · exact hlt.trans hmul
    · exact heq ▸ hmul
  exact (measureReal_mono hsub).trans
    (hindep.measureReal_abs_sum_gt_quantile_le_of_moment_growth hX hmean hC ha hmom hu)

/-- **Triangular-array Borel–Cantelli almost-sure convergence rate (deterministic constant)**:
given rowwise independent, centered `(X n i)` (`i ∈ Finset.range n`) satisfying for each `n ≥ 2`
the Ferraty–Vieu moment growth `∫ |X n i| ^ m ≤ m! * C ^ m * (φ n)⁻¹ ^ (m - 1)` (`0 ≤ C`,
`0 < φ n`) and `Real.log n / (n * φ n) ≤ M`, there exists a deterministic constant `K > 0` such
that almost surely there exists `N : ℕ` with
`|(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X n i ω| ≤ K * √(Real.log n / (n * φ n))` for all `n ≥ N`.
-/
theorem exists_ae_eventually_abs_sum_div_le_sqrt_log_of_moment_growth
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {φ : ℕ → ℝ} {C M : ℝ}
    (hindep : ∀ n : ℕ, 2 ≤ n → iIndepFun (X n) P)
    (hX : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, AEMeasurable (X n i) P)
    (hmean : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, P[X n i] = 0)
    (hC : 0 ≤ C) (hφ : ∀ n : ℕ, 2 ≤ n → 0 < φ n)
    (hmom : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X n i ω| ^ m) P ∧
        ∫ ω, |X n i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * (φ n)⁻¹ ^ (m - 1))
    (hM : ∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) / ((n : ℝ) * φ n) ≤ M) :
    ∃ K > 0, ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X n i ω| ≤
        K * Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * φ n)) := by
  -- Step 1: choose the deterministic threshold constant `K` from `C + 1` and `max M 1`.
  let C₁ : ℝ := C + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  let M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let K : ℝ := 4 * C₁ * (Real.sqrt M₀ + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  let E : ℕ → Set Ω := fun n ↦
    {ω | K * Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * φ n)) <
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X n i ω|}
  -- Step 2: bound each row exceedance probability `P.real (E n) ≤ 2 * (n ^ 2)⁻¹` for `n ≥ 2`.
  have h_E_le : ∀ n : ℕ, 2 ≤ n → P.real (E n) ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hφ_pos : 0 < φ n := hφ n hn
    let u : ℝ := Real.log (n : ℝ) / ((n : ℝ) * φ n)
    have hu_pos : 0 < u := div_pos hlog_pos (mul_pos hn_pos hφ_pos)
    have hu_le : u ≤ M₀ := (hM n hn).trans (le_max_left M 1)
    let ε : ℝ := (n : ℝ) * (K * Real.sqrt u)
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hsub : E n ⊆ {ω | ε ≤ |∑ i ∈ Finset.range n, X n i ω|} := fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq] at hω ⊢
      have h1 := (mul_lt_mul_iff_right₀ hn_pos).mpr hω
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), mul_inv_cancel_left₀ hn_pos.ne'] at h1
      exact h1.le
    have hmom₁ : ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m →
        Integrable (fun ω ↦ |X n i ω| ^ m) P ∧
          ∫ ω, |X n i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C₁ ^ m * (φ n)⁻¹ ^ (m - 1) :=
      fun i hi m hm ↦ ⟨(hmom n hn i hi m hm).1, (hmom n hn i hi m hm).2.trans (by
        have hC_le : C ^ m ≤ C₁ ^ m := pow_le_pow_left₀ hC (by dsimp [C₁]; linarith) m
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le
          (Nat.cast_nonneg _)) (pow_nonneg (inv_nonneg.mpr hφ_pos.le) _))⟩
    have hbern := (measureReal_mono hsub).trans
      ((hindep n hn).measureReal_abs_sum_ge_le_of_moment_growth_inv
        (hX n hn) (hmean n hn) hC₁.le hφ_pos hmom₁ hε)
    rw [Finset.card_range] at hbern
    let D : ℝ := 2 * (2 * (n : ℝ) * C₁ ^ 2 * (φ n)⁻¹ + C₁ * (φ n)⁻¹ * ε)
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have h_exp_le : 2 * Real.log (n : ℝ) ≤ ε ^ 2 / D := by
      rw [le_div_iff₀ hD_pos]
      have hε_sq : ε ^ 2 = K ^ 2 * ((n : ℝ) / φ n) * Real.log (n : ℝ) := by
        dsimp [ε]
        rw [mul_pow, mul_pow, Real.sq_sqrt hu_pos.le]
        dsimp [u]
        field_simp
      have hD_eq : D = 2 * ((n : ℝ) / φ n) * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt u) := by
        dsimp [D, ε]
        field_simp
      have hsqrt_le : Real.sqrt u ≤ Real.sqrt M₀ := Real.sqrt_le_sqrt hu_le
      have hK_quad : 4 * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt u) ≤ K ^ 2 := by
        have h1 : 4 * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt u) ≤
            4 * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt M₀) := by gcongr
        have h2 : 4 * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt M₀) ≤ K ^ 2 := by
          dsimp [K]
          nlinarith [Real.sq_sqrt hM₀.le, Real.sqrt_nonneg M₀]
        exact h1.trans h2
      rw [hε_sq, hD_eq]
      calc 2 * Real.log (n : ℝ) * (2 * ((n : ℝ) / φ n) * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt u))
          = 4 * (2 * C₁ ^ 2 + C₁ * K * Real.sqrt u) * (((n : ℝ) / φ n) * Real.log (n : ℝ)) := by
            ring
        _ ≤ K ^ 2 * (((n : ℝ) / φ n) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_quad (by positivity)
        _ = K ^ 2 * ((n : ℝ) / φ n) * Real.log (n : ℝ) := by ring
    refine hbern.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    calc Real.exp (-ε ^ 2 / D)
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = Real.exp (Real.log (((n : ℝ) ^ 2)⁻¹)) := by
          congr 1; rw [Real.log_inv, Real.log_pow]; push_cast; ring
      _ = ((n : ℝ) ^ 2)⁻¹ := Real.exp_log (by positivity)
  -- Step 3: conclude by the first Borel–Cantelli lemma via `p = 2` summability.
  have hsum : Summable (fun n : ℕ ↦ P.real (E n)) := by
    have hp : Summable (fun n : ℕ ↦ 2 * (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective
        (add_left_injective 2)).mul_left 2 |>.congr fun n ↦ by simp
    exact (summable_nat_add_iff 2).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ h_E_le (n + 2) (by omega)) hp)
  have h_eq : (fun n ↦ ENNReal.ofReal (P.real (E n))) = fun n ↦ P (E n) :=
    funext fun _ ↦ ofReal_measureReal
  have h_ne_top : (∑' n, P (E n)) ≠ ∞ := by
    simpa only [h_eq] using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h_ne_top] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hnot := hN₀ n ((le_max_left N₀ 2).trans hn)
  simpa only [E, Set.mem_ofPred_eq, not_lt] using hnot

/-- **Triangular-array Borel–Cantelli almost-sure convergence rate**: under rowwise independence,
centering, Ferraty–Vieu moment growth `∫ |X n i| ^ m ≤ m! * C ^ m * (φ n)⁻¹ ^ (m - 1)` for
`n ≥ 2` (`0 < φ n`), and `Real.log n / (n * φ n) ≤ M`, almost surely there exist `K > 0` and
`N : ℕ` such that `|(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X n i ω| ≤ K * √(Real.log n / (n * φ n))`
for all `n ≥ N`. -/
theorem ae_eventually_abs_sum_div_le_sqrt_log_of_moment_growth
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {φ : ℕ → ℝ} {C M : ℝ}
    (hindep : ∀ n : ℕ, 2 ≤ n → iIndepFun (X n) P)
    (hX : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, AEMeasurable (X n i) P)
    (hmean : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, P[X n i] = 0)
    (hC : 0 ≤ C) (hφ : ∀ n : ℕ, 2 ≤ n → 0 < φ n)
    (hmom : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X n i ω| ^ m) P ∧
        ∫ ω, |X n i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * (φ n)⁻¹ ^ (m - 1))
    (hM : ∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) / ((n : ℝ) * φ n) ≤ M) :
    ∀ᵐ ω ∂P, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X n i ω| ≤
        K * Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * φ n)) := by
  let ⟨K, hK, hae⟩ := exists_ae_eventually_abs_sum_div_le_sqrt_log_of_moment_growth
    hindep hX hmean hC hφ hmom hM
  exact hae.mono fun _ hω ↦ ⟨K, hK, hω⟩

/-- **Finite-union covering quantile bound under Ferraty–Vieu moment growth**: for `n ≥ 1`,
`J : Finset ι`, `u ≥ 0`, and `r ≥ 2 * C * a * √(u / n) + C * a ^ 2 * u / n`,
`P.real {ω | ∃ j ∈ J, r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} ≤ 2 * J.card * exp (-u)`.
-/
theorem measureReal_exists_abs_sum_div_gt_le_of_moment_growth
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℕ → Ω → ℝ}
    {J : Finset ι} {n : ℕ} {C a u r : ℝ} (hn : 1 ≤ n) (hindep : ∀ j ∈ J, iIndepFun (X j) P)
    (hX : ∀ j ∈ J, ∀ i ∈ Finset.range n, AEMeasurable (X j i) P)
    (hmean : ∀ j ∈ J, ∀ i ∈ Finset.range n, P[X j i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hmom : ∀ j ∈ J, ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X j i ω| ^ m) P ∧
      ∫ ω, |X j i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2))
    (hr : 2 * C * a * Real.sqrt (u / (n : ℝ)) + C * a ^ 2 * u / (n : ℝ) ≤ r) :
    P.real {ω | ∃ j ∈ J, r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} ≤
      2 * (J.card : ℝ) * Real.exp (-u) := by
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hJ; have := (hindep j₀ hj₀).isProbabilityMeasure
    rw [show {ω | ∃ j ∈ J, r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} =
        ⋃ j ∈ J, {ω | r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} by ext ω; simp]
    calc P.real (⋃ j ∈ J, {ω | r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|})
        ≤ ∑ j ∈ J, P.real {ω | r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} :=
          measureReal_biUnion_finset_le J _
      _ ≤ ∑ _j ∈ J, 2 * Real.exp (-u) := Finset.sum_le_sum fun j hj ↦
          measureReal_abs_sum_div_gt_le_of_moment_growth_single hn (hindep j hj) (hX j hj)
            (hmean j hj) hC ha hu (hmom j hj) hr
      _ = 2 * (J.card : ℝ) * Real.exp (-u) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]; simp

/-- **Finite-supremum covering quantile bound under Ferraty–Vieu moment growth**:
`P.real {ω | r < sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' J)} ≤
  2 * J.card * exp (-u)`
for `r ≥ 2 * C * a * √(u / n) + C * a ^ 2 * u / n` (`n ≥ 1`, `u ≥ 0`). -/
theorem measureReal_sSup_finset_abs_sum_div_gt_le_of_moment_growth
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℕ → Ω → ℝ}
    {J : Finset ι} {n : ℕ} {C a u r : ℝ} (hn : 1 ≤ n) (hindep : ∀ j ∈ J, iIndepFun (X j) P)
    (hX : ∀ j ∈ J, ∀ i ∈ Finset.range n, AEMeasurable (X j i) P)
    (hmean : ∀ j ∈ J, ∀ i ∈ Finset.range n, P[X j i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hmom : ∀ j ∈ J, ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X j i ω| ^ m) P ∧
      ∫ ω, |X j i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2))
    (hr : 2 * C * a * Real.sqrt (u / (n : ℝ)) + C * a ^ 2 * u / (n : ℝ) ≤ r) :
    P.real {ω | r <
        sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' (J : Set ι))} ≤
      2 * (J.card : ℝ) * Real.exp (-u) := by
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hJ; have := (hindep j₀ hj₀).isProbabilityMeasure
    have hsub : {ω | r <
          sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' (J : Set ι))} ⊆
        {ω | ∃ j ∈ J, r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨y, ⟨j, hj, rfl⟩, hy⟩ :=
        (lt_csSup_iff (J.finite_toSet.image _).bddAbove
          ((Finset.coe_nonempty.mpr ⟨j₀, hj₀⟩).image _)).mp hω
      exact ⟨j, hj, hy⟩
    exact (measureReal_mono hsub).trans
      (measureReal_exists_abs_sum_div_gt_le_of_moment_growth hn hindep hX hmean hC ha hu hmom hr)
  · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ; subst hJ0; simp [hr0.not_gt]

private lemma inv_covering_quantile_le {n : ℕ} {C φ u r : ℝ} (hφ : 0 < φ)
    (hr : 2 * C * Real.sqrt (u / ((n : ℝ) * φ)) + C * u / ((n : ℝ) * φ) ≤ r) :
    2 * C * Real.sqrt φ⁻¹ * Real.sqrt (u / (n : ℝ)) + C * Real.sqrt φ⁻¹ ^ 2 * u / (n : ℝ) ≤ r := by
  have hsq : Real.sqrt φ⁻¹ ^ 2 = φ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hφ.le)
  have hsqrt : Real.sqrt φ⁻¹ * Real.sqrt (u / (n : ℝ)) = Real.sqrt (u / ((n : ℝ) * φ)) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hφ.le)]; congr 1; field_simp
  calc 2 * C * Real.sqrt φ⁻¹ * Real.sqrt (u / (n : ℝ)) + C * Real.sqrt φ⁻¹ ^ 2 * u / (n : ℝ)
      = 2 * C * Real.sqrt (u / ((n : ℝ) * φ)) + C * u / ((n : ℝ) * φ) := by
        rw [mul_assoc (2 * C), hsqrt, hsq]; congr 1; field_simp
    _ ≤ r := hr

/-- **Inverse-scale finite-union covering quantile bound**: specialization of
`measureReal_exists_abs_sum_div_gt_le_of_moment_growth` with `a ^ 2 = φ⁻¹` (`0 < φ`). -/
theorem measureReal_exists_abs_sum_div_gt_le_of_moment_growth_inv
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℕ → Ω → ℝ}
    {J : Finset ι} {n : ℕ} {C φ u r : ℝ} (hn : 1 ≤ n) (hindep : ∀ j ∈ J, iIndepFun (X j) P)
    (hX : ∀ j ∈ J, ∀ i ∈ Finset.range n, AEMeasurable (X j i) P)
    (hmean : ∀ j ∈ J, ∀ i ∈ Finset.range n, P[X j i] = 0) (hC : 0 ≤ C) (hφ : 0 < φ) (hu : 0 ≤ u)
    (hmom : ∀ j ∈ J, ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X j i ω| ^ m) P ∧
      ∫ ω, |X j i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * (φ⁻¹) ^ (m - 1))
    (hr : 2 * C * Real.sqrt (u / ((n : ℝ) * φ)) + C * u / ((n : ℝ) * φ) ≤ r) :
    P.real {ω | ∃ j ∈ J, r < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} ≤
      2 * (J.card : ℝ) * Real.exp (-u) :=
  measureReal_exists_abs_sum_div_gt_le_of_moment_growth hn hindep hX hmean hC
    (Real.sqrt_nonneg φ⁻¹) hu (fun j hj i hi m hm ↦ ⟨(hmom j hj i hi m hm).1,
      by simpa only [moment_growth_inv_eq hφ hm] using (hmom j hj i hi m hm).2⟩)
    (inv_covering_quantile_le hφ hr)

/-- **Inverse-scale finite-supremum covering quantile bound**: specialization of
`measureReal_sSup_finset_abs_sum_div_gt_le_of_moment_growth` with `a ^ 2 = φ⁻¹` (`0 < φ`). -/
theorem measureReal_sSup_finset_abs_sum_div_gt_le_of_moment_growth_inv
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℕ → Ω → ℝ}
    {J : Finset ι} {n : ℕ} {C φ u r : ℝ} (hn : 1 ≤ n) (hindep : ∀ j ∈ J, iIndepFun (X j) P)
    (hX : ∀ j ∈ J, ∀ i ∈ Finset.range n, AEMeasurable (X j i) P)
    (hmean : ∀ j ∈ J, ∀ i ∈ Finset.range n, P[X j i] = 0) (hC : 0 ≤ C) (hφ : 0 < φ) (hu : 0 ≤ u)
    (hmom : ∀ j ∈ J, ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X j i ω| ^ m) P ∧
      ∫ ω, |X j i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * (φ⁻¹) ^ (m - 1))
    (hr : 2 * C * Real.sqrt (u / ((n : ℝ) * φ)) + C * u / ((n : ℝ) * φ) ≤ r) :
    P.real {ω | r <
        sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' (J : Set ι))} ≤
      2 * (J.card : ℝ) * Real.exp (-u) :=
  measureReal_sSup_finset_abs_sum_div_gt_le_of_moment_growth hn hindep hX hmean hC
    (Real.sqrt_nonneg φ⁻¹) hu (fun j hj i hi m hm ↦ ⟨(hmom j hj i hi m hm).1,
      by simpa only [moment_growth_inv_eq hφ hm] using (hmom j hj i hi m hm).2⟩)
    (inv_covering_quantile_le hφ hr)

/-- **Finite-union rational Bernstein bound under Ferraty–Vieu moment growth**: for `n ≥ 1`,
`J : Finset ι`, and `r ≥ 0`,
`P.real {ω | ∃ j ∈ J, r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} ≤
  2 * J.card * exp (-(n * r ^ 2) / (2 * (2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r)))`. -/
theorem measureReal_exists_abs_sum_div_ge_le_of_moment_growth
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℕ → Ω → ℝ}
    {J : Finset ι} {n : ℕ} {C a r : ℝ} (hn : 1 ≤ n) (hindep : ∀ j ∈ J, iIndepFun (X j) P)
    (hX : ∀ j ∈ J, ∀ i ∈ Finset.range n, AEMeasurable (X j i) P)
    (hmean : ∀ j ∈ J, ∀ i ∈ Finset.range n, P[X j i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hmom : ∀ j ∈ J, ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X j i ω| ^ m) P ∧
      ∫ ω, |X j i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) (hr : 0 ≤ r) :
    P.real {ω | ∃ j ∈ J, r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} ≤
      2 * (J.card : ℝ) *
        Real.exp (-(n : ℝ) * r ^ 2 / (2 * (2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r))) := by
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hJ; have := (hindep j₀ hj₀).isProbabilityMeasure
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show {ω | ∃ j ∈ J, r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} =
        ⋃ j ∈ J, {ω | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} by ext ω; simp]
    refine (measureReal_biUnion_finset_le J _).trans ?_
    calc ∑ j ∈ J, P.real {ω | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|}
        ≤ ∑ _j ∈ J, 2 * Real.exp
            (-(n : ℝ) * r ^ 2 / (2 * (2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hsub : {ω | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} ⊆
              {ω | (n : ℝ) * r ≤ |∑ i ∈ Finset.range n, X j i ω|} := fun ω hω ↦ by
            simp only [Set.mem_ofPred_eq] at hω ⊢
            have h1 := (mul_le_mul_iff_right₀ hn_pos).mpr hω
            rwa [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
          refine (measureReal_mono hsub).trans ?_
          have hbern := (hindep j hj).measureReal_abs_sum_ge_le_of_moment_growth
            (hX j hj) (hmean j hj) hC ha (hmom j hj) (mul_nonneg hn_pos.le hr)
          rw [Finset.card_range] at hbern
          refine hbern.trans_eq ?_
          congr 2
          by_cases hca : C * a ^ 2 = 0
          · have hCa0 : C ^ 2 * a ^ 2 = 0 := by nlinarith [sq_nonneg C, sq_nonneg a]
            rw [show 2 * (n : ℝ) * C ^ 2 * a ^ 2 = 2 * (n : ℝ) * (C ^ 2 * a ^ 2) by ring,
              show 2 * C ^ 2 * a ^ 2 = 2 * (C ^ 2 * a ^ 2) by ring, hca, hCa0]; simp
          · have hpos : 0 < C * a ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hca)
            have hC_pos : 0 < C := by nlinarith [sq_nonneg a]
            have ha2_pos : 0 < a ^ 2 := by nlinarith
            have hden : 2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r ≠ 0 := by positivity
            field_simp [hden]
      _ = 2 * (J.card : ℝ) *
            Real.exp (-(n : ℝ) * r ^ 2 / (2 * (2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]; simp

/-- **Finite-supremum rational Bernstein bound under Ferraty–Vieu moment growth**: for `n ≥ 1`,
nonempty `J : Finset ι`, and `r ≥ 0`,
`P.real {ω | r ≤ sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' J)} ≤
  2 * J.card * exp (-(n * r ^ 2) / (2 * (2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r)))`. -/
theorem measureReal_sSup_finset_abs_sum_div_ge_le_of_moment_growth
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → ℕ → Ω → ℝ}
    {J : Finset ι} {n : ℕ} {C a r : ℝ} (hn : 1 ≤ n) (hJ : J.Nonempty)
    (hindep : ∀ j ∈ J, iIndepFun (X j) P)
    (hX : ∀ j ∈ J, ∀ i ∈ Finset.range n, AEMeasurable (X j i) P)
    (hmean : ∀ j ∈ J, ∀ i ∈ Finset.range n, P[X j i] = 0) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hmom : ∀ j ∈ J, ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |X j i ω| ^ m) P ∧
      ∫ ω, |X j i ω| ^ m ∂P ≤ (m.factorial : ℝ) * C ^ m * a ^ (2 * m - 2)) (hr : 0 ≤ r) :
    P.real {ω | r ≤
        sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' (J : Set ι))} ≤
      2 * (J.card : ℝ) *
        Real.exp (-(n : ℝ) * r ^ 2 / (2 * (2 * C ^ 2 * a ^ 2 + C * a ^ 2 * r))) := by
  obtain ⟨j₀, hj₀⟩ := hJ; have := (hindep j₀ hj₀).isProbabilityMeasure
  have hsub : {ω | r ≤
        sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' (J : Set ι))} ⊆
      {ω | ∃ j ∈ J, r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' ⟨j₀, hj₀⟩
      (fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|)
    have hcsup : sSup ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) '' (J : Set ι)) =
        J.sup' ⟨j₀, hj₀⟩ (fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) := by
      have hne : ((fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) ''
          (J : Set ι)).Nonempty := (Finset.coe_nonempty.mpr ⟨j₀, hj₀⟩).image _
      apply le_antisymm
      · exact csSup_le hne fun y ⟨k, hk, hky⟩ ↦ hky ▸
          Finset.le_sup' (f := fun j ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X j i ω|) hk
      · exact Finset.sup'_le ⟨j₀, hj₀⟩ _
          fun k hk ↦ le_csSup (J.finite_toSet.image _).bddAbove ⟨k, hk, rfl⟩
    exact ⟨j, hj, hω.trans_eq (hcsup.trans hmax)⟩
  exact (measureReal_mono hsub).trans
    (measureReal_exists_abs_sum_div_ge_le_of_moment_growth hn hindep hX hmean hC ha hmom hr)

end TriangularAndCovering

/-! ### 4. Nontrivial positive and sharpness witnesses -/

section Witnesses

private lemma add_one_pow_le_two_pow_mul_pow_add_one {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    (x + 1) ^ m ≤ 2 ^ (m - 1) * (x ^ m + 1) := by
  have hcv := (convexOn_pow m).2 hx zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, one_pow] at hcv
  rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * 1 = (x + 1) / 2 by ring, div_pow] at hcv
  have hm' := mul_le_mul_of_nonneg_left hcv (pow_nonneg zero_le_two m)
  rw [mul_div_cancel₀ _ (pow_ne_zero m two_ne_zero),
    show (2 : ℝ) ^ m * (1 / 2 * x ^ m + 1 / 2 * 1) = 2 ^ (m - 1) * (x ^ m + 1) by
      rw [show (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hm]]; ring]
    at hm'
  exact hm'

private lemma ae_abs_sub_one_pow_le_expMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂expMeasure 1, |x - 1| ^ m ≤ 2 ^ (m - 1) * (x ^ m + 1) := by
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  have habs : |x - 1| ≤ x + 1 := by
    simpa only [abs_of_nonneg hx.le, abs_one] using abs_sub x 1
  exact (pow_le_pow_left₀ (abs_nonneg _) habs m).trans
    (add_one_pow_le_two_pow_mul_pow_add_one hx.le hm)

private lemma two_pow_eq_four_mul {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hm]

/-- Every natural absolute central power `|x - 1| ^ m` is integrable under `expMeasure 1`. -/
theorem integrable_abs_sub_one_pow_expMeasure (m : ℕ) :
    Integrable (fun x : ℝ ↦ |x - 1| ^ m) (expMeasure 1) := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hint_dom : Integrable (fun x : ℝ ↦ 2 ^ (m - 1) * (x ^ m + 1)) (expMeasure 1) :=
    ((TauCeti.Probability.integrable_pow_expMeasure one_pos m).add (integrable_const 1)).const_mul _
  refine hint_dom.mono' (by fun_prop) ?_
  filter_upwards [ae_abs_sub_one_pow_le_expMeasure hm] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
  exact hx

/-- Factorial upper bound on `|x - 1| ^ m` under the unit exponential law `expMeasure 1`:
for every `m ≥ 1`, `∫ x, |x - 1| ^ m ∂expMeasure 1 ≤ m! * 2 ^ m`. -/
theorem integral_abs_sub_one_pow_expMeasure_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : ℝ, |x - 1| ^ m ∂expMeasure 1 ≤ (m.factorial : ℝ) * 2 ^ m := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hint_dom : Integrable (fun x : ℝ ↦ 2 ^ (m - 1) * (x ^ m + 1)) (expMeasure 1) :=
    ((TauCeti.Probability.integrable_pow_expMeasure one_pos m).add (integrable_const 1)).const_mul _
  have hle := integral_mono_ae (integrable_abs_sub_one_pow_expMeasure m) hint_dom
    (ae_abs_sub_one_pow_le_expMeasure hm)
  rw [integral_const_mul, integral_add (TauCeti.Probability.integrable_pow_expMeasure one_pos m)
    (integrable_const 1), TauCeti.Probability.integral_pow_expMeasure one_pos m, one_pow,
    div_one, integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
  have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc ∫ x : ℝ, |x - 1| ^ m ∂expMeasure 1
      ≤ 2 ^ (m - 1) * ((m.factorial : ℝ) + 1) := hle
    _ ≤ 2 ^ (m - 1) * (2 * (m.factorial : ℝ)) := by gcongr; linarith
    _ = (m.factorial : ℝ) * 2 ^ m := by
        rw [show (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hm]]; ring

private lemma integral_sub_one_expMeasure : (expMeasure (1 : ℝ))[fun x : ℝ ↦ x - 1] = 0 := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  rw [integral_sub hid (integrable_const 1), TauCeti.Probability.integral_id_expMeasure one_pos,
    inv_one, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]

/-- **Centered unit exponential sub-gamma MGF**: under `expMeasure 1`, `x ↦ x - 1` satisfies
`HasTwoSidedSubGammaMGF (fun x ↦ x - 1) 8 2 (expMeasure 1)`. -/
theorem hasTwoSidedSubGammaMGF_sub_one_expMeasure :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - 1) 8 2 (expMeasure 1) := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hsg := hasTwoSidedSubGammaMGF_of_factorial_moment_le (v := 8) (c := 2)
    (measurable_id.sub_const 1).aemeasurable integral_sub_one_expMeasure (by norm_num) (by norm_num)
    fun m hm ↦ ⟨integrable_abs_sub_one_pow_expMeasure m,
      (integral_abs_sub_one_pow_expMeasure_le (by omega)).trans_eq (by
        rw [two_pow_eq_four_mul hm]; ring)⟩
  simpa using hsg

/-- **Nontrivial positive witness on `ℕ → ℝ`**: for i.i.d. centered unit exponential variables
`X i ω = ω i - 1` under `P = (expMeasure 1) ^ ℕ`, every coordinate satisfies the factorial moment
bound `(v, c) = (8, 2)` and Ferraty–Vieu moment growth `(C, a) = (2, 1)`, finite sums satisfy the
two-sided Bernstein tail bound, and the empirical averages obey the Borel–Cantelli `√(log n / n)`
rate almost surely. -/
theorem exists_nontrivial_exp_momentBernstein_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ i, Measurable (X i)) ∧ (∀ i, P[X i] = 0) ∧
        (∀ i, ∀ m : ℕ, 2 ≤ m →
          Integrable (fun ω ↦ |X i ω| ^ m) P ∧
            ∫ ω, |X i ω| ^ m ∂P ≤ (m.factorial : ℝ) / 2 * 8 * 2 ^ (m - 2)) ∧
        (∀ i, HasTwoSidedSubGammaMGF (X i) 8 2 P) ∧
        (∀ n : ℕ, ∀ ε : ℝ, 0 ≤ ε →
          P.real {ω | ε ≤ |∑ i ∈ Finset.range n, X i ω|} ≤
            2 * Real.exp (-ε ^ 2 / (2 * (8 * (n : ℝ) + 2 * ε)))) ∧
        (∀ᵐ ω ∂P, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω| ≤
            K * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
  -- Step 1: construct the i.i.d. product measure of centered unit exponential coordinates.
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i - 1
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1) (X := fun _ (x : ℝ) ↦ x - 1)
      fun _ ↦ measurable_id.sub_const 1
  have hm : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).sub_const 1
  have hmp (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P (expMeasure 1) :=
    measurePreserving_eval_infinitePi _ i
  -- Step 2: verify zero mean, factorial moments, and sub-gamma MGF via coordinate marginals.
  have hmean (i : ℕ) : P[X i] = 0 := by
    have hint : P[X i] = ∫ x : ℝ, (x - 1) ∂P.map (fun ω : ℕ → ℝ ↦ ω i) :=
      (integral_map (hmp i).measurable.aemeasurable
        (continuous_id.sub continuous_const).aestronglyMeasurable).symm
    rw [show P[X i] = ∫ ω, (ω i - 1) ∂P from rfl, hint, (hmp i).map_eq]
    exact integral_sub_one_expMeasure
  have hmom (i : ℕ) (m : ℕ) (hm2 : 2 ≤ m) :
      Integrable (fun ω ↦ |X i ω| ^ m) P ∧
        ∫ ω, |X i ω| ^ m ∂P ≤ (m.factorial : ℝ) / 2 * 8 * 2 ^ (m - 2) := by
    have hint_f : Integrable (fun x : ℝ ↦ |x - 1| ^ m) (P.map (fun ω : ℕ → ℝ ↦ ω i)) := by
      rw [(hmp i).map_eq]; exact integrable_abs_sub_one_pow_expMeasure m
    have hint : Integrable (fun ω ↦ |X i ω| ^ m) P :=
      ((integrable_map_measure hint_f.aestronglyMeasurable
        (hmp i).measurable.aemeasurable).mp hint_f).congr (.of_forall fun _ ↦ rfl)
    have heq : ∫ ω, |X i ω| ^ m ∂P = ∫ x : ℝ, |x - 1| ^ m ∂expMeasure 1 := by
      rw [← (hmp i).map_eq]; exact (integral_map (hmp i).measurable.aemeasurable
        hint_f.aestronglyMeasurable).symm
    refine ⟨hint, heq ▸ (integral_abs_sub_one_pow_expMeasure_le (by omega)).trans_eq ?_⟩
    rw [two_pow_eq_four_mul hm2]; ring
  have hsg (i : ℕ) : HasTwoSidedSubGammaMGF (X i) 8 2 P := by
    simpa using hasTwoSidedSubGammaMGF_of_factorial_moment_le (v := 8) (c := 2)
      (hm i).aemeasurable (hmean i) (by norm_num) (by norm_num) (hmom i)
  -- Step 3: deduce finite-sum Bernstein tail bounds and the `√(log n / n)` Borel–Cantelli rate.
  have htail (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
      P.real {ω | ε ≤ |∑ i ∈ Finset.range n, X i ω|} ≤
        2 * Real.exp (-ε ^ 2 / (2 * (8 * (n : ℝ) + 2 * ε))) := by
    exact hind.measureReal_abs_sum_ge_le_of_factorial_moment_le (s := Finset.range n)
      (v := fun _ ↦ (8 : ℝ)) (V := 8 * (n : ℝ)) (c := 2)
      (fun i _ ↦ (hm i).aemeasurable) (fun i _ ↦ hmean i)
      (fun _ _ ↦ by norm_num) (by norm_num) (fun i _ ↦ hmom i)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]) hε
  have hmom_fv : ∀ n : ℕ, 2 ≤ n → ∀ i ∈ Finset.range n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |X i ω| ^ m) P ∧
        ∫ ω, |X i ω| ^ m ∂P ≤ (m.factorial : ℝ) * 2 ^ m * ((1 : ℝ)⁻¹) ^ (m - 1) := by
    intro n _ i _ m hm2
    refine ⟨(hmom i m hm2).1, (hmom i m hm2).2.trans_eq ?_⟩
    rw [inv_one, one_pow, mul_one, two_pow_eq_four_mul hm2]; ring
  have hbc : ∀ᵐ ω ∂P, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω| ≤ K * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    simpa using ae_eventually_abs_sum_div_le_sqrt_log_of_moment_growth
      (X := fun _ ↦ X) (φ := fun _ ↦ (1 : ℝ)) (C := 2) (M := 1)
      (fun _ _ ↦ hind) (fun _ _ i _ ↦ (hm i).aemeasurable) (fun _ _ i _ ↦ hmean i)
      (by norm_num) (fun _ _ ↦ zero_lt_one) hmom_fv
      (fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [mul_one, div_le_one hn_pos]
        exact (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
  exact ⟨P, X, inferInstance, inferInstance, hind, hm, hmean, hmom, hsg, htail, hbc⟩

/-- **Sharpness counterexample for zero-mean**: omitting `μ[X] = 0` fails
`HasTwoSidedSubGammaMGF`: under `Measure.dirac (1 : ℝ)`, `id` satisfies `∫ |x| ^ m = 1` (hence
both the factorial-moment bound with `(2, 1)` and Ferraty–Vieu moment growth with `(1, 1)` for all
`m ≥ 2`), yet `id` fails `HasTwoSidedSubGammaMGF id v c (Measure.dirac 1)` for every
`(v, c) : ℝ≥0 × ℝ≥0`. -/
theorem exists_nontrivial_noncentered_factorial_moment_not_hasTwoSidedSubGammaMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ μ[X] ≠ 0 ∧
        (∀ m : ℕ, 2 ≤ m →
          Integrable (fun ω ↦ |X ω| ^ m) μ ∧
            ∫ ω, |X ω| ^ m ∂μ ≤ (m.factorial : ℝ) / 2 * 2 * 1 ^ (m - 2)) ∧
        ∀ v c : ℝ≥0, ¬ HasTwoSidedSubGammaMGF X v c μ := by
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac (1 : ℝ), inferInstance, id, measurable_id,
    by simp, fun m hm ↦ ⟨integrable_dirac (by simp), ?_⟩, fun v c hsg ↦ ?_⟩
  · have hfac : (2 : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast (show 2 ≤ m.factorial from
        (show Nat.factorial 2 = 2 by decide) ▸ Nat.factorial_le hm)
    simp only [id_eq, integral_dirac, abs_one, one_pow, mul_one]
    linarith
  · have hzero := hsg.integral_eq_zero
    simp only [id_eq, integral_dirac] at hzero
    exact one_ne_zero hzero

end Witnesses

end ProbabilityTheory
end
