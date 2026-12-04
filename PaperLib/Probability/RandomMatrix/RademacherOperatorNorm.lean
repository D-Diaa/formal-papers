module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rademacher--Gaussian Comparison, Symmetrization, and Rademacher Matrix Operator Norms

This module establishes Rademacher-to-Gaussian comparison principles in normed spaces and applies
them to bound the expected Euclidean operator norm of Rademacher random matrices:
1. Exact pushforward invariance of `(rademacherMeasure).prod (gaussianReal 0 1)` under
   `(ε, g) ↦ ε * |g|`, and the deterministic Rademacher--Gaussian comparison inequality
   `integral_norm_rademacher_sum_le_gaussian` with constant `√(π / 2)`.
2. Vershynin's symmetrization and Gaussian comparison bound (Lemma 6.7.4) for sums of independent
   centered random vectors in any separable Banach space
   (`integral_norm_sum_le_two_integral_rademacher`, `integral_norm_sum_le_three_gaussian`).
3. The expected Euclidean operator-norm bound `√k + √n` for standard Gaussian `k × n` matrices
   (`integral_l2_opNorm_stdGaussianMatrix_le`), derived from Gordon--Chevet comparison.
4. Normalized Rademacher matrices `rademacherMatrix` and the expected operator-norm bound
   `3 * (1 + ρ ^ (-(1 / 2 : ℝ)))` when `k ≥ ρ * n` with `ρ > 0`
   (`integral_l2_opNorm_rademacherMatrix_le`, `expect_l2_opNorm_rademacherMatrix_le`,
   `expect_norm_rademacherMatrix_le`, `integral_norm_rademacherMatrix_le`).
5. Exact `1 × 1` and `2 × 2` non-vacuity, sharpness, and empty-dimension boundary witnesses.

## Main declarations

* `ProbabilityTheory.measurePreserving_rademacher_mul_abs_gaussian`,
  `ProbabilityTheory.measurePreserving_pi_rademacher_mul_abs_gaussian`,
  `ProbabilityTheory.integral_rademacher_gaussian_mul_abs`,
  `ProbabilityTheory.integral_norm_rademacher_sum_le_gaussian`,
  `ProbabilityTheory.expect_norm_rademacher_sum_le_gaussian`.
* `ProbabilityTheory.integral_norm_sum_le_two_integral_rademacher`,
  `ProbabilityTheory.integral_norm_sum_le_two_expect_rademacher`,
  `ProbabilityTheory.integral_norm_sum_le_three_gaussian`.
* `ProbabilityTheory.integral_l2_opNorm_stdGaussianMatrix_le`,
  `ProbabilityTheory.integral_matrix_l2_opNorm_stdGaussianMatrix_le`.
* `ProbabilityTheory.rademacherMatrix`, `ProbabilityTheory.rademacherMatrix_def`,
  `ProbabilityTheory.rademacherMatrix_apply`, `ProbabilityTheory.rademacherMatrix_zero_left`,
  `ProbabilityTheory.rademacherMatrix_zero_right`,
  `ProbabilityTheory.integral_l2_opNorm_rademacherMatrix_le_sqrt_pi_div_two`,
  `ProbabilityTheory.integral_l2_opNorm_rademacherMatrix_le`,
  `ProbabilityTheory.expect_l2_opNorm_rademacherMatrix_le`,
  `ProbabilityTheory.expect_norm_rademacherMatrix_le`,
  `ProbabilityTheory.integral_norm_rademacherMatrix_le`.
* `ProbabilityTheory.integral_norm_rademacher_sum_fin_one_sharp`,
  `ProbabilityTheory.exists_rademacher_symmetrization_nonvacuity_witness`,
  `ProbabilityTheory.expect_l2_opNorm_rademacherMatrix_one_one`,
  `ProbabilityTheory.exists_rademacherMatrix_two_two_witness`,
  `ProbabilityTheory.l2_opNorm_rademacherMatrix_zero_left`,
  `ProbabilityTheory.l2_opNorm_rademacherMatrix_zero_right`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Gaussian Sign-Abs Pushforward Invariance and Deterministic Comparison -/

section DeterministicComparison

/-- Multiplying the absolute value of a standard Gaussian by an independent Rademacher sign
preserves the standard Gaussian law `gaussianReal 0 1`. -/
theorem measurePreserving_rademacher_mul_abs_gaussian :
    MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 * |p.2|)
      (TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 * |p.2|) :=
    measurable_fst.mul (continuous_abs.measurable.comp measurable_snd)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hind_meas : Measurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 * |p.2|)) :=
    (measurable_const.indicator hs).comp hmeas
  rw [← lintegral_indicator_one (hmeas hs),
    show (fun p : ℝ × ℝ ↦
        ((fun q : ℝ × ℝ ↦ q.1 * |q.2|) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) p) =
      fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 * |p.2|) by ext p; rfl,
    lintegral_prod _ hind_meas.aemeasurable]
  have hrad_int : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ε, f ε ∂TauCeti.Probability.rademacherMeasure =
        (1 / 2 : ℝ≥0∞) * f (-1) + (1 / 2 : ℝ≥0∞) * f 1 := fun f hf ↦ by
    rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
      lintegral_dirac' _ hf]
    simp only [ENNReal.smul_def, smul_eq_mul, one_div,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  have hinner_meas :
      Measurable (fun ε : ℝ ↦ ∫⁻ g : ℝ, s.indicator 1 (ε * |g|) ∂gaussianReal 0 1) :=
    (Measurable.lintegral_prod_right' hind_meas : _)
  rw [hrad_int _ hinner_meas]
  have hsymm : ∀ g : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) (-|g|) + s.indicator (1 : ℝ → ℝ≥0∞) (|g|) =
      s.indicator (1 : ℝ → ℝ≥0∞) (-g) + s.indicator (1 : ℝ → ℝ≥0∞) g := fun g ↦ by
    rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg]
    · rw [abs_of_nonpos hg, neg_neg, add_comm]
  have h1 : Measurable (fun g : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (-|g|)) :=
    (measurable_const.indicator hs).comp (continuous_abs.measurable.neg)
  have h3 : Measurable (fun g : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (-g)) :=
    (measurable_const.indicator hs).comp measurable_neg
  have h4 : Measurable (fun g : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) g) :=
    measurable_const.indicator hs
  have hneg_ν : ∫⁻ g : ℝ, s.indicator 1 (-g) ∂gaussianReal 0 1 = gaussianReal 0 1 s := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
    calc ∫⁻ g : ℝ, s.indicator 1 (-g) ∂gaussianReal 0 1
        = ∫⁻ g : ℝ, s.indicator 1 g ∂((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by
          rw [lintegral_map h4 measurable_neg]
      _ = gaussianReal 0 1 s := by rw [hmap, lintegral_indicator_one hs]
  have hpos_ν : ∫⁻ g : ℝ, s.indicator 1 g ∂gaussianReal 0 1 = gaussianReal 0 1 s :=
    lintegral_indicator_one hs
  calc (1 / 2 : ℝ≥0∞) * (∫⁻ g : ℝ, s.indicator 1 ((-1 : ℝ) * |g|) ∂gaussianReal 0 1) +
        (1 / 2 : ℝ≥0∞) * (∫⁻ g : ℝ, s.indicator 1 ((1 : ℝ) * |g|) ∂gaussianReal 0 1)
      = (1 / 2 : ℝ≥0∞) *
          (∫⁻ g : ℝ, (s.indicator 1 (-|g|) + s.indicator 1 (|g|)) ∂gaussianReal 0 1) := by
        simp_rw [neg_one_mul, one_mul, ← mul_add, ← lintegral_add_left h1]
    _ = (1 / 2 : ℝ≥0∞) *
          (∫⁻ g : ℝ, (s.indicator 1 (-g) + s.indicator 1 g) ∂gaussianReal 0 1) := by
        simp_rw [hsymm]
    _ = (1 / 2 : ℝ≥0∞) * (gaussianReal 0 1 s + gaussianReal 0 1 s) := by
        rw [lintegral_add_left h3, hneg_ν, hpos_ν]
    _ = ((1 / 2 : ℝ≥0∞) * 2) * gaussianReal 0 1 s := by rw [← two_mul, mul_assoc]
    _ = gaussianReal 0 1 s := by
        rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Product version of `measurePreserving_rademacher_mul_abs_gaussian` on `ι → ℝ`. -/
theorem measurePreserving_pi_rademacher_mul_abs_gaussian (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ q.1 i * |q.2 i|)
      ((Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure).prod
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp_e := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ gaussianReal 0 1)).symm
  have hmp_pi := measurePreserving_pi
    (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 1))
    (fun _ : ι ↦ gaussianReal 0 1)
    (fun _ ↦ measurePreserving_rademacher_mul_abs_gaussian)
  convert hmp_pi.comp hmp_e using 1
  ext q i
  rfl

/-- Iterated Rademacher--Gaussian invariance: for any integrable `F : (ι → ℝ) → ℝ`,
`𝔼_ε 𝔼_g [F (ε_i |g_i|)_i] = 𝔼_g [F (g)]`. -/
theorem integral_rademacher_gaussian_mul_abs {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ ε, ∫ g, F (fun i ↦ ε i * |g i|) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      ∫ g, F g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μRad : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  let μGauss : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmp := measurePreserving_pi_rademacher_mul_abs_gaussian ι
  have hprod_int : Integrable (fun q : (ι → ℝ) × (ι → ℝ) ↦ F (fun i ↦ q.1 i * |q.2 i|))
      (μRad.prod μGauss) :=
    (hmp.integrable_comp hF.aestronglyMeasurable).mpr hF
  rw [← integral_prod _ hprod_int,
    ← integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF.aestronglyMeasurable),
    hmp.map_eq]

private lemma integrable_eval_pi_abs {ι : Type*} [Fintype ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable (fun x : ℝ ↦ |x|) ν) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ |x i|) (Measure.pi fun _ : ι ↦ ν) :=
  (measurePreserving_eval (fun _ : ι ↦ ν) i).integrable_comp_of_integrable
    (g := fun x : ℝ ↦ |x|) hν

private lemma integrable_norm_sum_pi {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ ↦ |x|) ν) (v : ι → E) :
    Integrable (fun x : ι → ℝ ↦ ‖∑ i : ι, x i • v i‖) (Measure.pi fun _ : ι ↦ ν) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ ‖∑ i : ι, x i • v i‖) := by fun_prop
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_eval_pi_abs hν i).mul_const ‖v i‖).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])

private lemma sqrt_pi_div_two_mul_integral_abs_gaussian :
    √(Real.pi / 2) * ∫ t : ℝ, |t| ∂gaussianReal 0 1 = 1 := by
  rw [show ∫ t : ℝ, |t| ∂gaussianReal 0 1 = √(2 / Real.pi) by
      simpa using TauCeti.Probability.integral_abs_gaussianReal 1,
    ← Real.sqrt_mul (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp, Real.sqrt_one]

/-- **Rademacher--Gaussian comparison for deterministic vector sums.** For any finite family
`(v_i)_{i \in \iota}` in a real normed space `E`,
`𝔼_ε ‖∑ i, ε_i v_i‖ ≤ √(π / 2) * 𝔼_g ‖∑ i, g_i v_i‖`. -/
theorem integral_norm_rademacher_sum_le_gaussian {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) :
    ∫ ε, ‖∑ i : ι, ε i • v i‖ ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) ≤
      √(Real.pi / 2) *
        ∫ g, ‖∑ i : ι, g i • v i‖ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μRad : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  let μGauss : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let c : ℝ := √(Real.pi / 2)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hmp := measurePreserving_pi_rademacher_mul_abs_gaussian ι
  have hG_int := integrable_norm_sum_pi (TauCeti.Probability.integrable_abs_gaussianReal 0 1) v
  have hprod_int : Integrable (fun q : (ι → ℝ) × (ι → ℝ) ↦ ‖∑ i : ι, (q.1 i * |q.2 i|) • v i‖)
      (μRad.prod μGauss) :=
    (hmp.integrable_comp hG_int.aestronglyMeasurable).mpr hG_int
  have hpt : ∀ ε : ι → ℝ, ‖∑ i : ι, ε i • v i‖ ≤
      c * ∫ g, ‖∑ i : ι, (ε i * |g i|) • v i‖ ∂μGauss := by
    intro ε
    obtain ⟨L, hL_norm, hL_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (∑ i : ι, ε i • v i)
    have hmean_abs : ∀ i : ι, ∫ g : ℝ, |g| ∂gaussianReal 0 1 =
        ∫ g : ι → ℝ, |g i| ∂μGauss := fun i ↦ by
      have hev := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
      have hmap := integral_map (μ := μGauss) hev.measurable.aemeasurable (f := fun x : ℝ ↦ |x|)
        continuous_abs.aestronglyMeasurable
      rw [hev.map_eq] at hmap
      exact hmap
    have hterm_int : ∀ i : ι, Integrable (fun g : ι → ℝ ↦ (ε i * |g i|) * L (v i)) μGauss :=
      fun i ↦ ((integrable_eval_pi_abs (TauCeti.Probability.integrable_abs_gaussianReal 0 1) i
        ).const_mul (ε i)).mul_const (L (v i))
    have hRHS_int : Integrable (fun g : ι → ℝ ↦ ‖∑ i : ι, (ε i * |g i|) • v i‖) μGauss := by
      have hcont : Continuous (fun g : ι → ℝ ↦ ‖∑ i : ι, (ε i * |g i|) • v i‖) := by fun_prop
      refine (integrable_finsetSum Finset.univ fun i _ ↦
          ((integrable_eval_pi_abs (TauCeti.Probability.integrable_abs_gaussianReal 0 1) i
            ).const_mul |ε i|).mul_const ‖v i‖).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_abs, mul_assoc])
    have hL_int : Integrable (fun g : ι → ℝ ↦ L (∑ i : ι, (ε i * |g i|) • v i)) μGauss := by
      have hfn : (fun g : ι → ℝ ↦ L (∑ i : ι, (ε i * |g i|) • v i)) =
          fun g ↦ ∑ i : ι, (ε i * |g i|) * L (v i) := by
        ext g; simp [map_sum, map_smul, smul_eq_mul]
      rw [hfn]
      exact integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
    have hL_sum : ∑ i : ι, ε i * L (v i) =
        c * ∫ g, L (∑ i : ι, (ε i * |g i|) • v i) ∂μGauss := by
      have h1 : ∑ i : ι, ε i * L (v i) =
          c * ∑ i : ι, ∫ g : ι → ℝ, (ε i * |g i|) * L (v i) ∂μGauss := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul := integral_const_mul (μ := μGauss) (ε i) (fun g : ι → ℝ ↦ |g i| * L (v i))
        have hmul2 := integral_mul_const (μ := μGauss) (L (v i)) (fun g : ι → ℝ ↦ |g i|)
        rw [show (fun g : ι → ℝ ↦ (ε i * |g i|) * L (v i)) =
            fun g ↦ ε i * (|g i| * L (v i)) by ext g; ring,
          hmul, hmul2, ← hmean_abs i]
        have hid := sqrt_pi_div_two_mul_integral_abs_gaussian
        calc ε i * L (v i) = (c * ∫ t : ℝ, |t| ∂gaussianReal 0 1) * (ε i * L (v i)) := by
              rw [hid, one_mul]
          _ = c * (ε i * ((∫ t : ℝ, |t| ∂gaussianReal 0 1) * L (v i))) := by ring
      rw [h1, ← integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      simp [map_sum, map_smul, smul_eq_mul]
    calc ‖∑ i : ι, ε i • v i‖
        = L (∑ i : ι, ε i • v i) := hL_eq.symm
      _ = ∑ i : ι, ε i * L (v i) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = c * ∫ g, L (∑ i : ι, (ε i * |g i|) • v i) ∂μGauss := hL_sum
      _ ≤ c * ∫ g, ‖∑ i : ι, (ε i * |g i|) • v i‖ ∂μGauss := by
          refine mul_le_mul_of_nonneg_left (integral_mono hL_int hRHS_int fun g ↦ ?_) hc_nonneg
          exact (le_abs_self _).trans ((L.le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hL_norm))
  calc ∫ ε, ‖∑ i : ι, ε i • v i‖ ∂μRad
      ≤ ∫ ε, c * ∫ g, ‖∑ i : ι, (ε i * |g i|) • v i‖ ∂μGauss ∂μRad :=
        integral_mono (integrable_norm_sum_pi (TauCeti.Probability.integrable_rademacherMeasure
            (fun x : ℝ ↦ |x|)) v)
          (hprod_int.integral_prod_left.const_mul c) hpt
    _ = c * ∫ ε, ∫ g, ‖∑ i : ι, (ε i * |g i|) • v i‖ ∂μGauss ∂μRad :=
        integral_const_mul _ _
    _ = c * ∫ g, ‖∑ i : ι, g i • v i‖ ∂μGauss := by
        rw [integral_rademacher_gaussian_mul_abs hG_int]

/-- Finite sign-cube expectation form of `integral_norm_rademacher_sum_le_gaussian`. -/
theorem expect_norm_rademacher_sum_le_gaussian {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) :
    let _ := Classical.decEq ι
    𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • v i‖ ≤
      √(Real.pi / 2) *
        ∫ g, ‖∑ i : ι, g i • v i‖ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  intro _
  rw [← integral_pi_rademacherMeasure_eq_expect (κ := ι) (fun ε ↦ ‖∑ i : ι, ε i • v i‖)]
  exact integral_norm_rademacher_sum_le_gaussian v

end DeterministicComparison

/-! ### 2. Symmetrization and Vershynin Lemma 6.7.4 -/

section SymmetrizationComparison

private def vecCoordSwap {ι E : Type*} (ε : ι → ℤˣ) (p : (ι → E) × (ι → E)) :
    (ι → E) × (ι → E) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_vecCoordSwap {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (ε : ι → ℤˣ) :
    MeasurePreserving (vecCoordSwap ε) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow E E ι
  let f (i : ι) : E × E → E × E := if ε i = 1 then id else Prod.swap
  have hmp_f : ∀ i : ι, MeasurePreserving (f i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) :=
    fun i ↦ by
      by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have hmp2 := measurePreserving_arrowProdEquivProdArrow E E ι ν ν
  rw [← show (e1 ∘ (fun (z : ι → E × E) i ↦ f i (z i)) ∘ e1.symm) = vecCoordSwap ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, vecCoordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact hmp2.comp ((measurePreserving_pi _ _ hmp_f).comp hmp2.symm)

private lemma integrable_prod_smul {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ ↦ |x|) ν) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → Ω → E} (hint : ∀ i, Integrable (X i) μ) :
    Integrable (fun p : Ω × (ι → ℝ) ↦ ‖∑ i : ι, p.2 i • X i p.1‖)
      (μ.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let μPi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ ν
  have haesm_sum : AEStronglyMeasurable (∑ i : ι, fun p : Ω × (ι → ℝ) ↦ p.2 i • X i p.1)
      (μ.prod μPi) :=
    Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).aestronglyMeasurable.smul
        ((hint i).comp_fst μPi).aestronglyMeasurable
  have haesm : AEStronglyMeasurable
      (fun p : Ω × (ι → ℝ) ↦ ‖∑ i : ι, p.2 i • X i p.1‖) (μ.prod μPi) :=
    (haesm_sum.congr (ae_of_all _ fun p ↦ by simp only [Finset.sum_apply])).norm
  have hdom : Integrable (fun p : Ω × (ι → ℝ) ↦ ∑ i : ι, ‖X i p.1‖ * |p.2 i|)
      (μ.prod μPi) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (hint i).norm.mul_prod (integrable_eval_pi_abs hν i)
  refine hdom.mono' haesm (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_comm])

/-- **Symmetrization inequality (Rademacher integral form).** For independent centered integrable
random vectors `X_i` in a separable Banach space `E`,
`𝔼 ‖∑ i, X_i‖ ≤ 2 * 𝔼_{ω, ε} ‖∑ i, ε_i X_i(ω)‖`. -/
theorem integral_norm_sum_le_two_integral_rademacher {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (hindep : iIndepFun X μ) (hint : ∀ i, Integrable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ ≤
      2 * ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖
        ∂(μ.prod (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)) := by
  classical
  have hι_count : Countable ι := Finite.to_countable
  let μRad : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  have hX_sum_int : Integrable (fun ω ↦ ‖∑ i : ι, X i ω‖) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint i).norm
  have hdiff_int : Integrable (fun p : Ω × Ω ↦ ‖∑ i : ι, (X i p.1 - X i p.2)‖) (μ.prod μ) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((hint i).comp_fst μ).sub ((hint i).comp_snd μ)).norm
  have hdesym : ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ ≤
      ∫ p : Ω × Ω, ‖∑ i : ι, (X i p.1 - X i p.2)‖ ∂(μ.prod μ) := by
    refine (integral_mono_ae hX_sum_int hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod _ hdiff_int).symm
    filter_upwards [hdiff_int.prod_right_ae] with ω₁ hω₁_int
    have hmean_eq : ∑ i : ι, X i ω₁ = ∫ ω₂, ∑ i : ι, (X i ω₁ - X i ω₂) ∂μ := by
      rw [integral_finsetSum Finset.univ (f := fun i ω₂ ↦ X i ω₁ - X i ω₂)
        fun i _ ↦ (integrable_const (X i ω₁)).sub (hint i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub := integral_sub (integrable_const (X i ω₁)) (hint i)
      simp only [integral_const, probReal_univ, one_smul, hmean i, sub_zero] at hsub
      exact hsub.symm
    rw [hmean_eq]
    exact norm_integral_le_integral_norm _
  let ν : ι → Measure E := fun i ↦ μ.map (X i)
  have hν_prob : ∀ i : ι, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hint i).aemeasurable).mpr inferInstance
  have hpi_map : μ.map (fun ω i ↦ X i ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hint i).aemeasurable)).mp hindep
  have hprod_aemeas : AEMeasurable (fun ω i ↦ X i ω) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ (hint i).aemeasurable
  have hprod_map : (μ.prod μ).map (Prod.map (fun ω i ↦ X i ω) (fun ω i ↦ X i ω)) =
      (Measure.pi ν).prod (Measure.pi ν) := by
    rw [← Measure.map_prod_map_of_aemeasurable μ μ hprod_aemeas hprod_aemeas, hpi_map]
  have hcont_diff : Continuous (fun u : (ι → E) × (ι → E) ↦ ‖∑ i : ι, (u.1 i - u.2 i)‖) := by
    fun_prop
  have hmeas_diff : AEStronglyMeasurable
      (fun u : (ι → E) × (ι → E) ↦ ‖∑ i : ι, (u.1 i - u.2 i)‖)
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    hcont_diff.measurable.aestronglyMeasurable
  have hsign_eq : ∀ ε : ι → ℤˣ,
      ∫ p : Ω × Ω, ‖∑ i : ι, (X i p.1 - X i p.2)‖ ∂(μ.prod μ) =
        ∫ p : Ω × Ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (X i p.1 - X i p.2)‖ ∂(μ.prod μ) := by
    intro ε
    have hcont_sgn : Continuous (fun u : (ι → E) × (ι → E) ↦
        ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (u.1 i - u.2 i)‖) := by fun_prop
    have hmp_swap := measurePreserving_vecCoordSwap ν ε
    have hcoord_id : ∀ u : (ι → E) × (ι → E),
        ‖∑ i : ι, ((vecCoordSwap ε u).1 i - (vecCoordSwap ε u).2 i)‖ =
          ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (u.1 i - u.2 i)‖ := fun u ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [vecCoordSwap, h]
    calc ∫ p : Ω × Ω, ‖∑ i : ι, (X i p.1 - X i p.2)‖ ∂(μ.prod μ)
        = ∫ u : (ι → E) × (ι → E), ‖∑ i : ι, (u.1 i - u.2 i)‖
            ∂((μ.prod μ).map (Prod.map (fun ω i ↦ X i ω) (fun ω i ↦ X i ω))) := by
          rw [integral_map (hprod_aemeas.prodMap hprod_aemeas) (hprod_map ▸ hmeas_diff)]
          rfl
      _ = ∫ u : (ι → E) × (ι → E), ‖∑ i : ι, (u.1 i - u.2 i)‖
            ∂((Measure.pi ν).prod (Measure.pi ν)) := by rw [hprod_map]
      _ = ∫ u : (ι → E) × (ι → E), ‖∑ i : ι, (u.1 i - u.2 i)‖
            ∂(((Measure.pi ν).prod (Measure.pi ν)).map (vecCoordSwap ε)) := by
          rw [hmp_swap.map_eq]
      _ = ∫ u : (ι → E) × (ι → E),
            ‖∑ i : ι, ((vecCoordSwap ε u).1 i - (vecCoordSwap ε u).2 i)‖
            ∂((Measure.pi ν).prod (Measure.pi ν)) :=
          integral_map hmp_swap.measurable.aemeasurable (hmp_swap.map_eq.symm ▸ hmeas_diff)
      _ = ∫ u : (ι → E) × (ι → E), ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (u.1 i - u.2 i)‖
            ∂((Measure.pi ν).prod (Measure.pi ν)) := by simp_rw [hcoord_id]
      _ = ∫ p : Ω × Ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (X i p.1 - X i p.2)‖ ∂(μ.prod μ) := by
          rw [← hprod_map, integral_map (hprod_aemeas.prodMap hprod_aemeas)
            (hprod_map ▸ hcont_sgn.measurable.aestronglyMeasurable)]
          rfl
  have hsingle_int : ∀ ε : ι → ℤˣ,
      Integrable (fun ω ↦ ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖) μ := fun ε ↦
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint i).smul ((ε i : ℤ) : ℝ)).norm
  have hfixed_le : ∀ ε : ι → ℤˣ,
      ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ ≤
        2 * ∫ ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖ ∂μ := fun ε ↦ by
    have htri : ∀ p : Ω × Ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (X i p.1 - X i p.2)‖ ≤
        ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.1‖ + ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.2‖ := fun p ↦ by
      rw [show (∑ i : ι, ((ε i : ℤ) : ℝ) • (X i p.1 - X i p.2)) =
          (∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.1) - (∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.2) by
        simp_rw [smul_sub, Finset.sum_sub_distrib]]
      exact norm_sub_le _ _
    have hdiff_sgn_int : Integrable (fun p : Ω × Ω ↦
        ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (X i p.1 - X i p.2)‖) (μ.prod μ) :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        (((hint i).comp_fst μ).sub ((hint i).comp_snd μ)).smul ((ε i : ℤ) : ℝ)).norm
    have hi1 : Integrable (fun p : Ω × Ω ↦ ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.1‖) (μ.prod μ) :=
      (hsingle_int ε).comp_fst μ
    have hi2 : Integrable (fun p : Ω × Ω ↦ ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.2‖) (μ.prod μ) :=
      (hsingle_int ε).comp_snd μ
    calc ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ
        ≤ ∫ p : Ω × Ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (X i p.1 - X i p.2)‖ ∂(μ.prod μ) :=
          hdesym.trans_eq (hsign_eq ε)
      _ ≤ ∫ p : Ω × Ω, (‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.1‖ +
            ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i p.2‖) ∂(μ.prod μ) :=
          integral_mono hdiff_sgn_int (hi1.add hi2) htri
      _ = 2 * ∫ ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖ ∂μ := by
          rw [integral_add hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]
          simp [integral_const, probReal_univ]; ring
  have havg : ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ ≤
      2 * 𝔼 ε : ι → ℤˣ, ∫ ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖ ∂μ := by
    rw [Finset.mul_expect]
    exact Finset.le_expect Finset.univ_nonempty fun ε _ ↦ hfixed_le ε
  have hexp_comm : (𝔼 ε : ι → ℤˣ, ∫ ω, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖ ∂μ) =
      ∫ ω, (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖) ∂μ := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    rw [← integral_finsetSum Finset.univ fun ε _ ↦ hsingle_int ε, ← integral_div]
  have hprod_rad_int := integrable_prod_smul
    (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ |x|)) hint
  have hrad_fubini :
      ∫ ω, (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖) ∂μ =
        ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μRad) := by
    rw [integral_prod _ hprod_rad_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simpa [μRad] using (integral_pi_rademacherMeasure_eq_expect (κ := ι)
      (fun ε ↦ ‖∑ i : ι, ε i • X i ω‖)).symm
  exact havg.trans_eq (by rw [hexp_comm, hrad_fubini])

/-- Finite sign-cube expectation form of `integral_norm_sum_le_two_integral_rademacher`. -/
theorem integral_norm_sum_le_two_expect_rademacher {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (hindep : iIndepFun X μ) (hint : ∀ i, Integrable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    let _ := Classical.decEq ι
    ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ ≤
      2 * ∫ ω, (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • X i ω‖) ∂μ := by
  intro _
  have hprod_rad_int := integrable_prod_smul
    (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ |x|)) hint
  refine (integral_norm_sum_le_two_integral_rademacher hindep hint hmean).trans_eq ?_
  rw [integral_prod _ hprod_rad_int]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact integral_pi_rademacherMeasure_eq_expect (κ := ι) (fun ε ↦ ‖∑ i : ι, ε i • X i ω‖)

private lemma two_mul_sqrt_pi_div_two_le_three : 2 * √(Real.pi / 2) ≤ 3 := by
  have hle : Real.pi / 2 ≤ (3 / 2 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
  have hsqrt : √(Real.pi / 2) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, hle⟩
  linarith

/-- **Vershynin Lemma 6.7.4 (Gaussian comparison for sums of independent centered random
vectors).** If `(X_i)_{i \in \iota}` are independent centered integrable random vectors in a
separable Banach space `E`, then
`𝔼 ‖∑ i, X_i‖ ≤ 3 * 𝔼_{ω, g} ‖∑ i, g_i X_i(ω)‖`. -/
theorem integral_norm_sum_le_three_gaussian {ι Ω E : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (hindep : iIndepFun X μ) (hint : ∀ i, Integrable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ ≤
      3 * ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖
        ∂(μ.prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) := by
  let μRad : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  let μGauss : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hprod_rad_int := integrable_prod_smul
    (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ |x|)) hint
  have hprod_gauss_int := integrable_prod_smul
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1) hint
  have hfib : ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μRad) ≤
      √(Real.pi / 2) * ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μGauss) := by
    rw [integral_prod _ hprod_rad_int, integral_prod _ hprod_gauss_int, ← integral_const_mul]
    refine integral_mono hprod_rad_int.integral_prod_left
      (hprod_gauss_int.integral_prod_left.const_mul _) fun ω ↦ ?_
    exact integral_norm_rademacher_sum_le_gaussian (fun i ↦ X i ω)
  have hnonneg : 0 ≤ ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μGauss) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  calc ∫ ω, ‖∑ i : ι, X i ω‖ ∂μ
      ≤ 2 * ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μRad) :=
        integral_norm_sum_le_two_integral_rademacher hindep hint hmean
    _ ≤ 2 * (√(Real.pi / 2) *
          ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μGauss)) :=
        mul_le_mul_of_nonneg_left hfib zero_le_two
    _ = (2 * √(Real.pi / 2)) *
          ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μGauss) := (mul_assoc _ _ _).symm
    _ ≤ 3 * ∫ p : Ω × (ι → ℝ), ‖∑ i : ι, p.2 i • X i p.1‖ ∂(μ.prod μGauss) :=
        mul_le_mul_of_nonneg_right two_mul_sqrt_pi_div_two_le_three hnonneg

end SymmetrizationComparison

/-! ### 3. Standard Gaussian Matrix Expectation Bound -/

section GaussianMatrixBound

/-- **Vershynin Theorem 7.3.1 (Standard Gaussian matrix expectation).** Under
`stdGaussianMatrix k n`, `𝔼 ‖G‖₂ ≤ √k + √n`. -/
theorem integral_l2_opNorm_stdGaussianMatrix_le (k n : ℕ) :
    ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(TauCeti.Probability.stdGaussianMatrix k n) ≤
      √(k : ℝ) + √(n : ℝ) := by
  have hgc := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, Matrix.trace_one,
    Fintype.card_fin] at hgc
  have h1k : ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.l2_opNorm_def] using
      (Matrix.l2_opNorm_one_le : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1)
  have h1n : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.l2_opNorm_def] using
      (Matrix.l2_opNorm_one_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1)
  have hbound :
      ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ * √(n : ℝ) +
        √(k : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
      √(k : ℝ) + √(n : ℝ) := by
    calc _ ≤ 1 * √(n : ℝ) + √(k : ℝ) * 1 := by gcongr
      _ = √(k : ℝ) + √(n : ℝ) := by ring
  exact hgc.trans hbound

/-- `Matrix.Norms.L2Operator` norm form of `integral_l2_opNorm_stdGaussianMatrix_le`. -/
theorem integral_matrix_l2_opNorm_stdGaussianMatrix_le (k n : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ∫ G, ‖G‖ ∂(TauCeti.Probability.stdGaussianMatrix k n) ≤ √(k : ℝ) + √(n : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.l2_opNorm_def] using integral_l2_opNorm_stdGaussianMatrix_le k n

end GaussianMatrixBound

/-! ### 4. Normalized Rademacher Matrix Expected Operator Norm -/

section RademacherMatrix

/-- Normalized `k × n` Rademacher matrix `(√k)⁻¹ • σ` associated to `σ : Fin k × Fin n → ℤˣ`. -/
def rademacherMatrix (k n : ℕ) (σ : Fin k × Fin n → ℤˣ) : Matrix (Fin k) (Fin n) ℝ :=
  (√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ ((σ (r, c) : ℤ) : ℝ)

/-- Definitional expansion of `rademacherMatrix`. -/
theorem rademacherMatrix_def (k n : ℕ) (σ : Fin k × Fin n → ℤˣ) :
    rademacherMatrix k n σ = (√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ ((σ (r, c) : ℤ) : ℝ) := rfl

/-- Entrywise evaluation of `rademacherMatrix`. -/
@[simp, grind =] theorem rademacherMatrix_apply (k n : ℕ) (σ : Fin k × Fin n → ℤˣ)
    (r : Fin k) (c : Fin n) :
    rademacherMatrix k n σ r c = (√(k : ℝ))⁻¹ * ((σ (r, c) : ℤ) : ℝ) := by
  simp [rademacherMatrix_def]

/-- A `0 × n` Rademacher matrix is the zero matrix. -/
@[simp] theorem rademacherMatrix_zero_left (n : ℕ) (σ : Fin 0 × Fin n → ℤˣ) :
    rademacherMatrix 0 n σ = 0 := by
  ext r c; exact Fin.elim0 r

/-- A `k × 0` Rademacher matrix is the zero matrix. -/
@[simp] theorem rademacherMatrix_zero_right (k : ℕ) (σ : Fin k × Fin 0 → ℤˣ) :
    rademacherMatrix k 0 σ = 0 := by
  ext r c; exact Fin.elim0 c

private lemma matrix_of_eq_sum_single (k n : ℕ) (x : Fin k × Fin n → ℝ) :
    Matrix.of (fun r c ↦ x (r, c)) = ∑ p : Fin k × Fin n, x p • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext r c
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type]
  simp [ite_and]

/-- Sharp `√(π / 2)` expected operator norm bound for normalized Rademacher matrices under
`k ≥ ρ * n` (`ρ > 0`). -/
theorem integral_l2_opNorm_rademacherMatrix_le_sqrt_pi_div_two {k n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hk : ρ * (n : ℝ) ≤ (k : ℝ)) :
    ∫ x, ‖((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : Fin k × Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
      √(Real.pi / 2) * (1 + ρ ^ (-(1 / 2 : ℝ))) := by
  have hrhs_nonneg : 0 ≤ √(Real.pi / 2) * (1 + ρ ^ (-(1 / 2 : ℝ))) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    have hz : ∀ x : Fin 0 × Fin n → ℝ,
        ‖((√((0 : ℕ) : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖ =
          0 := fun x ↦ by
      rw [show (((√((0 : ℕ) : ℝ))⁻¹ •
            Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap) = 0 by
        ext v i; exact Fin.elim0 i, norm_zero]
    simp_rw [hz, integral_zero]
    exact hrhs_nonneg
  by_cases hn0 : n = 0
  · subst hn0
    have hz : ∀ x : Fin k × Fin 0 → ℝ,
        ‖((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖ =
          0 := fun x ↦ by
      rw [show (((√(k : ℝ))⁻¹ •
            Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap) = 0 by
        ext v i; simp [Subsingleton.elim v 0], norm_zero]
    simp_rw [hz, integral_zero]
    exact hrhs_nonneg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  let φ : Matrix (Fin k) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let v : Fin k × Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    fun p ↦ (√(k : ℝ))⁻¹ • φ (Matrix.single p.1 p.2 (1 : ℝ))
  have hsum_eq : ∀ x : Fin k × Fin n → ℝ,
      ((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap =
        ∑ p : Fin k × Fin n, x p • v p := fun x ↦ by
    change φ ((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)) = ∑ p : Fin k × Fin n, x p • v p
    rw [map_smul, matrix_of_eq_sum_single k n x, map_sum]
    simp_rw [map_smul, Finset.smul_sum, smul_comm (√(k : ℝ))⁻¹, v]
  have hcomp := integral_norm_rademacher_sum_le_gaussian v
  have hg_eq : ∀ g : Fin k × Fin n → ℝ,
      ‖∑ p : Fin k × Fin n, g p • v p‖ =
        (√(k : ℝ))⁻¹ * ‖(Matrix.of fun r c ↦ g (r, c)).toEuclideanLin.toContinuousLinearMap‖ :=
    fun g ↦ by
      rw [← hsum_eq g]
      change ‖φ ((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ g (r, c))‖ = _
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rfl
  simp_rw [hg_eq, integral_const_mul] at hcomp
  have hmpG := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix k n
  have hcontG : Continuous
      (fun G : Matrix (Fin k) (Fin n) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖) :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)
  have hG_int : ∫ g : Fin k × Fin n → ℝ,
        ‖(Matrix.of fun r c ↦ g (r, c)).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : Fin k × Fin n ↦ gaussianReal 0 1) =
      ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
        ∂(TauCeti.Probability.stdGaussianMatrix k n) := by
    have hmap := integral_map
      (μ := Measure.pi fun _ : Fin k × Fin n ↦ gaussianReal 0 1)
      (f := fun G : Matrix (Fin k) (Fin n) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖)
      hmpG.measurable.aemeasurable hcontG.measurable.aestronglyMeasurable
    rw [hmpG.map_eq] at hmap
    exact hmap.symm
  rw [hG_int] at hcomp
  have hstd := integral_l2_opNorm_stdGaussianMatrix_le k n
  have hratio : (√(k : ℝ))⁻¹ * (√(k : ℝ) + √(n : ℝ)) ≤ 1 + ρ ^ (-(1 / 2 : ℝ)) := by
    have hsqrt_k : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hdiv : (n : ℝ) / (k : ℝ) ≤ ρ⁻¹ := by
      rw [div_le_iff₀ hk_pos]
      calc (n : ℝ) = ρ⁻¹ * (ρ * (n : ℝ)) := by field_simp
        _ ≤ ρ⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hρ.le)
    have hsqrt_div : √(n : ℝ) / √(k : ℝ) ≤ ρ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_div (Nat.cast_nonneg n), Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hdiv
    calc (√(k : ℝ))⁻¹ * (√(k : ℝ) + √(n : ℝ))
        = (√(k : ℝ))⁻¹ * √(k : ℝ) + √(n : ℝ) / √(k : ℝ) := by ring
      _ = 1 + √(n : ℝ) / √(k : ℝ) := by rw [inv_mul_cancel₀ hsqrt_k]
      _ ≤ 1 + ρ ^ (-(1 / 2 : ℝ)) := by gcongr
  have h1 : √(Real.pi / 2) * ((√(k : ℝ))⁻¹ *
        ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
          ∂(TauCeti.Probability.stdGaussianMatrix k n)) ≤
      √(Real.pi / 2) * ((√(k : ℝ))⁻¹ * (√(k : ℝ) + √(n : ℝ))) := by
    gcongr
  simp_rw [hsum_eq, hg_eq, integral_const_mul]
  exact hcomp.trans (h1.trans (mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)))

/-- Expected Euclidean operator norm bound for normalized Rademacher matrices under
`k ≥ ρ * n` (`ρ > 0`): `𝔼 ‖(√k)⁻¹ • R‖₂ ≤ 3 (1 + ρ⁻¹/²)`. -/
theorem integral_l2_opNorm_rademacherMatrix_le {k n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hk : ρ * (n : ℝ) ≤ (k : ℝ)) :
    ∫ x, ‖((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : Fin k × Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
      3 * (1 + ρ ^ (-(1 / 2 : ℝ))) := by
  have hc : √(Real.pi / 2) ≤ 3 := by
    linarith [two_mul_sqrt_pi_div_two_le_three, Real.sqrt_nonneg (Real.pi / 2)]
  have hpos : 0 ≤ 1 + ρ ^ (-(1 / 2 : ℝ)) := by positivity
  exact (integral_l2_opNorm_rademacherMatrix_le_sqrt_pi_div_two hρ hk).trans
    (mul_le_mul_of_nonneg_right hc hpos)

/-- Uniform sign-cube expectation bound for `rademacherMatrix`:
`𝔼 σ, ‖(rademacherMatrix k n σ).toEuclideanLin.toContinuousLinearMap‖ ≤ 3 (1 + ρ⁻¹/²)`. -/
theorem expect_l2_opNorm_rademacherMatrix_le {k n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hk : ρ * (n : ℝ) ≤ (k : ℝ)) :
    𝔼 σ : Fin k × Fin n → ℤˣ, ‖(rademacherMatrix k n σ).toEuclideanLin.toContinuousLinearMap‖ ≤
      3 * (1 + ρ ^ (-(1 / 2 : ℝ))) := by
  have hbridge := integral_pi_rademacherMeasure_eq_expect (κ := Fin k × Fin n)
    (fun x ↦ ‖((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖)
  dsimp only at hbridge
  rw [Subsingleton.elim (Classical.decEq (Fin k × Fin n)) inferInstance] at hbridge
  calc 𝔼 σ : Fin k × Fin n → ℤˣ, ‖(rademacherMatrix k n σ).toEuclideanLin.toContinuousLinearMap‖
      = ∫ x, ‖((√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖
          ∂(Measure.pi fun _ : Fin k × Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
        rw [hbridge]; rfl
    _ ≤ 3 * (1 + ρ ^ (-(1 / 2 : ℝ))) := integral_l2_opNorm_rademacherMatrix_le hρ hk

/-- `Matrix.Norms.L2Operator` norm form of `expect_l2_opNorm_rademacherMatrix_le`. -/
theorem expect_norm_rademacherMatrix_le {k n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hk : ρ * (n : ℝ) ≤ (k : ℝ)) :
    open scoped Matrix.Norms.L2Operator in
    𝔼 σ : Fin k × Fin n → ℤˣ, ‖rademacherMatrix k n σ‖ ≤
      3 * (1 + ρ ^ (-(1 / 2 : ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.l2_opNorm_def] using expect_l2_opNorm_rademacherMatrix_le hρ hk

/-- `Matrix.Norms.L2Operator` norm form of `integral_l2_opNorm_rademacherMatrix_le`. -/
theorem integral_norm_rademacherMatrix_le {k n : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hk : ρ * (n : ℝ) ≤ (k : ℝ)) :
    open scoped Matrix.Norms.L2Operator in
    ∫ x, ‖(√(k : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)‖
        ∂(Measure.pi fun _ : Fin k × Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
      3 * (1 + ρ ^ (-(1 / 2 : ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.l2_opNorm_def] using integral_l2_opNorm_rademacherMatrix_le hρ hk

end RademacherMatrix

/-! ### 5. Non-Vacuity, Sharpness, and Boundary Witnesses -/

section Witnesses

/-- **Sharpness witness (`Fin 1`).** At `ι = Fin 1`, `E = ℝ`, and `v 0 = 1`, the
Rademacher--Gaussian comparison inequality `integral_norm_rademacher_sum_le_gaussian` holds with
exact equality `1 = 1`. -/
theorem integral_norm_rademacher_sum_fin_one_sharp :
    ∫ ε, ‖∑ i : Fin 1, ε i • (1 : ℝ)‖
        ∂(Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) = 1 ∧
      √(Real.pi / 2) * ∫ g, ‖∑ i : Fin 1, g i • (1 : ℝ)‖
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = 1 := by
  have hev_r := measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) 0
  have hev_g := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have h1 : ∫ ε, ‖∑ i : Fin 1, ε i • (1 : ℝ)‖
        ∂(Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) = 1 := by
    have hmap := integral_map
      (μ := Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure)
      hev_r.measurable.aemeasurable (f := fun x : ℝ ↦ |x|)
      continuous_abs.measurable.aestronglyMeasurable
    rw [hev_r.map_eq] at hmap
    calc ∫ ε : Fin 1 → ℝ, ‖∑ i : Fin 1, ε i • (1 : ℝ)‖
          ∂(Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure)
        = ∫ ε : Fin 1 → ℝ, |ε 0|
            ∂(Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) := by
          simp [Real.norm_eq_abs]
      _ = ∫ t : ℝ, |t| ∂TauCeti.Probability.rademacherMeasure := hmap.symm
      _ = 1 := by rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have h2 : √(Real.pi / 2) * ∫ g, ‖∑ i : Fin 1, g i • (1 : ℝ)‖
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = 1 := by
    have hmap := integral_map
      (μ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
      hev_g.measurable.aemeasurable (f := fun x : ℝ ↦ |x|)
      continuous_abs.measurable.aestronglyMeasurable
    rw [hev_g.map_eq] at hmap
    calc √(Real.pi / 2) * ∫ g : Fin 1 → ℝ, ‖∑ i : Fin 1, g i • (1 : ℝ)‖
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
        = √(Real.pi / 2) * ∫ g : Fin 1 → ℝ, |g 0|
            ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) := by
          simp [Real.norm_eq_abs]
      _ = √(Real.pi / 2) * ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by rw [← hmap]
      _ = 1 := sqrt_pi_div_two_mul_integral_abs_gaussian
  exact ⟨h1, h2⟩

/-- **Non-vacuity witness for Vershynin Lemma 6.7.4.** On `(Fin 1 → ℝ, μ_rad)` with coordinate
projection `X i ω = ω i`, `X` satisfies all hypotheses of `integral_norm_sum_le_three_gaussian`,
with `𝔼 |X| = 1 < 3 √(2 / π) = 3 𝔼 |g X|`. -/
theorem exists_rademacher_symmetrization_nonvacuity_witness :
    let μ := Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure
    let X : Fin 1 → (Fin 1 → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun X μ ∧ (∀ i, Integrable (X i) μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      ∫ ω, ‖∑ i : Fin 1, X i ω‖ ∂μ = 1 ∧
      3 * ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖∑ i : Fin 1, p.2 i • X i p.1‖
          ∂(μ.prod (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) = 3 * √(2 / Real.pi) ∧
      (1 : ℝ) < 3 * √(2 / Real.pi) := by
  let μ := Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure
  let μG : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
  let X : Fin 1 → (Fin 1 → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure)
      fun _ ↦ aemeasurable_id
  have hint : ∀ i, Integrable (X i) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure)
      i).integrable_comp_of_integrable (g := id)
      (TauCeti.Probability.integrable_rademacherMeasure id)
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    have hev := measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) i
    have hmap := integral_map (μ := μ) hev.measurable.aemeasurable (f := id)
      measurable_id.aestronglyMeasurable
    rw [hev.map_eq] at hmap
    simp only [id_eq] at hmap
    rw [TauCeti.Probability.integral_id_rademacherMeasure] at hmap
    exact hmap.symm
  have hev_r := measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure) 0
  have hev_g := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hrad_abs : ∫ ω : Fin 1 → ℝ, |ω 0| ∂μ = 1 := by
    have hmap := integral_map (μ := μ) hev_r.measurable.aemeasurable (f := fun x : ℝ ↦ |x|)
      continuous_abs.measurable.aestronglyMeasurable
    rw [hev_r.map_eq] at hmap
    rw [← hmap, TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hlhs : ∫ ω, ‖∑ i : Fin 1, X i ω‖ ∂μ = 1 := by
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, X]
    exact hrad_abs
  have hrhs : 3 * ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖∑ i : Fin 1, p.2 i • X i p.1‖
        ∂(μ.prod μG) =
      3 * √(2 / Real.pi) := by
    have hmap_g : ∫ g : Fin 1 → ℝ, |g 0| ∂μG = √(2 / Real.pi) := by
      have h := integral_map (μ := μG) hev_g.measurable.aemeasurable (f := fun x : ℝ ↦ |x|)
        continuous_abs.measurable.aestronglyMeasurable
      rw [hev_g.map_eq] at h
      rw [← h]
      simpa using TauCeti.Probability.integral_abs_gaussianReal 1
    have hprod_int : Integrable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ |p.2 0 * p.1 0|)
        (μ.prod μG) := by
      have hmul : Integrable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ |p.1 0| * |p.2 0|)
          (μ.prod μG) :=
        (integrable_eval_pi_abs
          (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ |x|)) (0 : Fin 1)).mul_prod
          (integrable_eval_pi_abs (TauCeti.Probability.integrable_abs_gaussianReal 0 1) (0 : Fin 1))
      refine hmul.congr (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [abs_mul, mul_comm]
    have h1 : ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖∑ i : Fin 1, p.2 i • X i p.1‖ ∂(μ.prod μG) =
        ∫ ω, (∫ g : Fin 1 → ℝ, |g 0 * ω 0| ∂μG) ∂μ := by
      simp only [Fin.sum_univ_one, smul_eq_mul, Real.norm_eq_abs, X]
      exact integral_prod _ hprod_int
    rw [h1]
    have hinner : ∫ ω, (∫ g : Fin 1 → ℝ, |g 0 * ω 0| ∂μG) ∂μ = √(2 / Real.pi) := by
      calc ∫ ω, (∫ g : Fin 1 → ℝ, |g 0 * ω 0| ∂μG) ∂μ
          = ∫ ω, |ω 0| * √(2 / Real.pi) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            simp_rw [abs_mul, integral_mul_const, hmap_g, mul_comm]
        _ = (∫ ω, |ω 0| ∂μ) * √(2 / Real.pi) := integral_mul_const _ _
        _ = √(2 / Real.pi) := by rw [hrad_abs, one_mul]
    rw [hinner]
  have hlt : (1 : ℝ) < 3 * √(2 / Real.pi) := by
    have hpi : Real.pi < 18 := by linarith [Real.pi_lt_d2]
    have h1 : (1 : ℝ) < 9 * (2 / Real.pi) := by
      rw [mul_div_assoc', lt_div_iff₀ Real.pi_pos]; linarith
    have h2 : (1 : ℝ) < √(9 * (2 / Real.pi)) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have hsq9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hsq9] at h2
    exact h2
  exact ⟨hind, hint, hmean, hlhs, hrhs, hlt⟩

private lemma opNorm_fin_one_matrix (a : ℝ) :
    ‖(Matrix.of fun _ _ : Fin 1 ↦ a).toEuclideanLin.toContinuousLinearMap‖ = |a| := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ a) = Matrix.diagonal (fun _ : Fin 1 ↦ a) := by
    ext i j; fin_cases i; fin_cases j; simp
  open scoped Matrix.Norms.L2Operator in
  calc ‖(Matrix.of fun _ _ : Fin 1 ↦ a).toEuclideanLin.toContinuousLinearMap‖
      = ‖Matrix.diagonal (fun _ : Fin 1 ↦ a)‖ := by rw [hdiag, Matrix.l2_opNorm_def]; rfl
    _ = ‖(fun _ : Fin 1 ↦ a)‖ := Matrix.l2_opNorm_diagonal _
    _ = |a| := by simp [Pi.norm_def]

/-- **Non-vacuity witness (`1 × 1` Rademacher matrix).** For every `σ : Fin 1 × Fin 1 → ℤˣ`,
`‖rademacherMatrix 1 1 σ‖₂ = 1`, so its expectation and Rademacher integral both equal `1`,
strictly inside the bound `3 * (1 + 1⁻¹/²) = 6`. -/
theorem expect_l2_opNorm_rademacherMatrix_one_one :
    (∀ σ : Fin 1 × Fin 1 → ℤˣ,
        ‖(rademacherMatrix 1 1 σ).toEuclideanLin.toContinuousLinearMap‖ = 1) ∧
      𝔼 σ : Fin 1 × Fin 1 → ℤˣ,
        ‖(rademacherMatrix 1 1 σ).toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      ∫ x, ‖((√(1 : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖
          ∂(Measure.pi fun _ : Fin 1 × Fin 1 ↦ TauCeti.Probability.rademacherMeasure) = 1 ∧
      3 * (1 + (1 : ℝ) ^ (-(1 / 2 : ℝ))) = 6 := by
  have hpt : ∀ σ : Fin 1 × Fin 1 → ℤˣ,
      ‖(rademacherMatrix 1 1 σ).toEuclideanLin.toContinuousLinearMap‖ = 1 := fun σ ↦ by
    have hmat : rademacherMatrix 1 1 σ = Matrix.of fun _ _ : Fin 1 ↦ ((σ (0, 0) : ℤ) : ℝ) := by
      ext r c; fin_cases r; fin_cases c; simp
    rw [hmat, opNorm_fin_one_matrix]
    rcases Int.units_eq_one_or (σ (0, 0)) with h | h <;> simp [h]
  have hexp : 𝔼 σ : Fin 1 × Fin 1 → ℤˣ,
      ‖(rademacherMatrix 1 1 σ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    simp_rw [hpt]; simp
  have hint : ∫ x, ‖((√(1 : ℝ))⁻¹ •
        Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 ↦ TauCeti.Probability.rademacherMeasure) = 1 := by
    have hbridge := integral_pi_rademacherMeasure_eq_expect (κ := Fin 1 × Fin 1)
      (fun x ↦ ‖((√(1 : ℝ))⁻¹ • Matrix.of fun r c ↦ x (r, c)).toEuclideanLin.toContinuousLinearMap‖)
    dsimp only at hbridge
    rw [Subsingleton.elim (Classical.decEq (Fin 1 × Fin 1)) inferInstance] at hbridge
    rw [hbridge]
    simpa [rademacherMatrix_def] using hexp
  have hrhs : 3 * (1 + (1 : ℝ) ^ (-(1 / 2 : ℝ))) = 6 := by norm_num
  exact ⟨hpt, hexp, hint, hrhs⟩

/-- **Non-vacuity and non-constancy witness (`2 × 2` Rademacher matrices).** For `k = 2, n = 2`,
the normalized Hadamard sign matrix attains operator norm `1` while the all-ones sign matrix
attains `√2`, and the expectation lies strictly in `[1, 6]`. -/
theorem exists_rademacherMatrix_two_two_witness :
    ∃ σ_had σ_ones : Fin 2 × Fin 2 → ℤˣ,
      ‖(rademacherMatrix 2 2 σ_had).toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      ‖(rademacherMatrix 2 2 σ_ones).toEuclideanLin.toContinuousLinearMap‖ = √2 ∧
      (1 : ℝ) ≤ 𝔼 σ : Fin 2 × Fin 2 → ℤˣ,
        ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap‖ ∧
      𝔼 σ : Fin 2 × Fin 2 → ℤˣ,
        ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap‖ ≤
          3 * (1 + (1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let σ_had : Fin 2 × Fin 2 → ℤˣ := fun p ↦ if p = (1, 1) then -1 else 1
  let σ_ones : Fin 2 × Fin 2 → ℤˣ := fun _ ↦ 1
  have hsqrt2 : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h_had_sq : (rademacherMatrix 2 2 σ_had)ᵀ * (rademacherMatrix 2 2 σ_had) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ_had, Matrix.mul_apply, Fin.sum_univ_two, rademacherMatrix_apply, hsqrt2]
    norm_num
  have h_had_norm : ‖(rademacherMatrix 2 2 σ_had).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    open scoped Matrix.Norms.L2Operator in
    calc ‖(rademacherMatrix 2 2 σ_had).toEuclideanLin.toContinuousLinearMap‖
        = ‖rademacherMatrix 2 2 σ_had‖ := (Matrix.l2_opNorm_def _).symm
      _ = 1 := by
          have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (rademacherMatrix 2 2 σ_had)
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, h_had_sq, Matrix.l2_opNorm_one] at hsq
          have hn : 0 ≤ ‖rademacherMatrix 2 2 σ_had‖ := norm_nonneg _
          nlinarith
  have h_ones_norm :
      ‖(rademacherMatrix 2 2 σ_ones).toEuclideanLin.toContinuousLinearMap‖ = √2 := by
    let M := rademacherMatrix 2 2 σ_ones
    have hle : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ √2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
      have hsq : ‖M.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤ (√2 * ‖v‖) ^ 2 := by
        have hv : ‖M.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 = ((v 0 + v 1) ^ 2) := by
          change ‖M.toEuclideanLin v‖ ^ 2 = _
          rw [EuclideanSpace.norm_sq_eq]
          simp [M, σ_ones, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            rademacherMatrix_apply]
          ring_nf
          rw [inv_pow, Real.sq_sqrt (by norm_num)]
          ring
        have hcs : (v 0 + v 1) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
          nlinarith [sq_nonneg (v 0 - v 1)]
        have hv2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [hv, mul_pow, Real.sq_sqrt (by norm_num), hv2]
        exact hcs
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hge : √2 ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (√2)⁻¹)
      have hu : ‖u‖ = 1 := by
        have hu2 : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [u, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        exact (sq_eq_one_iff.mp hu2).resolve_right (by linarith [norm_nonneg u])
      have hMu_entry : ∀ i : Fin 2, (M.toEuclideanLin u) i = 1 := fun i ↦ by
        have hid : (M.toEuclideanLin u) i = 2 * ((√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹) := by
          simp [M, σ_ones, u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            rademacherMatrix_apply]
        rw [hid, hsqrt2]
        norm_num
      have hMu : ‖M.toEuclideanLin.toContinuousLinearMap u‖ = √2 := by
        have hsq : ‖M.toEuclideanLin.toContinuousLinearMap u‖ ^ 2 = 2 := by
          change ‖M.toEuclideanLin u‖ ^ 2 = 2
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hMu_entry 0, hMu_entry 1]
          norm_num
        have hn : 0 ≤ ‖M.toEuclideanLin.toContinuousLinearMap u‖ := norm_nonneg _
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hle_op := M.toEuclideanLin.toContinuousLinearMap.le_opNorm u
      rw [hu, mul_one, hMu] at hle_op
      exact hle_op
    exact le_antisymm hle hge
  have hge_one : (1 : ℝ) ≤ 𝔼 σ : Fin 2 × Fin 2 → ℤˣ,
      ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap‖ := by
    refine Finset.le_expect Finset.univ_nonempty fun σ _ ↦ ?_
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e0]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e0])
    have hnorm_ge : 1 ≤ ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap e0‖ := by
      have hsq : 1 ≤ ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap e0‖ ^ 2 := by
        change 1 ≤ ‖(rademacherMatrix 2 2 σ).toEuclideanLin e0‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h00 : ((σ (0, 0) : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (σ (0, 0)) with h | h <;> simp [h]
        have h10 : ((σ (1, 0) : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (σ (1, 0)) with h | h <;> simp [h]
        simp [e0, Matrix.toLpLin_apply, rademacherMatrix_apply, Real.norm_eq_abs, mul_pow, sq_abs,
          h00, h10]
        norm_num
      have hn : 0 ≤ ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap e0‖ :=
        norm_nonneg _
      nlinarith
    exact hnorm_ge.trans (by simpa [he0] using
      (rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap.le_opNorm e0)
  have hle_bound : 𝔼 σ : Fin 2 × Fin 2 → ℤˣ,
      ‖(rademacherMatrix 2 2 σ).toEuclideanLin.toContinuousLinearMap‖ ≤
        3 * (1 + (1 : ℝ) ^ (-(1 / 2 : ℝ))) :=
    expect_l2_opNorm_rademacherMatrix_le (k := 2) (n := 2) (ρ := 1) zero_lt_one (by norm_num)
  exact ⟨σ_had, σ_ones, h_had_norm, h_ones_norm, hge_one, hle_bound⟩

/-- **Boundary witness (`k = 0`).** Any `0 × n` Rademacher matrix has zero operator norm. -/
theorem l2_opNorm_rademacherMatrix_zero_left (n : ℕ) (σ : Fin 0 × Fin n → ℤˣ) :
    ‖(rademacherMatrix 0 n σ).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
  rw [rademacherMatrix_zero_left, map_zero, map_zero, norm_zero]

/-- **Boundary witness (`n = 0`).** Any `k × 0` Rademacher matrix has zero operator norm. -/
theorem l2_opNorm_rademacherMatrix_zero_right (k : ℕ) (σ : Fin k × Fin 0 → ℤˣ) :
    ‖(rademacherMatrix k 0 σ).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
  rw [rademacherMatrix_zero_right, map_zero, map_zero, norm_zero]

end Witnesses

end ProbabilityTheory
