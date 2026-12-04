module

public import PaperLib.Probability.Concentration.LindebergComparison.Interpolation
public import PaperLib.Probability.Concentration.LindebergComparison.Quintic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Covariance

/-!
# Quantitative Lindeberg Normal Comparison, Gaussian Interpolation, and Small-Summand CLTs

This module develops quantitative smooth-replacement comparison inequalities for sums of
independent bounded centered random variables and random vectors via the explicit $C^2$ quintic
Hermite step function `ProbabilityTheory.quinticStep` (from
`PaperLib.Probability.Concentration.LindebergComparison.Quintic`), re-exports multivariate
Gaussian covariance interpolation
`ProbabilityTheory.abs_integral_quinticProduct_multivariateGaussian_sub_le` (from
`PaperLib.Probability.Concentration.LindebergComparison.Interpolation`), and proves
triangular-array central limit corollaries for small independent summands.

## Main declarations

- **Scalar quantitative normal comparison**:
  - `ProbabilityTheory.abs_probReal_sum_le_sub_cdf_gaussianReal_le`: for independent centered
    bounded summands `|X i| ≤ j` with total variance `θ ∈ [1/2, 2]` and smoothing width
    `0 < η`, `|P.real {ω | ∑ i, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤
    60 * (j / η ^ 3 + η + |θ - 1|)`.
  - `ProbabilityTheory.abs_probReal_sum_le_sub_cdf_gaussianReal_le_rpow`: for `0 < j`,
    choosing `η = j ^ (1 / 4)` yields `|P.real {ω | ∑ i, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤
    120 * (j ^ (1 / 4) + |θ - 1|)`.
- **Multivariate product-bump Lindeberg replacement**:
  - `ProbabilityTheory.abs_integral_quinticProduct_sum_sub_gaussian_le`: replaces a sum of
    independent centered bounded random vectors `X i : Ω → Fin k → ℝ` (`|X i r| ≤ j`) by a
    matching-covariance centered multivariate Gaussian vector `Z` under the product test function
    `quinticProduct η t`.
- **Multivariate Gaussian covariance interpolation** (via `LindebergComparison.Interpolation`):
  - `ProbabilityTheory.abs_integral_quinticProduct_multivariateGaussian_sub_le`.
- **Triangular-array CLTs for small independent summands**:
  - `ProbabilityTheory.tendstoInDistribution_sum_of_abs_le_tendsto_zero`: scalar triangular-array
    CLT when `|X n i| ≤ η n → 0` and `∑ E[X n i ^ 2] → v`.
  - `ProbabilityTheory.tendstoInDistribution_sum_pi_of_abs_le_tendsto_zero`: vector triangular-array
    CLT on `Fin k → ℝ` with matching limit covariance `S`.
- **Non-vacuity witness**:
  - `ProbabilityTheory.exists_nontrivial_lindeberg_comparison_witness`: `[Nontrivial]` witness on
    `ℝ` and `Fin 2 → ℝ` exhibiting active hypotheses and strict bounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. General Lindeberg Telescoping and Gaussian Moment Helpers -/

section TelescopingHelpers

/-- Third absolute moment bound for a centered real Gaussian:
when `(v : ℝ) ≤ j ^ 2` (`0 ≤ j`), `∫ |x| ^ 3 ∂gaussianReal 0 v ≤ 2 * j * (v : ℝ)`. -/
private lemma integral_abs_cube_gaussianReal_le {v : ℝ≥0} {j : ℝ} (hj : 0 ≤ j)
    (hv : (v : ℝ) ≤ j ^ 2) :
    ∫ x, |x| ^ 3 ∂gaussianReal 0 v ≤ 2 * j * (v : ℝ) := by
  have hraw := integral_abs_sub_pow_gaussianReal 0 v 3
  simp only [sub_zero, Nat.cast_ofNat] at hraw
  rw [hraw]
  have hGamma : Gamma (((3 : ℝ) + 1) / 2) = 1 := by
    rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two]
  rw [hGamma, mul_one]
  have h2v_nn : 0 ≤ 2 * (v : ℝ) := by positivity
  have hsqrt : (2 * (v : ℝ)) ^ ((3 : ℝ) / 2) = (2 * (v : ℝ)) * √(2 * (v : ℝ)) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' h2v_nn (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hsqrt]
  have hpi : (2 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hsqrt_le : √(2 * (v : ℝ)) / √π ≤ j := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    calc √(2 * (v : ℝ))
        = √2 * √(v : ℝ) := Real.sqrt_mul zero_le_two _
      _ ≤ √π * √(j ^ 2) := mul_le_mul (Real.sqrt_le_sqrt hpi) (Real.sqrt_le_sqrt hv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = j * √π := by rw [Real.sqrt_sq hj, mul_comm]
  calc 2 * (v : ℝ) * √(2 * (v : ℝ)) / √π
      = 2 * (v : ℝ) * (√(2 * (v : ℝ)) / √π) := by ring
    _ ≤ 2 * (v : ℝ) * j :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 2 * j * (v : ℝ) := by ring

/-- Telescoping sum over hybrid product measures `Measure.pi (hybrid m)` on `Fin n → E`:
changing `n` independent coordinates one at a time from `μ` to `ν`. -/
private lemma integral_pi_sub_integral_pi_eq_sum {E : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] {n : ℕ} (μ ν : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ x, f (∑ i : Fin n, x i) ∂Measure.pi μ) - (∫ x, f (∑ i : Fin n, x i) ∂Measure.pi ν) =
      ∑ m : Fin n,
        let ρ : Fin n → Measure E := fun i ↦ if i.val < m.val then ν i else μ i
        ∫ x, ((∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
              (∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)) ∂Measure.pi ρ := by
  classical
  obtain ⟨C, hC⟩ := hf_bd
  let hybrid : ℕ → Fin n → Measure E := fun k i ↦ if i.val < k then ν i else μ i
  have hprob_hyb (k : ℕ) (i : Fin n) : IsProbabilityMeasure (hybrid k i) := by
    dsimp only [hybrid]; split_ifs <;> infer_instance
  let F : (Fin n → E) → ℝ := fun x ↦ f (∑ i : Fin n, x i)
  have hF_meas : Measurable F :=
    hf_meas.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hF_int (k : ℕ) : Integrable F (Measure.pi (hybrid k)) :=
    (integrable_const C).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ hC _)
  have h0 : Measure.pi (hybrid 0) = Measure.pi μ :=
    congrArg Measure.pi (funext fun i ↦ by simp [hybrid])
  have hn : Measure.pi (hybrid n) = Measure.pi ν :=
    congrArg Measure.pi (funext fun i ↦ by simp [hybrid, i.isLt])
  have htele :
      (∫ x, F x ∂Measure.pi (hybrid 0)) - (∫ x, F x ∂Measure.pi (hybrid n)) =
        ∑ m : Fin n,
          ((∫ x, F x ∂Measure.pi (hybrid m.val)) -
            (∫ x, F x ∂Measure.pi (hybrid (m.val + 1)))) := by
    have hsum := Fin.sum_univ_eq_sum_range
      (fun k ↦ (∫ x, F x ∂Measure.pi (hybrid k)) - (∫ x, F x ∂Measure.pi (hybrid (k + 1)))) n
    rw [hsum]
    have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range N,
        ((∫ x, F x ∂Measure.pi (hybrid k)) - (∫ x, F x ∂Measure.pi (hybrid (k + 1)))) =
        (∫ x, F x ∂Measure.pi (hybrid 0)) - (∫ x, F x ∂Measure.pi (hybrid N)) := by
      intro N; induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    exact (hrange n).symm
  rw [← h0, ← hn, htele]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let ρ : Fin n → Measure E := hybrid m.val
  have hρ_m : ρ m = μ m := by simp [ρ, hybrid]
  have hstep1 :
      ∫ x, F x ∂Measure.pi (hybrid m.val) =
        ∫ x, ∫ y, F (Function.update x m y) ∂μ m ∂Measure.pi ρ := by
    have h := TauCeti.integral_integral_update_pi ρ m (hF_int m.val)
    rw [hρ_m] at h
    exact h.symm
  have hstep2 :
      ∫ x, F x ∂Measure.pi (hybrid (m.val + 1)) =
        ∫ x, ∫ y, F (Function.update x m y) ∂ν m ∂Measure.pi ρ := by
    have hupd : hybrid (m.val + 1) = Function.update ρ m (ν m) := by
      funext i
      by_cases him : i = m
      · subst him; simp [hybrid]
      · rw [Function.update_of_ne him]
        dsimp only [ρ, hybrid]
        have hlt : i.val < m.val + 1 ↔ i.val < m.val := by
          have hne : i.val ≠ m.val := fun h ↦ him (Fin.ext h)
          omega
        simp only [hlt]
    have hmeas_upd : Measurable (fun p : (Fin n → E) × E ↦ Function.update p.1 m p.2) :=
      Measurable.of_eval fun i ↦ by
        by_cases hi : i = m
        · subst hi; simpa using measurable_snd
        · simp only [Function.update_of_ne hi]
          exact (measurable_pi_apply i).comp measurable_fst
    have hmap : Measure.map (fun p : (Fin n → E) × E ↦ Function.update p.1 m p.2)
        ((Measure.pi ρ).prod (ν m)) = Measure.pi (hybrid (m.val + 1)) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
      have hpre : (fun p : (Fin n → E) × E ↦ Function.update p.1 m p.2) ⁻¹'
          Set.univ.pi s =
          (Set.univ.pi (Function.update s m Set.univ)) ×ˢ (s m) := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro hx
          refine ⟨fun i ↦ ?_, by simpa using hx m⟩
          by_cases hi : i = m
          · subst hi; simp
          · simpa [Function.update_of_ne hi] using hx i
        · rintro ⟨hx, hy⟩ i
          by_cases hi : i = m
          · subst hi; simpa using hy
          · simpa [Function.update_of_ne hi] using hx i
      rw [hpre, Measure.prod_prod, Measure.pi_pi, hupd]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update ρ m (ν m) i (s i))
          (Finset.mem_univ m)]
      simp only [Function.update_self, measure_univ, one_mul, mul_comm (ν m (s m))]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne him]
    have hmp : MeasurePreserving (fun p : (Fin n → E) × E ↦ Function.update p.1 m p.2)
        ((Measure.pi ρ).prod (ν m)) (Measure.pi (hybrid (m.val + 1))) := ⟨hmeas_upd, hmap⟩
    have hint_prod : Integrable (fun p : (Fin n → E) × E ↦ F (Function.update p.1 m p.2))
        ((Measure.pi ρ).prod (ν m)) := hmp.integrable_comp_of_integrable (hF_int (m.val + 1))
    rw [← hmp.map_eq, integral_map hmeas_upd.aemeasurable
      (by rw [hmp.map_eq]; exact hF_meas.aestronglyMeasurable), integral_prod _ hint_prod]
  have hF_upd (x : Fin n → E) (y : E) :
      F (Function.update x m y) = f ((∑ i ∈ Finset.univ.erase m, x i) + y) := by
    dsimp only [F]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 y x
  simp_rw [hF_upd] at hstep1 hstep2
  have hmeas_p : Measurable (fun p : (Fin n → E) × E ↦
      f ((∑ i ∈ Finset.univ.erase m, p.1 i) + p.2)) :=
    hf_meas.comp ((Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  have hint1 : Integrable (fun x ↦ ∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m)
      (Measure.pi ρ) :=
    ((integrable_const C).mono' hmeas_p.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC _)).integral_prod_left
  have hint2 : Integrable (fun x ↦ ∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)
      (Measure.pi ρ) :=
    ((integrable_const C).mono' hmeas_p.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC _)).integral_prod_left
  rw [hstep1, hstep2, ← integral_sub hint1 hint2]

/-- Pushforward of `Measure.pi (fun i ↦ gaussianReal 0 (v i))` under summation `x ↦ ∑ i, x i` is
`gaussianReal 0 (∑ i, v i)`. -/
private lemma map_sum_pi_gaussianReal {n : ℕ} (v : Fin n → ℝ≥0) :
    (Measure.pi fun i : Fin n ↦ gaussianReal 0 (v i)).map (fun x ↦ ∑ i : Fin n, x i) =
      gaussianReal 0 (∑ i : Fin n, v i) := by
  induction n with
  | zero =>
    simp [gaussianReal_zero_var]
  | succ n ih =>
    have hmeas_sum : Measurable (fun x : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ gaussianReal 0 (v i)) 0).symm
    have hcomp : (fun x : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), x i) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm =
        fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ i : Fin n, p.2 i := by
      funext ⟨a, w⟩
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hmp.map_eq, Measure.map_map hmeas_sum hmp.measurable, hcomp]
    have hsucc : (fun j : Fin n ↦ gaussianReal 0 (v (Fin.succAbove 0 j))) =
        fun j : Fin n ↦ gaussianReal 0 (v j.succ) := funext fun j ↦ by simp
    rw [hsucc]
    have hconv : ((gaussianReal 0 (v 0)).prod
        (Measure.pi fun i : Fin n ↦ gaussianReal 0 (v i.succ))).map
          (fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ i : Fin n, p.2 i) =
        (gaussianReal 0 (v 0)) ∗
          ((Measure.pi fun i : Fin n ↦ gaussianReal 0 (v i.succ)).map
            (fun w : Fin n → ℝ ↦ ∑ i : Fin n, w i)) := by
      symm
      rw [Measure.conv, ← Measure.map_id (μ := gaussianReal 0 (v 0)),
        Measure.map_prod_map _ _ measurable_id
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i),
        Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
      rfl
    rw [hconv, ih (fun i ↦ v i.succ), gaussianReal_conv_gaussianReal, zero_add, Fin.sum_univ_succ]

/-- Pushforward of `Measure.pi (fun i ↦ multivariateGaussian 0 (S i))` under summation
`x ↦ ∑ i, x i` is `multivariateGaussian 0 (∑ i, S i)` when every `S i` is PSD. -/
private lemma map_sum_pi_multivariateGaussian {k n : ℕ} (S : Fin n → Matrix (Fin k) (Fin k) ℝ)
    (hS : ∀ i, (S i).PosSemidef) :
    (Measure.pi fun i : Fin n ↦ multivariateGaussian 0 (S i)).map (fun x ↦ ∑ i : Fin n, x i) =
      multivariateGaussian 0 (∑ i : Fin n, S i) := by
  induction n with
  | zero =>
    simp [multivariateGaussian_zero_right]
  | succ n ih =>
    have hmeas_sum : Measurable
        (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin (n + 1), x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ multivariateGaussian 0 (S i)) 0).symm
    have hcomp : (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin (n + 1), x i) ∘
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin k)) 0).symm =
        fun p : EuclideanSpace ℝ (Fin k) × (Fin n → EuclideanSpace ℝ (Fin k)) ↦
          p.1 + ∑ i : Fin n, p.2 i := by
      funext ⟨a, w⟩
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hmp.map_eq, Measure.map_map hmeas_sum hmp.measurable, hcomp]
    have hsucc : (fun j : Fin n ↦ multivariateGaussian 0 (S (Fin.succAbove 0 j))) =
        fun j : Fin n ↦ multivariateGaussian 0 (S j.succ) := funext fun j ↦ by simp
    rw [hsucc]
    have hconv : ((multivariateGaussian 0 (S 0)).prod
        (Measure.pi fun i : Fin n ↦ multivariateGaussian 0 (S i.succ))).map
          (fun p : EuclideanSpace ℝ (Fin k) × (Fin n → EuclideanSpace ℝ (Fin k)) ↦
            p.1 + ∑ i : Fin n, p.2 i) =
        (multivariateGaussian 0 (S 0)) ∗
          ((Measure.pi fun i : Fin n ↦ multivariateGaussian 0 (S i.succ)).map
            (fun w : Fin n → EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin n, w i)) := by
      symm
      rw [Measure.conv, ← Measure.map_id (μ := multivariateGaussian 0 (S 0)),
        Measure.map_prod_map _ _ measurable_id
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i),
        Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
      rfl
    have hS_sum : (∑ i : Fin n, S i.succ).PosSemidef := by
      refine Finset.sum_induction (fun i : Fin n ↦ S i.succ) (fun M ↦ M.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ hS i.succ
    rw [hconv, ih (fun i ↦ S i.succ) (fun i ↦ hS i.succ),
      multivariateGaussian_conv_multivariateGaussian 0 0 (hS 0) hS_sum, zero_add,
      Fin.sum_univ_succ]

end TelescopingHelpers

/-! ### 2. Scalar Quantitative Normal Comparison -/

section ScalarNormalComparison

/-- Elementary bound `|z| * gaussianPDFReal 0 1 z ≤ 1` for all `z : ℝ`. -/
private lemma abs_mul_gaussianPDFReal_zero_one_le_one (z : ℝ) :
    |z| * gaussianPDFReal 0 1 z ≤ 1 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : (1 : ℝ) ≤ √(2 * π) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have hinv : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : |z| * Real.exp (-(z ^ 2) / 2) ≤ 1 := by
    have h1 : |z| ≤ 1 + z ^ 2 / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    have h2 : 1 + z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (z ^ 2 / 2)
    have h3 : |z| ≤ Real.exp (z ^ 2 / 2) := h1.trans h2
    have hpos : 0 < Real.exp (z ^ 2 / 2) := Real.exp_pos _
    rw [neg_div, Real.exp_neg]
    exact (mul_inv_le_iff₀ hpos).mpr (by simpa using h3)
  calc |z| * ((√(2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2))
      = (√(2 * π))⁻¹ * (|z| * Real.exp (-(z ^ 2) / 2)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hinv hexp (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- Density bound `gaussianPDFReal 0 v x ≤ (√(v : ℝ))⁻¹` for `v ≠ 0`. -/
private lemma gaussianPDFReal_zero_le_inv_sqrt {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (√(v : ℝ))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hexp : Real.exp (-x ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity))
  have hsqrt : √(2 * π * (v : ℝ)) = √(2 * π) * √(v : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hpi : (1 : ℝ) ≤ √(2 * π) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hinv : (√(2 * π * (v : ℝ)))⁻¹ ≤ (√(v : ℝ))⁻¹ := by
    rw [hsqrt, mul_inv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hpi)
  calc (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ)))
      ≤ (√(v : ℝ))⁻¹ * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
    _ = (√(v : ℝ))⁻¹ := mul_one _

/-- Lipschitness of `cdf (gaussianReal 0 v)` when `1 / 2 ≤ (v : ℝ)`:
`|cdf (gaussianReal 0 v) a - cdf (gaussianReal 0 v) b| ≤ 2 * |a - b|`. -/
private lemma abs_cdf_gaussianReal_sub_le {v : ℝ≥0} (hv_lo : (1 / 2 : ℝ) ≤ v) (a b : ℝ) :
    |cdf (gaussianReal 0 v) a - cdf (gaussianReal 0 v) b| ≤ 2 * |a - b| := by
  have hv_ne : v ≠ 0 := by
    intro h; subst h; norm_num at hv_lo
  have hinv_le : (√(v : ℝ))⁻¹ ≤ 2 := by
    have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (by linarith)
    rw [inv_le_comm₀ hsqrt_pos two_pos]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (v : ℝ) := by linarith
    calc (2 : ℝ)⁻¹ = √((1 / 2 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]; norm_num
      _ ≤ √(v : ℝ) := Real.sqrt_le_sqrt hsq
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := cdf (gaussianReal 0 v))
    (fun z _ ↦ (hasDerivAt_cdf_gaussianReal 0 hv_ne z).differentiableAt)
    (fun z _ ↦ by
      rw [(hasDerivAt_cdf_gaussianReal 0 hv_ne z).deriv, Real.norm_eq_abs,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 v z)]
      exact (gaussianPDFReal_zero_le_inv_sqrt hv_ne z).trans hinv_le)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- Variance-sensitivity bound for the centered Gaussian CDF on `[1 / 2, 2]`:
`|cdf (gaussianReal 0 v) t - cdf (gaussianReal 0 1) t| ≤ |(v : ℝ) - 1|`. -/
private lemma abs_cdf_gaussianReal_sub_cdf_one_le {v : ℝ≥0} (hv_lo : (1 / 2 : ℝ) ≤ v)
    (hv_hi : (v : ℝ) ≤ 2) (t : ℝ) :
    |cdf (gaussianReal 0 v) t - cdf (gaussianReal 0 1) t| ≤ |(v : ℝ) - 1| := by
  have hv_ne : v ≠ 0 := by intro h; subst h; norm_num at hv_lo
  let h : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (t / √s)
  have hh_deriv (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
      HasDerivAt h (gaussianPDFReal 0 1 (t / √s) * (-t / (2 * s * √s))) s := by
    have hs_pos : 0 < s := by linarith [hs.1]
    have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
    have h1 : HasDerivAt (fun u : ℝ ↦ √u) (1 / (2 * √s)) s := by
      simpa using (hasDerivAt_id s).sqrt hs_pos.ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ t / √u) (-t / (2 * s * √s)) s := by
      have hdiv := (hasDerivAt_const s t).div h1 hsqrt_pos.ne'
      refine hdiv.congr_deriv ?_
      have hsq : √s ^ 2 = s := Real.sq_sqrt hs_pos.le
      rw [hsq]
      field_simp [hsqrt_pos.ne', hs_pos.ne']
      ring
    exact (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (t / √s)).comp s h2
  have hh_bound (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 2) : ‖deriv h s‖ ≤ 1 := by
    have hs_pos : 0 < s := by linarith [hs.1]
    have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
    rw [(hh_deriv s hs).deriv, Real.norm_eq_abs]
    have hrew : gaussianPDFReal 0 1 (t / √s) * (-t / (2 * s * √s)) =
        -(1 / (2 * s)) * ((t / √s) * gaussianPDFReal 0 1 (t / √s)) := by
      field_simp [hsqrt_pos.ne', hs_pos.ne']
    rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * s)), abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    have h1 : 1 / (2 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hs.1]
    have h2 : |t / √s| * gaussianPDFReal 0 1 (t / √s) ≤ 1 :=
      abs_mul_gaussianPDFReal_zero_one_le_one (t / √s)
    calc 1 / (2 * s) * (|t / √s| * gaussianPDFReal 0 1 (t / √s))
        ≤ 1 * 1 := mul_le_mul h1 h2
            (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _)) zero_le_one
      _ = 1 := one_mul 1
  have hmvt := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hh_deriv s hs).differentiableAt) hh_bound
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by norm_num) ⟨hv_lo, hv_hi⟩
  rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, sub_zero]
  have h1 : h 1 = cdf (gaussianReal 0 1) t := by simp [h]
  simpa [h, h1, Real.norm_eq_abs, one_mul] using hmvt

/-- Smooth Lindeberg comparison for a scalar sum of independent centered bounded variables
against a centered Gaussian of matching total variance under `quinticStepScaled η u`. -/
private lemma abs_integral_quinticStepScaled_sum_sub_gaussian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {j η : ℝ}
    (hj : 0 ≤ j) (hη : 0 < η)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hmean : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ j) (u : ℝ) :
    |(∫ ω, quinticStepScaled η u (∑ i : Fin n, X i ω) ∂P) -
        (∫ x, quinticStepScaled η u x ∂gaussianReal 0
          (∑ i : Fin n, ⟨∫ ω, X i ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩))| ≤
      30 * j * η⁻¹ ^ 3 * ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P := by
  let μ : Fin n → Measure ℝ := fun i ↦ P.map (X i)
  let v : Fin n → ℝ≥0 := fun i ↦ ⟨∫ ω, X i ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩
  let ν : Fin n → Measure ℝ := fun i ↦ gaussianReal 0 (v i)
  have hpi_eq : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hmeas i).aemeasurable)).mp hindep
  have hmeas_q : Measurable (quinticStepScaled η u) :=
    (contDiff_quinticStepScaled η u).continuous.measurable
  have hX_int : ∫ ω, quinticStepScaled η u (∑ i : Fin n, X i ω) ∂P =
      ∫ x, quinticStepScaled η u (∑ i : Fin n, x i) ∂Measure.pi μ := by
    rw [← hpi_eq]
    exact (integral_map (Measurable.of_eval hmeas).aemeasurable
      (hmeas_q.comp (Finset.measurable_sum _ fun i _ ↦
        measurable_pi_apply i)).aestronglyMeasurable).symm
  have hG_int : ∫ x, quinticStepScaled η u x ∂gaussianReal 0 (∑ i : Fin n, v i) =
      ∫ x, quinticStepScaled η u (∑ i : Fin n, x i) ∂Measure.pi ν := by
    rw [← map_sum_pi_gaussianReal v,
      integral_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable
        hmeas_q.aestronglyMeasurable]
  rw [hX_int, hG_int, integral_pi_sub_integral_pi_eq_sum μ ν hmeas_q
    ⟨1, fun x ↦ by
      rw [abs_of_nonneg (quinticStepScaled_nonneg _ _ _)]; exact quinticStepScaled_le_one _ _ _⟩]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let ρ : Fin n → Measure ℝ := fun i ↦ if i.val < m.val then ν i else μ i
  have hprob_ρ (i : Fin n) : IsProbabilityMeasure (ρ i) := by
    dsimp only [ρ]; split_ifs <;> infer_instance
  have hμ_bd : ∀ᵐ y ∂μ m, |y| ≤ j := (ae_map_iff (hmeas m).aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)).mpr (hbd m)
  have hμ_int1 : Integrable (fun y : ℝ ↦ y) (μ m) :=
    (integrable_const j).mono' measurable_id.aestronglyMeasurable hμ_bd
  have hμ_int2 : Integrable (fun y : ℝ ↦ y ^ 2) (μ m) :=
    (integrable_const (j ^ 2)).mono' (by fun_prop) (hμ_bd.mono fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
  have hμ_int3 : Integrable (fun y : ℝ ↦ |y| ^ 3) (μ m) :=
    (integrable_const (j ^ 3)).mono' (by fun_prop) (hμ_bd.mono fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 3)
  have hν_int1 : Integrable (fun y : ℝ ↦ y) (ν m) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hν_int2 : Integrable (fun y : ℝ ↦ y ^ 2) (ν m) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hν_int3 : Integrable (fun y : ℝ ↦ |y| ^ 3) (ν m) := by
    have hmem := memLp_id_gaussianReal' (μ := 0) (v := v m) 3 (by simp)
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_rpow (by simp) (by simp)
  have hμ_mean : ∫ y, y ∂μ m = 0 := by
    rw [show ∫ y, y ∂μ m = ∫ ω, X m ω ∂P from
      integral_map (hmeas m).aemeasurable measurable_id.aestronglyMeasurable]
    exact hmean m
  have hμ_sq : ∫ y, y ^ 2 ∂μ m = (v m : ℝ) := by
    rw [show ∫ y, y ^ 2 ∂μ m = ∫ ω, X m ω ^ 2 ∂P from
      integral_map (hmeas m).aemeasurable (by fun_prop)]
    rfl
  have hν_mean : ∫ y, y ∂ν m = 0 := integral_id_gaussianReal
  have hν_sq : ∫ y, y ^ 2 ∂ν m = (v m : ℝ) := by
    simpa using integral_sq_gaussianReal 0 (v m)
  have hv_le : (v m : ℝ) ≤ j ^ 2 := by
    rw [← hμ_sq]
    calc ∫ y, y ^ 2 ∂μ m
        ≤ ∫ _, j ^ 2 ∂μ m := integral_mono_ae hμ_int2 (integrable_const _)
            (hμ_bd.mono fun y hy ↦ by
              change y ^ 2 ≤ j ^ 2
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
      _ = j ^ 2 := by simp
  have hμ_cube : ∫ y, |y| ^ 3 ∂μ m ≤ j * (v m : ℝ) := by
    rw [← hμ_sq, ← integral_const_mul]
    refine integral_mono_ae hμ_int3 (hμ_int2.const_mul j) (hμ_bd.mono fun y hy ↦ ?_)
    calc |y| ^ 3 = |y| * |y| ^ 2 := by ring
      _ ≤ j * |y| ^ 2 := mul_le_mul_of_nonneg_right hy (sq_nonneg _)
      _ = j * y ^ 2 := by rw [sq_abs]
  have hν_cube : ∫ y, |y| ^ 3 ∂ν m ≤ 2 * j * (v m : ℝ) :=
    integral_abs_cube_gaussianReal_le hj hv_le
  have hinner (w : ℝ) :
      |(∫ y, quinticStepScaled η u (w + y) ∂μ m) - (∫ y, quinticStepScaled η u (w + y) ∂ν m)| ≤
        30 * j * η⁻¹ ^ 3 * (v m : ℝ) := by
    let Q : ℝ → ℝ := fun y ↦ quinticStepScaled η u w +
      deriv (quinticStepScaled η u) w * y +
      iteratedDeriv 2 (quinticStepScaled η u) w * y ^ 2 / 2
    have hQ_eval (τ : Measure ℝ) [IsProbabilityMeasure τ]
        (h1 : Integrable (fun y : ℝ ↦ y) τ) (h2 : Integrable (fun y : ℝ ↦ y ^ 2) τ) :
        ∫ y, Q y ∂τ =
          quinticStepScaled η u w + deriv (quinticStepScaled η u) w * (∫ y, y ∂τ) +
            iteratedDeriv 2 (quinticStepScaled η u) w / 2 * (∫ y, y ^ 2 ∂τ) := by
      dsimp only [Q]
      have h1' : Integrable (fun y ↦ quinticStepScaled η u w +
          deriv (quinticStepScaled η u) w * y) τ :=
        (integrable_const _).add (h1.const_mul _)
      have h2' : Integrable (fun y ↦ iteratedDeriv 2 (quinticStepScaled η u) w * y ^ 2 / 2) τ :=
        (h2.const_mul _).div_const 2
      rw [integral_add h1' h2', integral_add (integrable_const _) (h1.const_mul _),
        integral_const, integral_const_mul,
        show (fun y : ℝ ↦ iteratedDeriv 2 (quinticStepScaled η u) w * y ^ 2 / 2) =
          fun y ↦ (iteratedDeriv 2 (quinticStepScaled η u) w / 2) * y ^ 2 from
          funext fun y ↦ by ring,
        integral_const_mul]
      simp
    have hQ_eq : ∫ y, Q y ∂μ m = ∫ y, Q y ∂ν m := by
      rw [hQ_eval (μ m) hμ_int1 hμ_int2, hQ_eval (ν m) hν_int1 hν_int2,
        hμ_mean, hν_mean, hμ_sq, hν_sq]
    have hrem (τ : Measure ℝ) [IsProbabilityMeasure τ]
        (h1 : Integrable (fun y : ℝ ↦ y) τ) (h2 : Integrable (fun y : ℝ ↦ y ^ 2) τ)
        (h3 : Integrable (fun y : ℝ ↦ |y| ^ 3) τ) :
        |(∫ y, quinticStepScaled η u (w + y) ∂τ) - (∫ y, Q y ∂τ)| ≤
          10 * η⁻¹ ^ 3 * ∫ y, |y| ^ 3 ∂τ := by
      have hf_int : Integrable (fun y ↦ quinticStepScaled η u (w + y)) τ :=
        (integrable_const (1 : ℝ)).mono'
          (hmeas_q.comp (measurable_const.add measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (quinticStepScaled_nonneg _ _ _)]
            exact quinticStepScaled_le_one _ _ _)
      have hQ_int : Integrable Q τ :=
        ((integrable_const _).add (h1.const_mul _)).add ((h2.const_mul _).div_const 2)
      rw [← integral_sub hf_int hQ_int, ← integral_const_mul]
      calc |∫ y, (quinticStepScaled η u (w + y) - Q y) ∂τ|
          ≤ ∫ y, |quinticStepScaled η u (w + y) - Q y| ∂τ := abs_integral_le_integral_abs
        _ ≤ ∫ y, 10 * η⁻¹ ^ 3 * |y| ^ 3 ∂τ :=
            integral_mono (hf_int.sub hQ_int).abs (h3.const_mul _) fun y ↦ by
              have h := abs_quinticStepScaled_sub_quadratic_le hη u w y
              simpa [Q, sub_sub] using h
    have hsplit : (∫ y, quinticStepScaled η u (w + y) ∂μ m) -
        (∫ y, quinticStepScaled η u (w + y) ∂ν m) =
        ((∫ y, quinticStepScaled η u (w + y) ∂μ m) - (∫ y, Q y ∂μ m)) -
          ((∫ y, quinticStepScaled η u (w + y) ∂ν m) - (∫ y, Q y ∂ν m)) := by
      rw [hQ_eq]; ring
    rw [hsplit]
    calc |((∫ y, quinticStepScaled η u (w + y) ∂μ m) - (∫ y, Q y ∂μ m)) -
            ((∫ y, quinticStepScaled η u (w + y) ∂ν m) - (∫ y, Q y ∂ν m))|
        ≤ |(∫ y, quinticStepScaled η u (w + y) ∂μ m) - (∫ y, Q y ∂μ m)| +
            |(∫ y, quinticStepScaled η u (w + y) ∂ν m) - (∫ y, Q y ∂ν m)| := abs_sub _ _
      _ ≤ 10 * η⁻¹ ^ 3 * (∫ y, |y| ^ 3 ∂μ m) + 10 * η⁻¹ ^ 3 * (∫ y, |y| ^ 3 ∂ν m) :=
            add_le_add (hrem (μ m) hμ_int1 hμ_int2 hμ_int3) (hrem (ν m) hν_int1 hν_int2 hν_int3)
      _ ≤ 10 * η⁻¹ ^ 3 * (j * (v m : ℝ)) + 10 * η⁻¹ ^ 3 * (2 * j * (v m : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hμ_cube (by positivity))
              (mul_le_mul_of_nonneg_left hν_cube (by positivity))
      _ = 30 * j * η⁻¹ ^ 3 * (v m : ℝ) := by ring
  have hmeas_p : Measurable (Function.uncurry fun (x : Fin n → ℝ) (y : ℝ) ↦
      quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y)) :=
    hmeas_q.comp ((Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  have hint_diff : Integrable (fun x : Fin n → ℝ ↦
      |(∫ y, quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
        (∫ y, quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)|)
      (Measure.pi ρ) :=
    (integrable_const (30 * j * η⁻¹ ^ 3 * (v m : ℝ))).mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((hmeas_p.stronglyMeasurable.integral_prod_right.sub
          hmeas_p.stronglyMeasurable.integral_prod_right).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hinner _)
  calc |∫ x, ((∫ y, quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
          (∫ y, quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)) ∂Measure.pi ρ|
      ≤ ∫ x, |(∫ y, quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
          (∫ y, quinticStepScaled η u ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)|
          ∂Measure.pi ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _, 30 * j * η⁻¹ ^ 3 * (v m : ℝ) ∂Measure.pi ρ :=
        integral_mono hint_diff (integrable_const _) fun x ↦ hinner _
    _ = 30 * j * η⁻¹ ^ 3 * (∫ ω, X m ω ^ 2 ∂P) := by
        simp only [integral_const, probReal_univ, one_smul]; rfl

/-- **Scalar quantitative normal comparison** (Lindeberg smooth-replacement bound):
for mutually independent centered real random variables `X 0, …, X (n - 1)` bounded a.s. by
`|X i| ≤ j` (`j ≥ 0`) with total variance `θ = ∑ i, ∫ (X i) ^ 2 ∂P ∈ [1 / 2, 2]`, and for every
smoothing width `0 < η` and threshold `t : ℝ`,
`|P.real {ω | ∑ i, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤ 60 * (j / η ^ 3 + η + |θ - 1|)`. -/
theorem abs_probReal_sum_le_sub_cdf_gaussianReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {j η : ℝ}
    (hj : 0 ≤ j) (hη_pos : 0 < η)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ j)
    (hθ_lo : 1 / 2 ≤ ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P)
    (hθ_hi : ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P ≤ 2) (t : ℝ) :
    |P.real {ω | ∑ i : Fin n, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤
      60 * (j / η ^ 3 + η + |(∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P) - 1|) := by
  set θ : ℝ := ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P
  let v : Fin n → ℝ≥0 := fun i ↦ ⟨∫ ω, X i ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩
  let V : ℝ≥0 := ∑ i : Fin n, v i
  have hV_coe : (V : ℝ) = θ := by
    dsimp only [V, θ]
    rw [NNReal.coe_sum]
    rfl
  have hS_meas : Measurable (fun ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ hmeas i
  have hsmooth (u : ℝ) :
      |(∫ ω, quinticStepScaled η u (∑ i : Fin n, X i ω) ∂P) -
          (∫ x, quinticStepScaled η u x ∂gaussianReal 0 V)| ≤ 60 * (j / η ^ 3) := by
    have h1 := abs_integral_quinticStepScaled_sum_sub_gaussian_le hj hη_pos hmeas hindep hmean hbd u
    refine h1.trans ?_
    rw [show j / η ^ 3 = j * η⁻¹ ^ 3 by rw [div_eq_mul_inv, inv_pow]]
    have hnn : 0 ≤ j * η⁻¹ ^ 3 := by positivity
    nlinarith [hθ_hi, hnn]
  have hprob_eq : P.real {ω | ∑ i : Fin n, X i ω ≤ t} =
      ∫ ω, Set.indicator {ω | ∑ i : Fin n, X i ω ≤ t} (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [integral_indicator_const _ (measurableSet_le hS_meas measurable_const),
      smul_eq_mul, mul_one]
  have hcdf_eq (u : ℝ) : cdf (gaussianReal 0 V) u =
      ∫ x, Set.indicator (Set.Iic u) (fun _ ↦ (1 : ℝ)) x ∂gaussianReal 0 V := by
    rw [cdf_eq_real, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
  have hq_int (τ : Measure ℝ) [IsProbabilityMeasure τ] (u : ℝ) :
      Integrable (quinticStepScaled η u) τ :=
    (integrable_const (1 : ℝ)).mono'
      (contDiff_quinticStepScaled η u).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (quinticStepScaled_nonneg _ _ _)]
        exact quinticStepScaled_le_one _ _ _)
  have hqS_int (u : ℝ) : Integrable (fun ω ↦ quinticStepScaled η u (∑ i : Fin n, X i ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((contDiff_quinticStepScaled η u).continuous.measurable.comp hS_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (quinticStepScaled_nonneg _ _ _)]
        exact quinticStepScaled_le_one _ _ _)
  have hindS_int :
      Integrable (Set.indicator {ω | ∑ i : Fin n, X i ω ≤ t} (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_le hS_meas measurable_const)
  have hindG_int (u : ℝ) :
      Integrable (Set.indicator (Set.Iic u) (fun _ ↦ (1 : ℝ))) (gaussianReal 0 V) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hupper : P.real {ω | ∑ i : Fin n, X i ω ≤ t} ≤
      cdf (gaussianReal 0 V) (t + η) + 60 * (j / η ^ 3) := by
    have h1 : P.real {ω | ∑ i : Fin n, X i ω ≤ t} ≤
        ∫ ω, quinticStepScaled η (t + η) (∑ i : Fin n, X i ω) ∂P := by
      rw [hprob_eq]
      refine integral_mono hindS_int (hqS_int (t + η)) fun ω ↦ ?_
      by_cases hω : ∑ i : Fin n, X i ω ≤ t
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ∑ i : Fin n, X i ω ≤ t} from hω),
          quinticStepScaled_of_le_sub hη_pos (by linarith)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∑ i : Fin n, X i ω ≤ t} from hω)]
        exact quinticStepScaled_nonneg _ _ _
    have h2 : ∫ x, quinticStepScaled η (t + η) x ∂gaussianReal 0 V ≤
        cdf (gaussianReal 0 V) (t + η) := by
      rw [hcdf_eq (t + η)]
      refine integral_mono (hq_int _ (t + η)) (hindG_int (t + η)) fun x ↦ ?_
      by_cases hx : x ≤ t + η
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
        exact quinticStepScaled_le_one _ _ _
      · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (t + η) from hx),
          quinticStepScaled_of_ge hη_pos (le_of_not_ge hx)]
    have h3 := (abs_sub_le_iff.mp (hsmooth (t + η))).1
    linarith
  have hlower : cdf (gaussianReal 0 V) (t - η) - 60 * (j / η ^ 3) ≤
      P.real {ω | ∑ i : Fin n, X i ω ≤ t} := by
    have h1 : ∫ ω, quinticStepScaled η t (∑ i : Fin n, X i ω) ∂P ≤
        P.real {ω | ∑ i : Fin n, X i ω ≤ t} := by
      rw [hprob_eq]
      refine integral_mono (hqS_int t) hindS_int fun ω ↦ ?_
      by_cases hω : ∑ i : Fin n, X i ω ≤ t
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ∑ i : Fin n, X i ω ≤ t} from hω)]
        exact quinticStepScaled_le_one _ _ _
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∑ i : Fin n, X i ω ≤ t} from hω),
          quinticStepScaled_of_ge hη_pos (le_of_not_ge hω)]
    have h2 : cdf (gaussianReal 0 V) (t - η) ≤
        ∫ x, quinticStepScaled η t x ∂gaussianReal 0 V := by
      rw [hcdf_eq (t - η)]
      refine integral_mono (hindG_int (t - η)) (hq_int _ t) fun x ↦ ?_
      by_cases hx : x ≤ t - η
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx),
          quinticStepScaled_of_le_sub hη_pos hx]
      · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (t - η) from hx)]
        exact quinticStepScaled_nonneg _ _ _
    have h3 := (abs_sub_le_iff.mp (hsmooth t)).2
    linarith
  have hshift_hi : |cdf (gaussianReal 0 V) (t + η) - cdf (gaussianReal 0 V) t| ≤ 2 * η := by
    have h := abs_cdf_gaussianReal_sub_le (hV_coe ▸ hθ_lo) (t + η) t
    simpa [abs_of_pos hη_pos] using h
  have hshift_lo : |cdf (gaussianReal 0 V) (t - η) - cdf (gaussianReal 0 V) t| ≤ 2 * η := by
    have h := abs_cdf_gaussianReal_sub_le (hV_coe ▸ hθ_lo) (t - η) t
    simpa [abs_of_pos hη_pos] using h
  have hvar : |cdf (gaussianReal 0 V) t - cdf (gaussianReal 0 1) t| ≤ |θ - 1| := by
    have h := abs_cdf_gaussianReal_sub_cdf_one_le (hV_coe ▸ hθ_lo) (hV_coe ▸ hθ_hi) t
    rwa [hV_coe] at h
  rw [abs_le]
  have hsh_hi := (abs_sub_le_iff.mp hshift_hi).1
  have hsh_lo := (abs_sub_le_iff.mp hshift_lo).2
  have hv_1 := (abs_sub_le_iff.mp hvar).1
  have hv_2 := (abs_sub_le_iff.mp hvar).2
  constructor <;> linarith [abs_nonneg (θ - 1)]

/-- **Optimized scalar quantitative normal comparison**: when `0 < j` and
`θ = ∑ i, ∫ (X i) ^ 2 ∂P ∈ [1 / 2, 2]`, choosing `η = j ^ (1 / 4 : ℝ)` yields
`|P.real {ω | ∑ i, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤ 120 * (j ^ (1 / 4 : ℝ) + |θ - 1|)`. -/
theorem abs_probReal_sum_le_sub_cdf_gaussianReal_le_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {j : ℝ}
    (hj_pos : 0 < j)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ j)
    (hθ_lo : 1 / 2 ≤ ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P)
    (hθ_hi : ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P ≤ 2) (t : ℝ) :
    |P.real {ω | ∑ i : Fin n, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤
      120 * (j ^ (1 / 4 : ℝ) + |(∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P) - 1|) := by
  set η : ℝ := j ^ (1 / 4 : ℝ)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hj_pos _
  have hdiv : j / η ^ 3 = η := by
    have hpow : η ^ 3 = j ^ (3 / 4 : ℝ) := by
      dsimp only [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]
      norm_num
    rw [hpow, div_eq_iff (Real.rpow_pos_of_pos hj_pos _).ne']
    dsimp only [η]
    rw [← Real.rpow_add hj_pos]
    norm_num
  have hmain := abs_probReal_sum_le_sub_cdf_gaussianReal_le hj_pos.le hη_pos hmeas hindep
    hmean hbd hθ_lo hθ_hi t
  rw [hdiv] at hmain
  linarith [abs_nonneg ((∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P) - 1)]

end ScalarNormalComparison

/-! ### 3. Multivariate Product-Bump Lindeberg Replacement -/

section MultivariateReplacement

/-- Convexity / Hölder bound `(∑ r : Fin k, |y r|) ^ 3 ≤ (k : ℝ) ^ 2 * ∑ r : Fin k, |y r| ^ 3`. -/
private lemma sum_abs_cube_le_sq_mul_sum_cube {k : ℕ} (y : Fin k → ℝ) :
    (∑ r : Fin k, |y r|) ^ 3 ≤ (k : ℝ) ^ 2 * ∑ r : Fin k, |y r| ^ 3 := by
  by_cases hk : k = 0
  · subst hk; simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ 3) := convexOn_pow 3
  have hjensen := hconv.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin k ↦ (k : ℝ)⁻¹) (p := fun r : Fin k ↦ |y r|)
    (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
    (by simp [hk_pos.ne'])
    (fun r _ ↦ abs_nonneg (y r))
  simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow] at hjensen
  have hpos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  calc (∑ r : Fin k, |y r|) ^ 3
      = (k : ℝ) ^ 3 * ((k : ℝ)⁻¹ ^ 3 * (∑ r : Fin k, |y r|) ^ 3) := by
          field_simp [hk_pos.ne']
    _ ≤ (k : ℝ) ^ 3 * ((k : ℝ)⁻¹ * ∑ r : Fin k, |y r| ^ 3) :=
          mul_le_mul_of_nonneg_left hjensen hpos.le
    _ = (k : ℝ) ^ 2 * ∑ r : Fin k, |y r| ^ 3 := by field_simp [hk_pos.ne']

/-- **Multivariate product-bump Lindeberg replacement**: let `X 0, …, X (n - 1) : Ω → Fin k → ℝ`
be mutually independent centered random vectors satisfying `|X i ω r| ≤ j` a.s. (`j ≥ 0`), and
let `Z : Ω' → EuclideanSpace ℝ (Fin k)` have law `multivariateGaussian 0 (∑ i, S i)` where
`S i` is the covariance matrix of `X i`. Then for every `η > 0` and `t : Fin k → ℝ`,
`|E[Φ_{η, t}(∑ i, X i)] - E[Φ_{η, t}(Z)]| ≤ 30 * k ^ 2 * j * η⁻¹ ^ 3 * ∑ i, ∑ r, E[(X i r) ^ 2]`. -/
theorem abs_integral_quinticProduct_sum_sub_gaussian_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P]
    {k n : ℕ} {X : Fin n → Ω → Fin k → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    {j η : ℝ} (hj : 0 ≤ j) (hη : 0 < η)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hmean : ∀ i r, ∫ ω, X i ω r ∂P = 0)
    (hbd : ∀ i r, ∀ᵐ ω ∂P, |X i ω r| ≤ j)
    (hZ : HasLaw Z (multivariateGaussian 0
      (∑ i : Fin n, Matrix.of fun r q ↦ ∫ ω, X i ω r * X i ω q ∂P)) P')
    (t : Fin k → ℝ) :
    |(∫ ω, quinticProduct η t (∑ i : Fin n, X i ω) ∂P) -
        (∫ ω', quinticProduct η t (fun r ↦ Z ω' r) ∂P')| ≤
      30 * (k : ℝ) ^ 2 * j * η⁻¹ ^ 3 * ∑ i : Fin n, ∑ r : Fin k, ∫ ω, X i ω r ^ 2 ∂P := by
  let toEuc : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := WithLp.toLp 2
  have htoEuc_meas : Measurable toEuc := (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable
  let Xe : Fin n → Ω → EuclideanSpace ℝ (Fin k) := fun i ω ↦ toEuc (X i ω)
  have hXe_meas (i : Fin n) : Measurable (Xe i) := htoEuc_meas.comp (hmeas i)
  have hXe_indep : iIndepFun Xe P := hindep.comp (fun _ ↦ toEuc) (fun _ ↦ htoEuc_meas)
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin k)) := fun i ↦ P.map (Xe i)
  let S : Fin n → Matrix (Fin k) (Fin k) ℝ :=
    fun i ↦ Matrix.of fun r q ↦ ∫ ω, X i ω r * X i ω q ∂P
  have hS_cov (i : Fin n) : S i = TauCeti.covMatrix (μ i) := by
    ext r q
    simp only [S, Matrix.of_apply, TauCeti.covMatrix_apply, covariance]
    have hproj_r : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) := by fun_prop
    have hproj_q : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ z q) := by fun_prop
    have hr0 : ∫ z, z r ∂μ i = 0 := by
      rw [integral_map (hXe_meas i).aemeasurable hproj_r.aestronglyMeasurable]
      simpa [Xe, toEuc] using hmean i r
    have hq0 : ∫ z, z q ∂μ i = 0 := by
      rw [integral_map (hXe_meas i).aemeasurable hproj_q.aestronglyMeasurable]
      simpa [Xe, toEuc] using hmean i q
    rw [hr0, hq0]
    simp only [sub_zero]
    exact (integral_map (hXe_meas i).aemeasurable
      (hproj_r.mul hproj_q).aestronglyMeasurable).symm
  have hμ_memLp2 (i : Fin n) : MemLp id 2 (μ i) := by
    have hbd_all : ∀ᵐ ω ∂P, ∀ r : Fin k, |X i ω r| ≤ j := ae_all_iff.mpr (hbd i)
    have hXe_memLp : MemLp (Xe i) 2 P := by
      refine MemLp.of_bound (hXe_meas i).aestronglyMeasurable (√(k : ℝ) * j) ?_
      filter_upwards [hbd_all] with ω hω
      rw [EuclideanSpace.norm_eq]
      calc √(∑ r : Fin k, ‖X i ω r‖ ^ 2)
          ≤ √(∑ _r : Fin k, j ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω r) 2)
        _ = √((k : ℝ) * j ^ 2) := by simp
        _ = √(k : ℝ) * j := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hj]
    exact (memLp_map_measure_iff aemeasurable_id.aestronglyMeasurable (hXe_meas i).aemeasurable).mpr
      hXe_memLp
  have hS_psd (i : Fin n) : (S i).PosSemidef := by
    rw [hS_cov i]; exact TauCeti.posSemidef_covMatrix (μ i) (hμ_memLp2 i)
  let ν : Fin n → Measure (EuclideanSpace ℝ (Fin k)) := fun i ↦ multivariateGaussian 0 (S i)
  let Φe : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ quinticProduct η t (fun r ↦ z r)
  have hΦe_meas : Measurable Φe :=
    ((continuous_quinticProduct η t).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).measurable
  have hpi_eq : P.map (fun ω (i : Fin n) ↦ Xe i ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hXe_meas i).aemeasurable)).mp hXe_indep
  have hX_int : ∫ ω, quinticProduct η t (∑ i : Fin n, X i ω) ∂P =
      ∫ x, Φe (∑ i : Fin n, x i) ∂Measure.pi μ := by
    rw [← hpi_eq, show ∫ x, Φe (∑ i : Fin n, x i) ∂P.map (fun ω (i : Fin n) ↦ Xe i ω) =
        ∫ ω, Φe (∑ i : Fin n, Xe i ω) ∂P from
      integral_map (Measurable.of_eval hXe_meas).aemeasurable
        (hΦe_meas.comp (Finset.measurable_sum _ fun i _ ↦
          measurable_pi_apply i)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    refine congrArg (quinticProduct η t) (funext fun r ↦ ?_)
    simp [Xe, toEuc]
  have hZ_int : ∫ ω', quinticProduct η t (fun r ↦ Z ω' r) ∂P' =
      ∫ x, Φe (∑ i : Fin n, x i) ∂Measure.pi ν := by
    change ∫ ω', (Φe ∘ Z) ω' ∂P' = _
    rw [hZ.integral_comp hΦe_meas.aestronglyMeasurable,
      ← map_sum_pi_multivariateGaussian S hS_psd,
      integral_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable
        hΦe_meas.aestronglyMeasurable]
  rw [hX_int, hZ_int, integral_pi_sub_integral_pi_eq_sum μ ν hΦe_meas
    ⟨1, fun z ↦ by
      rw [abs_of_nonneg (quinticProduct_nonneg _ _ _)]; exact quinticProduct_le_one _ _ _⟩]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let ρ : Fin n → Measure (EuclideanSpace ℝ (Fin k)) :=
    fun i ↦ if i.val < m.val then ν i else μ i
  have hprob_ρ (i : Fin n) : IsProbabilityMeasure (ρ i) := by
    dsimp only [ρ]; split_ifs <;> infer_instance
  have hμ_bd (r : Fin k) : ∀ᵐ z ∂μ m, |z r| ≤ j :=
    (ae_map_iff (hXe_meas m).aemeasurable
      (measurableSet_le (continuous_abs.comp (EuclideanSpace.proj r).continuous).measurable
        measurable_const)).mpr (hbd m r)
  have hμ_int1 (r : Fin k) : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) (μ m) :=
    (integrable_const j).mono' (by fun_prop) (hμ_bd r)
  have hμ_int2 (r q : Fin k) : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r * z q) (μ m) :=
    (integrable_const (j * j)).mono' (by fun_prop) <| by
      filter_upwards [hμ_bd r, hμ_bd q] with z hr hq
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hr hq (abs_nonneg _) hj
  have hμ_int3 (r : Fin k) : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ |z r| ^ 3) (μ m) :=
    (integrable_const (j ^ 3)).mono' (by fun_prop) <| (hμ_bd r).mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hν_marginal (r : Fin k) :
      (ν m).map (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) =
        gaussianReal 0 ⟨S m r r, (hS_psd m).diag_nonneg⟩ := by
    let er : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single r 1
    have hproj : (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) = fun z ↦ ⟪z, er⟫ := by
      funext z; simp [er, EuclideanSpace.inner_single_right]
    have hmap := map_inner_right_multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) er (hS_psd m)
    rw [hproj, hmap]
    congr 1
    · simp
    · apply NNReal.coe_injective
      change er.ofLp ⬝ᵥ (S m).mulVec er.ofLp = S m r r
      simp [er, dotProduct, Matrix.mulVec]
  have hν_memLp (p : ℝ≥0∞) (hp : p ≠ ∞) (r : Fin k) :
      MemLp (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) p (ν m) := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := ⟨S m r r, (hS_psd m).diag_nonneg⟩) p hp
    rw [← hν_marginal r] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable (by fun_prop)).mp h
  have hν_int1 (r : Fin k) : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) (ν m) :=
    (hν_memLp 1 (by simp) r).integrable le_rfl
  have hν_int2 (r q : Fin k) : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r * z q) (ν m) :=
    (hν_memLp 2 (by simp) r).integrable_mul (hν_memLp 2 (by simp) q)
  have hν_int3 (r : Fin k) : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ |z r| ^ 3) (ν m) := by
    simpa [Real.norm_eq_abs] using (hν_memLp 3 (by simp) r).integrable_norm_rpow (by simp) (by simp)
  have hμ_mean (r : Fin k) : ∫ z, z r ∂μ m = 0 := by
    rw [integral_map (hXe_meas m).aemeasurable (by fun_prop)]
    simpa [Xe, toEuc] using hmean m r
  have hν_mean (r : Fin k) : ∫ z, z r ∂ν m = 0 := by
    simpa only [ν, PiLp.zero_apply] using
      integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (S m) r
  have hμ_cov (r q : Fin k) : ∫ z, z r * z q ∂μ m = S m r q := by
    rw [integral_map (hXe_meas m).aemeasurable (by fun_prop)]; rfl
  have hν_cov (r q : Fin k) : ∫ z, z r * z q ∂ν m = S m r q := by
    have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k)))
      (hS_psd m) r q
    change ∫ z, (z r - ∫ x, x r ∂ν m) * (z q - ∫ x, x q ∂ν m) ∂ν m = S m r q at h
    simpa [hν_mean] using h
  have hS_diag_eq (r : Fin k) : S m r r = ∫ ω, X m ω r ^ 2 ∂P := by
    simp [S, sq]
  have hS_diag_le (r : Fin k) : S m r r ≤ j ^ 2 := by
    rw [← hμ_cov r r]
    calc ∫ z, z r * z r ∂μ m
        ≤ ∫ _, j ^ 2 ∂μ m := integral_mono_ae (hμ_int2 r r) (integrable_const _)
            ((hμ_bd r).mono fun z hz ↦ by
              change z r * z r ≤ j ^ 2
              rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2)
      _ = j ^ 2 := by simp
  have hμ_cube (r : Fin k) : ∫ z, |z r| ^ 3 ∂μ m ≤ j * S m r r := by
    rw [← hμ_cov r r, ← integral_const_mul]
    refine integral_mono_ae (hμ_int3 r) ((hμ_int2 r r).const_mul j)
      ((hμ_bd r).mono fun z hz ↦ ?_)
    calc |z r| ^ 3 = |z r| * |z r| ^ 2 := by ring
      _ ≤ j * |z r| ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ = j * (z r * z r) := by rw [sq_abs, sq]
  have hν_cube (r : Fin k) : ∫ z, |z r| ^ 3 ∂ν m ≤ 2 * j * S m r r := by
    have heq : ∫ z, |z r| ^ 3 ∂ν m =
        ∫ y, |y| ^ 3 ∂gaussianReal 0 ⟨S m r r, (hS_psd m).diag_nonneg⟩ := by
      rw [← hν_marginal r, integral_map (by fun_prop) (by fun_prop)]
    rw [heq]
    exact integral_abs_cube_gaussianReal_le hj (hS_diag_le r)
  have hinner (w : EuclideanSpace ℝ (Fin k)) :
      |(∫ y, Φe (w + y) ∂μ m) - (∫ y, Φe (w + y) ∂ν m)| ≤
        30 * (k : ℝ) ^ 2 * j * η⁻¹ ^ 3 * ∑ r : Fin k, ∫ ω, X m ω r ^ 2 ∂P := by
    let wf : Fin k → ℝ := fun r ↦ w r
    let Q : EuclideanSpace ℝ (Fin k) → ℝ := fun y ↦
      quinticProduct η t wf +
        (∑ r : Fin k, quinticProductPartial η t r wf * y r) +
        (∑ r : Fin k, ∑ q : Fin k, quinticProductPartial2 η t r q wf * y r * y q) / 2
    have hQ_eval (τ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure τ]
        (h1 : ∀ r, Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) τ)
        (h2 : ∀ r q, Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r * z q) τ) :
        ∫ y, Q y ∂τ =
          quinticProduct η t wf +
            (∑ r : Fin k, quinticProductPartial η t r wf * (∫ y, y r ∂τ)) +
            (∑ r : Fin k, ∑ q : Fin k,
              quinticProductPartial2 η t r q wf * (∫ y, y r * y q ∂τ)) / 2 := by
      dsimp only [Q]
      have hint_lin : Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦
          ∑ r : Fin k, quinticProductPartial η t r wf * y r) τ :=
        integrable_finsetSum _ fun r _ ↦ (h1 r).const_mul _
      have hint_quad : Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦
          (∑ r : Fin k, ∑ q : Fin k, quinticProductPartial2 η t r q wf * y r * y q) / 2) τ :=
        (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ by
          simpa [mul_assoc] using
            (h2 r q).const_mul (quinticProductPartial2 η t r q wf)).div_const 2
      have hadd1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦
          quinticProduct η t wf + ∑ r : Fin k, quinticProductPartial η t r wf * y r) τ :=
        (integrable_const _).add hint_lin
      rw [integral_add hadd1 hint_quad,
        integral_add (integrable_const _) hint_lin, integral_const, integral_div,
        integral_finsetSum _ fun r _ ↦ (h1 r).const_mul _,
        integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ by
          simpa [mul_assoc] using (h2 r q).const_mul (quinticProductPartial2 η t r q wf)]
      simp only [probReal_univ, one_smul]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      · congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_finsetSum _ fun q _ ↦ by
          simpa [mul_assoc] using (h2 r q).const_mul (quinticProductPartial2 η t r q wf)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp_rw [mul_assoc]
        exact integral_const_mul _ _
    have hQ_eq : ∫ y, Q y ∂μ m = ∫ y, Q y ∂ν m := by
      rw [hQ_eval (μ m) hμ_int1 hμ_int2, hQ_eval (ν m) hν_int1 hν_int2]
      simp_rw [hμ_mean, hν_mean, hμ_cov, hν_cov]
    have hrem (τ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure τ]
        (h1 : ∀ r, Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r) τ)
        (h2 : ∀ r q, Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z r * z q) τ)
        (h3 : ∀ r, Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ |z r| ^ 3) τ) :
        |(∫ y, Φe (w + y) ∂τ) - (∫ y, Q y ∂τ)| ≤
          10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * ∑ r : Fin k, ∫ y, |y r| ^ 3 ∂τ := by
      have hf_int : Integrable (fun y ↦ Φe (w + y)) τ :=
        (integrable_const (1 : ℝ)).mono'
          (hΦe_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
            exact quinticProduct_le_one _ _ _)
      have hQ_int : Integrable Q τ :=
        ((integrable_const _).add (integrable_finsetSum _ fun r _ ↦ (h1 r).const_mul _)).add
          ((integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ by
            simpa [mul_assoc] using
              (h2 r q).const_mul (quinticProductPartial2 η t r q wf)).div_const 2)
      have hsum3_int : Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦
          10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * ∑ r : Fin k, |y r| ^ 3) τ :=
        (integrable_finsetSum _ fun r _ ↦ h3 r).const_mul _
      rw [← integral_sub hf_int hQ_int]
      calc |∫ y, (Φe (w + y) - Q y) ∂τ|
          ≤ ∫ y, |Φe (w + y) - Q y| ∂τ := abs_integral_le_integral_abs
        _ ≤ ∫ y, (10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * ∑ r : Fin k, |y r| ^ 3) ∂τ :=
            integral_mono (hf_int.sub hQ_int).abs hsum3_int fun y ↦ by
              have htay := abs_quinticProduct_sub_quadratic_le hη t wf (fun r ↦ y r)
              have hcube := sum_abs_cube_le_sq_mul_sum_cube (fun r ↦ y r)
              have harg : wf + (fun r ↦ y r) = fun r ↦ (w + y) r := funext fun r ↦ rfl
              rw [harg] at htay
              calc |Φe (w + y) - Q y|
                  ≤ 10 * η⁻¹ ^ 3 * (∑ r : Fin k, |y r|) ^ 3 := by
                      simpa [Φe, Q, sub_sub] using htay
                _ ≤ 10 * η⁻¹ ^ 3 * ((k : ℝ) ^ 2 * ∑ r : Fin k, |y r| ^ 3) :=
                    mul_le_mul_of_nonneg_left hcube (by positivity)
                _ = 10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * ∑ r : Fin k, |y r| ^ 3 := by ring
        _ = 10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * ∑ r : Fin k, ∫ y, |y r| ^ 3 ∂τ := by
            rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ h3 r]
    have hsplit : (∫ y, Φe (w + y) ∂μ m) - (∫ y, Φe (w + y) ∂ν m) =
        ((∫ y, Φe (w + y) ∂μ m) - (∫ y, Q y ∂μ m)) -
          ((∫ y, Φe (w + y) ∂ν m) - (∫ y, Q y ∂ν m)) := by rw [hQ_eq]; ring
    rw [hsplit]
    calc |((∫ y, Φe (w + y) ∂μ m) - (∫ y, Q y ∂μ m)) -
            ((∫ y, Φe (w + y) ∂ν m) - (∫ y, Q y ∂ν m))|
        ≤ |(∫ y, Φe (w + y) ∂μ m) - (∫ y, Q y ∂μ m)| +
            |(∫ y, Φe (w + y) ∂ν m) - (∫ y, Q y ∂ν m)| := abs_sub _ _
      _ ≤ 10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * (∑ r : Fin k, ∫ y, |y r| ^ 3 ∂μ m) +
            10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * (∑ r : Fin k, ∫ y, |y r| ^ 3 ∂ν m) :=
            add_le_add (hrem (μ m) hμ_int1 hμ_int2 hμ_int3) (hrem (ν m) hν_int1 hν_int2 hν_int3)
      _ ≤ 10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * (∑ r : Fin k, j * S m r r) +
            10 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 * (∑ r : Fin k, 2 * j * S m r r) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hμ_cube r) (by positivity))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hν_cube r) (by positivity))
      _ = 30 * (k : ℝ) ^ 2 * j * η⁻¹ ^ 3 * ∑ r : Fin k, ∫ ω, X m ω r ^ 2 ∂P := by
            simp_rw [← Finset.mul_sum, hS_diag_eq]; ring
  have hmeas_p : Measurable (Function.uncurry fun (x : Fin n → EuclideanSpace ℝ (Fin k))
      (y : EuclideanSpace ℝ (Fin k)) ↦ Φe ((∑ i ∈ Finset.univ.erase m, x i) + y)) :=
    hΦe_meas.comp ((Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  have hint_diff : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin k) ↦
      |(∫ y, Φe ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
        (∫ y, Φe ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)|)
      (Measure.pi ρ) :=
    (integrable_const _).mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((hmeas_p.stronglyMeasurable.integral_prod_right.sub
          hmeas_p.stronglyMeasurable.integral_prod_right).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hinner _)
  calc |∫ x, ((∫ y, Φe ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
          (∫ y, Φe ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)) ∂Measure.pi ρ|
      ≤ ∫ x, |(∫ y, Φe ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
          (∫ y, Φe ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)|
          ∂Measure.pi ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _, (30 * (k : ℝ) ^ 2 * j * η⁻¹ ^ 3 * ∑ r : Fin k, ∫ ω, X m ω r ^ 2 ∂P)
          ∂Measure.pi ρ :=
        integral_mono hint_diff (integrable_const _) fun x ↦ hinner _
    _ = 30 * (k : ℝ) ^ 2 * j * η⁻¹ ^ 3 * ∑ r : Fin k, ∫ ω, X m ω r ^ 2 ∂P := by simp

end MultivariateReplacement

/-! ### 4. Triangular-Array CLTs for Small Independent Summands -/

section SmallSummandCLT

/-- **Scalar triangular-array CLT for small independent summands**: if `X n 0, …, X n (k n - 1)`
are mutually independent centered random variables with `|X n j| ≤ η n` a.s., `η n → 0`, and
`∑ j ∈ Finset.range (k n), ∫ (X n j) ^ 2 ∂P n → v`, then `∑ j ∈ Finset.range (k n), X n j`
converges in distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_sum_of_abs_le_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {η : ℕ → ℝ} {v : ℝ≥0} {Z : Ω' → ℝ}
    (hmeas : ∀ n, ∀ j < k n, AEStronglyMeasurable (X n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hbd : ∀ n, ∀ j < k n, ∀ᵐ ω ∂P n, |X n j ω| ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P' := by
  have hlind : IsLindebergArray X k P := by
    rw [isLindebergArray_def]
    refine ⟨fun n j hj ↦ MemLp.of_bound (hmeas n j hj) (max 0 (η n))
      ((hbd n j hj).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]; exact hω.trans (le_max_right _ _)), fun ε hε ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη.eventually (gt_mem_nhds hε)] with n hn
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k n := Finset.mem_range.mp hj
    have hnull : (P n) {ω | ε < |X n j ω|} = 0 := by
      refine measure_mono_null (fun ω (hω : ε < |X n j ω|) ↦ ?_)
        (ae_iff.mp (hbd n j hjk))
      simp only [Set.mem_ofPred_eq, not_le]
      exact hn.trans hω
    exact setIntegral_measure_zero _ hnull
  exact hlind.tendstoInDistribution_sum hindep hmean hvar hZ

/-- **Multivariate triangular-array CLT for small independent summands**: if
`X n 0, …, X n (k n - 1) : Ω n → Fin d → ℝ` are mutually independent centered random vectors
with `|X n j ω r| ≤ η n` a.s., `η n → 0`, and entrywise covariance sums converging to a positive
semidefinite matrix `S`, then `∑ j ∈ Finset.range (k n), X n j` converges in distribution on
`Fin d → ℝ` to `ω' ↦ (Z ω' : Fin d → ℝ)` where `Z ~ multivariateGaussian 0 S`. -/
theorem tendstoInDistribution_sum_pi_of_abs_le_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} {X : (n : ℕ) → ℕ → Ω n → Fin d → ℝ} {k : ℕ → ℕ} {η : ℕ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hS : S.PosSemidef)
    (hmeas : ∀ n, ∀ j < k n, Measurable (X n j))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∀ r : Fin d, ∫ ω, X n j ω r ∂P n = 0)
    (hbd : ∀ n, ∀ j < k n, ∀ r : Fin d, ∀ᵐ ω ∂P n, |X n j ω r| ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hcov : ∀ r q : Fin d, Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω, X n j ω r * X n j ω q ∂P n) atTop (𝓝 (S r q)))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop
      (fun ω' (r : Fin d) ↦ Z ω' r) P P' := by
  let toEuc : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have htoEuc_meas : Measurable toEuc := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  let Xe : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ toEuc (X n j ω)
  have hXe_bd (n : ℕ) {j : ℕ} (hj : j < k n) :
      ∀ᵐ ω ∂P n, ‖Xe n j ω‖ ≤ √(d : ℝ) * max 0 (η n) := by
    filter_upwards [ae_all_iff.mpr (hbd n j hj)] with ω hω
    rw [EuclideanSpace.norm_eq]
    calc √(∑ r : Fin d, ‖X n j ω r‖ ^ 2)
        ≤ √(∑ _r : Fin d, (max 0 (η n)) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hω r).trans (le_max_right _ _)) 2)
      _ = √((d : ℝ) * (max 0 (η n)) ^ 2) := by simp
      _ = √(d : ℝ) * max 0 (η n) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_max_left _ _)]
  have hXe_Lp (n : ℕ) (j : ℕ) (hj : j < k n) : MemLp (Xe n j) 2 (P n) :=
    MemLp.of_bound (htoEuc_meas.comp (hmeas n j hj)).aestronglyMeasurable
      (√(d : ℝ) * max 0 (η n)) (hXe_bd n hj)
  have hXe_indep (n : ℕ) : iIndepFun ((Finset.range (k n)).restrict (Xe n)) (P n) :=
    (hindep n).comp (fun _ ↦ toEuc) (fun _ ↦ htoEuc_meas)
  have hXe_mean (n : ℕ) (j : ℕ) (hj : j < k n) : ∫ ω, Xe n j ω ∂P n = 0 := by
    ext r
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm
      ((hXe_Lp n j hj).integrable one_le_two)
    simpa [Xe, toEuc, hmean n j hj r] using hproj.symm
  have hXe_lind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
        ∫ ω in {ω | ε < ‖Xe n j ω‖}, ‖Xe n j ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    have hη_max : Tendsto (fun n ↦ √(d : ℝ) * max 0 (η n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ max (0 : ℝ) (η n)) atTop (𝓝 (max 0 0)) :=
        tendsto_const_nhds.max hη
      simpa using h1.const_mul (√(d : ℝ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη_max.eventually (gt_mem_nhds hε)] with n hn
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k n := Finset.mem_range.mp hj
    have hnull : (P n) {ω | ε < ‖Xe n j ω‖} = 0 := by
      refine measure_mono_null (fun ω (hω : ε < ‖Xe n j ω‖) ↦ ?_)
        (ae_iff.mp (hXe_bd n hjk))
      simp only [Set.mem_ofPred_eq, not_le]
      exact hn.trans hω
    exact setIntegral_measure_zero _ hnull
  have heuc := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS hXe_Lp hXe_indep
    hXe_mean hXe_lind hcov hZ
  have hcont := heuc.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hrew : (fun n ↦ WithLp.ofLp ∘ fun ω ↦ ∑ j ∈ Finset.range (k n), Xe n j ω) =
      fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω := by
    funext n ω r; simp [Xe, toEuc]
  have hrewZ : (WithLp.ofLp ∘ Z) = fun ω' (r : Fin d) ↦ Z ω' r := rfl
  simpa only [hrew, hrewZ] using hcont

end SmallSummandCLT

/-! ### 5. Nontrivial Non-Vacuity Witness -/

section Witness

/-- Active `[Nontrivial]` non-vacuity witness for the quintic Hermite step function, scalar
quantitative normal comparison, and multivariate Gaussian covariance interpolation on `ℝ` and
`Fin 2 → ℝ`. -/
theorem exists_nontrivial_lindeberg_comparison_witness :
    (0 < quinticStep (1 / 2) ∧ quinticStep (1 / 2) < 1) ∧
    (∃ (n : ℕ) (X : Fin n → (Fin n → ℝ) → ℝ) (P : Measure (Fin n → ℝ))
      (_ : IsProbabilityMeasure P) (j : ℝ),
      0 < j ∧ j ≤ 1 / 256 ∧
      (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ j) ∧
      (∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = 1) ∧
      ∀ t : ℝ, |P.real {ω | ∑ i : Fin n, X i ω ≤ t} - cdf (gaussianReal 0 1) t| ≤
        120 * (j ^ (1 / 4 : ℝ) + |(∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P) - 1|)) ∧
    (∃ (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧ S₁ ≠ S₂ ∧
      |(∫ x, quinticProduct 1 0 (fun r ↦ x r) ∂multivariateGaussian 0 S₁) -
        (∫ x, quinticProduct 1 0 (fun r ↦ x r) ∂multivariateGaussian 0 S₂)| ≤ 12) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quinticStep_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
  · let n : ℕ := 256 ^ 2
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ rademacherMeasure)
    let j : ℝ := (256 : ℝ)⁻¹
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ j * ω i
    have hmeas : ∀ i, Measurable (X i) := fun i ↦ measurable_const.mul (measurable_pi_apply i)
    have hindep : iIndepFun X P :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ y ↦ j * y)
        (fun _ ↦ measurable_const.mul measurable_id)
    have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ rademacherMeasure) i
      change ∫ ω, j * ω i ∂P = 0
      rw [integral_const_mul, show ∫ a : Fin n → ℝ, a i ∂P = ∫ y : ℝ, y ∂rademacherMeasure from
        (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm.trans
          (by rw [hmp.map_eq]; rfl)]
      simp [integral_rademacherMeasure]
    have hbd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ j := fun i ↦ by
      have hrad : ∀ᵐ x ∂rademacherMeasure, |x| = 1 := by
        rw [ae_iff, rademacherMeasure_eq]
        simp
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ rademacherMeasure) i
      filter_upwards [hmp.quasiMeasurePreserving.ae hrad] with ω hω
      simp only [X, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < j), hω, mul_one, le_rfl]
    have hvar : ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P = 1 := by
      have hterm (i : Fin n) : ∫ ω, X i ω ^ 2 ∂P = j ^ 2 := by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ rademacherMeasure) i
        have hrew : (fun ω : Fin n → ℝ ↦ X i ω ^ 2) = fun ω ↦ j ^ 2 * (ω i) ^ 2 :=
          funext fun ω ↦ by dsimp only [X]; ring
        have hsq_meas : Measurable (fun y : ℝ ↦ y ^ 2) := measurable_id.pow_const 2
        rw [hrew, integral_const_mul,
          show ∫ a : Fin n → ℝ, a i ^ 2 ∂P = ∫ y : ℝ, y ^ 2 ∂rademacherMeasure from
            (integral_map hmp.measurable.aemeasurable hsq_meas.aestronglyMeasurable).symm.trans
              (by rw [hmp.map_eq])]
        simp [integral_rademacherMeasure]; ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n, j]
      norm_num
    refine ⟨n, X, P, inferInstance, j, by norm_num [j], by norm_num [j], hmeas, hindep, hmean,
      hbd, hvar, fun t ↦ abs_probReal_sum_le_sub_cdf_gaussianReal_le_rpow
        (by norm_num [j]) hmeas hindep hmean hbd
        (by linarith [hvar]) (by linarith [hvar]) t⟩
  · refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.PosSemidef.one, Matrix.PosSemidef.one.smul (by norm_num), ?_, ?_⟩
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      norm_num at h00
    · have h := abs_integral_quinticProduct_multivariateGaussian_sub_le
        Matrix.PosSemidef.one (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2))
        (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
        (η := 1) (δ := 1) zero_lt_one zero_le_one
        (fun r q ↦ by
          by_cases hrq : r = q
          · subst hrq; simp; norm_num
          · simp [Matrix.one_apply_ne hrq]) 0
      simpa only [id_eq, show (3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * (1 : ℝ)⁻¹ ^ 2 * 1 = 12 by norm_num]
        using h

end Witness

end ProbabilityTheory
