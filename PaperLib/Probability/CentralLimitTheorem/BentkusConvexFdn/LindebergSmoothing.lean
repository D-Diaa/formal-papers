module

public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore2
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothingCore1
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothingCore2

/-!
# Multivariate Lindeberg Replacement and Smooth Convex-Set Approximation

This module develops the Gaussian-mollification and multivariate Lindeberg replacement
machinery for convex sets in `ℝ^d`:

1. **Gaussian-mollified indicators** `gaussianSmooth A σ` and their directional derivatives
   up to order three via orthogonal Gaussian splitting (`orthSplit`), yielding an explicit
   cubic Taylor remainder bound `gaussianSmooth_taylor_bound`.
2. **Multivariate Lindeberg telescoping replacement** (`lindeberg_replacement_bound`) for
   sums of independent `ℝ^d`-valued random vectors with matching first and second moments
   and finite third moments.
3. **Smooth convex-set approximation** (`convex_lindeberg_approximation`), combining the
   Gaussian mollification sandwich with the Gaussian outer and inner shell bounds for
   convex sets to bound `|P(∑ X_i ∈ A) - γ(A)|`.
-/

@[expose] public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea

/-! ### Section 1: One-Dimensional Standard Gaussian Moments and Hermite Derivatives -/

/-- **Smooth Convex-Set Lindeberg Approximation**: for a measurable convex set `A ⊆ ℝ^d`
and independent `ℝ^d`-valued random vectors `X_1, …, X_n` and `Y_1, …, Y_n` with matching
first and second moments such that `∑ Y_i ~ N(0, I_d)`, the convex-set probability error
`|P(∑ X_i ∈ A) - γ(A)|` is controlled by the Gaussian surface-area error, the smoothing
tail error, and the cubic Lindeberg replacement error at any scales `σ > 0` and `r > 0`. -/
theorem convex_lindeberg_approximation {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A)
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hind : iIndepFun (Sum.elim X Y) μ)
    (hX_int : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) μ)
    (hY_int : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) μ)
    (hmean : ∀ i : Fin n, ∀ j : Fin d, ∫ ω, X i ω j ∂μ = ∫ ω, Y i ω j ∂μ)
    (hcov : ∀ i : Fin n, ∀ j k : Fin d,
      ∫ ω, X i ω j * X i ω k ∂μ = ∫ ω, Y i ω j * Y i ω k ∂μ)
    (hY_std : μ.map (fun ω => ∑ i : Fin n, Y i ω) = stdGaussian (EuclideanSpace ℝ (Fin d)))
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    |μ.real {ω | ∑ i : Fin n, X i ω ∈ A} - (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
      10 * (d : ℝ) ^ (1 / 4 : ℝ) * r + 2 * (d : ℝ) * σ ^ 2 / r ^ 2 +
        (5 / 6 : ℝ) * σ⁻¹ ^ 3 *
          ∑ i : Fin n, (∫ ω, ‖X i ω‖ ^ 3 ∂μ + ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set S_X : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ i : Fin n, X i ω
  set S_Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ i : Fin n, Y i ω
  set ε := γ.real {z | r / σ ≤ ‖z‖}
  set L := (5 / 6 : ℝ) * σ⁻¹ ^ 3 *
    ∑ i : Fin n, (∫ ω, ‖X i ω‖ ^ 3 ∂μ + ∫ ω, ‖Y i ω‖ ^ 3 ∂μ)
  have hSX_meas : Measurable S_X := Finset.measurable_sum _ fun i _ => hX_meas i
  have hSY_meas : Measurable S_Y := Finset.measurable_sum _ fun i _ => hY_meas i
  have hε : ε ≤ (d : ℝ) * σ ^ 2 / r ^ 2 := by
    have h1 := stdGaussian_norm_ge_le (d := d) (div_pos hr hσ)
    have h2 : (d : ℝ) / (r / σ) ^ 2 = (d : ℝ) * σ ^ 2 / r ^ 2 := by
      field_simp [hσ.ne', hr.ne']
    linarith
  have h_two : (d : ℝ) * σ ^ 2 / r ^ 2 + (d : ℝ) * σ ^ 2 / r ^ 2 =
      2 * (d : ℝ) * σ ^ 2 / r ^ 2 := by ring
  have hμA : μ.real {ω | S_X ω ∈ A} =
      ∫ ω, Set.indicator A (fun _ => (1 : ℝ)) (S_X ω) ∂μ := by
    have h_eq : (fun ω => Set.indicator A (fun _ => (1 : ℝ)) (S_X ω)) =
        Set.indicator (S_X ⁻¹' A) (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases h : S_X ω ∈ A <;> simp [h]
    rw [h_eq, integral_indicator (hA_meas.preimage hSX_meas), setIntegral_const, smul_eq_mul,
      mul_one]
    rfl
  have hA_int : Integrable (fun ω => Set.indicator A (fun _ => (1 : ℝ)) (S_X ω)) μ := by
    refine Integrable.of_bound
      ((measurable_const.indicator hA_meas).comp hSX_meas).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    by_cases h : S_X ω ∈ A <;> simp [h]
  have hrep : ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B →
      |∫ ω, gaussianSmooth B σ (S_X ω) ∂μ - ∫ x, gaussianSmooth B σ x ∂γ| ≤ L := by
    intro B hB
    have hmap : ∫ ω, gaussianSmooth B σ (S_Y ω) ∂μ = ∫ x, gaussianSmooth B σ x ∂γ := by
      rw [← hY_std,
        integral_map hSY_meas.aemeasurable (measurable_gaussianSmooth hB σ).aestronglyMeasurable]
    rw [← hmap]
    exact lindeberg_replacement_bound (B := 1)
      (measurable_gaussianSmooth hB σ)
      (fun x => abs_le.mpr ⟨by linarith [(gaussianSmooth_mem_Icc B σ x).1],
        (gaussianSmooth_mem_Icc B σ x).2⟩)
      (fun x h => gaussianSmooth_taylor_bound hB hσ x h)
      hX_meas hY_meas hind hX_int hY_int hmean hcov
  have h_int_smooth : ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B →
      Integrable (fun ω => gaussianSmooth B σ (S_X ω)) μ := by
    intro B hB
    refine Integrable.of_bound
      ((measurable_gaussianSmooth hB σ).comp hSX_meas).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(gaussianSmooth_mem_Icc B σ (S_X ω)).1],
      (gaussianSmooth_mem_Icc B σ (S_X ω)).2⟩
  have h_upper : μ.real {ω | S_X ω ∈ A} - γ.real A ≤
      10 * (d : ℝ) ^ (1 / 4 : ℝ) * r + 2 * (d : ℝ) * σ ^ 2 / r ^ 2 + L := by
    have h_meas_thick : MeasurableSet (Metric.thickening r A) :=
      Metric.isOpen_thickening.measurableSet
    have h1 : ∫ ω, Set.indicator A (fun _ => (1 : ℝ)) (S_X ω) ∂μ ≤
        (∫ ω, gaussianSmooth (Metric.thickening r A) σ (S_X ω) ∂μ) + ε := by
      calc
        ∫ ω, Set.indicator A (fun _ => (1 : ℝ)) (S_X ω) ∂μ
            ≤ ∫ ω, (gaussianSmooth (Metric.thickening r A) σ (S_X ω) + ε) ∂μ :=
          integral_mono hA_int ((h_int_smooth _ h_meas_thick).add (integrable_const ε))
            (fun ω => indicator_le_gaussianSmooth_thickening A hσ hr (S_X ω))
        _ = (∫ ω, gaussianSmooth (Metric.thickening r A) σ (S_X ω) ∂μ) + ε := by
          rw [integral_add (h_int_smooth _ h_meas_thick) (integrable_const ε), integral_const]
          simp
    have h2 := (abs_sub_le_iff.mp (hrep (Metric.thickening r A) h_meas_thick)).1
    have h3 : ∫ x, gaussianSmooth (Metric.thickening r A) σ x ∂γ ≤
        γ.real A + 10 * (d : ℝ) ^ (1 / 4 : ℝ) * r + (d : ℝ) * σ ^ 2 / r ^ 2 :=
      integral_gaussianSmooth_thickening_stdGaussian_le hA_conv hσ hr
    rw [hμA]
    linarith
  have h_lower : γ.real A - μ.real {ω | S_X ω ∈ A} ≤
      10 * (d : ℝ) ^ (1 / 4 : ℝ) * r + 2 * (d : ℝ) * σ ^ 2 / r ^ 2 + L := by
    have h_meas_inner : MeasurableSet (interior (innerShrinking A r)) :=
      isOpen_interior.measurableSet
    have h1 : (∫ ω, gaussianSmooth (interior (innerShrinking A r)) σ (S_X ω) ∂μ) - ε ≤
        ∫ ω, Set.indicator A (fun _ => (1 : ℝ)) (S_X ω) ∂μ := by
      calc
        (∫ ω, gaussianSmooth (interior (innerShrinking A r)) σ (S_X ω) ∂μ) - ε
            = ∫ ω, (gaussianSmooth (interior (innerShrinking A r)) σ (S_X ω) - ε) ∂μ := by
          rw [integral_sub (h_int_smooth _ h_meas_inner) (integrable_const ε), integral_const]
          simp
        _ ≤ ∫ ω, Set.indicator A (fun _ => (1 : ℝ)) (S_X ω) ∂μ :=
          integral_mono ((h_int_smooth _ h_meas_inner).sub (integrable_const ε)) hA_int
            (fun ω => gaussianSmooth_innerShrinking_le_indicator A hσ hr (S_X ω))
    have h2 := (abs_sub_le_iff.mp (hrep (interior (innerShrinking A r)) h_meas_inner)).2
    have h3 : γ.real A - 10 * (d : ℝ) ^ (1 / 4 : ℝ) * r - (d : ℝ) * σ ^ 2 / r ^ 2 ≤
        ∫ x, gaussianSmooth (interior (innerShrinking A r)) σ x ∂γ :=
      integral_gaussianSmooth_innerShrinking_stdGaussian_ge hA_conv hσ hr
    rw [hμA]
    linarith
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing
