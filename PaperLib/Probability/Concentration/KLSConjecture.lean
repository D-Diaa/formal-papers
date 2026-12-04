/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Covariance Operator Norm, Log-Concave Laws, and the Kannan–Lovász–Simonovits Conjecture

This module develops the covariance matrix, maximal unit-sphere directional variance, centered
trace lower bound, Brunn–Minkowski log-concave probability laws, uniform probability measures on
convex bodies, and the Kannan–Lovász–Simonovits (KLS) variance-to-Dirichlet conjecture on
finite-dimensional real inner product spaces, proved under standard Lean axioms:

1. **Variance, covariance matrix, and directional variance**: `ProbabilityTheory.measureVar`,
   `ProbabilityTheory.euclideanCovMatrix`, `ProbabilityTheory.directionalVar`, and
   `ProbabilityTheory.maxDirectionalVar` (`λ_μ = sup_{‖θ‖=1} V_μ(θ)`), together with nonnegativity
   and the centered orthonormal-basis Parseval trace lower bound
   `(finrank ℝ E)⁻¹ * ∫ ‖x‖^2 dμ ≤ maxDirectionalVar μ`.
2. **Log-concave probability measures and uniform laws on convex bodies**:
   `ProbabilityTheory.IsLogConcaveMeasure`, `ProbabilityTheory.IsAbsContLogConcaveProb`, and
   `ProbabilityTheory.uniformOnSet`, proving via Prékopa–Leindler that every convex measurable body
   `K ⊆ E` with `0 < volume K < ⊤` induces an absolutely continuous log-concave probability measure.
3. **The KLS variance inequality, open KLS conjecture, and explicit 1D witness**:
   `ProbabilityTheory.SatisfiesKLSInequality`, `ProbabilityTheory.KLSConjecture`, and the sharp
   one-dimensional verification `satisfiesKLSInequality_uniformOnSet_Icc` on `[-1, 1]` with
   `maxDirectionalVar (uniformOnSet (Icc (-1 : ℝ) 1)) = 1 / 3` and constant `C = 4`.

## Main declarations

* `ProbabilityTheory.measureVar`, `ProbabilityTheory.euclideanCovMatrix`,
  `ProbabilityTheory.directionalVar`,
  `ProbabilityTheory.maxDirectionalVar`, `ProbabilityTheory.trace_div_finrank_le_maxDirectionalVar`.
* `ProbabilityTheory.IsLogConcaveMeasure`, `ProbabilityTheory.IsAbsContLogConcaveProb`,
  `ProbabilityTheory.uniformOnSet`, `ProbabilityTheory.isAbsContLogConcaveProb_uniformOnSet`.
* `ProbabilityTheory.SatisfiesKLSInequality`, `ProbabilityTheory.KLSConjecture`,
  `ProbabilityTheory.maxDirectionalVar_uniformOnSet_Icc`,
  `ProbabilityTheory.satisfiesKLSInequality_uniformOnSet_Icc`.

## References

* R. Kannan, L. Lovász, M. Simonovits, *Isoperimetric problems for convex bodies and a localization
  lemma*, Discrete Comput. Geom. 13 (1995), 541–579.
* D. Alonso-Gutiérrez, J. Bastero, *Approaching the Kannan–Lovász–Simonovits and Variance
  Conjectures*, Lecture Notes in Mathematics 2131, Springer, 2015.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Variance, Covariance Matrix, Directional Variance, and Centered Trace Lower Bound -/

/-- Bochner variance `Var_μ(f) = ∫ (f x - ∫ f dμ)^2 dμ` of a real-valued observable `f`. -/
def measureVar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ

/-- Definitional expansion of `ProbabilityTheory.measureVar`. -/
theorem measureVar_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    measureVar μ f = ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := rfl

theorem measureVar_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ measureVar μ f :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem measureVar_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) : measureVar μ (fun _ ↦ c) = 0 := by
  simp [measureVar]

/-- Second-moment decomposition `Var_μ(f) = ∫ f^2 dμ - (∫ f dμ)^2` for a probability measure. -/
theorem measureVar_eq_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    measureVar μ f = (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  let m : ℝ := ∫ y, f y ∂μ
  have hsub : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ := hf2.sub (hf.const_mul (2 * m))
  have hexp : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
    ext x; ring
  rw [measureVar_def, show (∫ y, f y ∂μ) = m from rfl, hexp,
    integral_add hsub (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, m]; ring

/-- Variational bound `Var_μ(f) ≤ ∫ (f x - c)^2 dμ` for any reference shift `c : ℝ`. -/
theorem measureVar_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (c : ℝ) :
    measureVar μ f ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  let m : ℝ := ∫ y, f y ∂μ
  have h1 : (fun x ↦ (f x - c) ^ 2) =
      fun x ↦ ((f x - m) ^ 2 + 2 * (m - c) * (f x - m)) + (m - c) ^ 2 := by ext x; ring
  have hint_var : Integrable (fun x ↦ (f x - m) ^ 2) μ := by
    have hsub : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ := hf2.sub (hf.const_mul (2 * m))
    rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 by ext; ring]
    exact hsub.add (integrable_const (m ^ 2))
  have hint_lin : Integrable (fun x ↦ 2 * (m - c) * (f x - m)) μ :=
    (hf.sub (integrable_const m)).const_mul (2 * (m - c))
  have hint_sum : Integrable (fun x ↦ (f x - m) ^ 2 + 2 * (m - c) * (f x - m)) μ :=
    hint_var.add hint_lin
  rw [h1, integral_add hint_sum (integrable_const ((m - c) ^ 2)),
    integral_add hint_var hint_lin, integral_const_mul,
    integral_sub hf (integrable_const m), integral_const, integral_const]
  simp only [probReal_univ, one_smul]
  have hm_eq : ∫ x, f x ∂μ = m := rfl
  have hmv : ∫ x, (f x - m) ^ 2 ∂μ = measureVar μ f := rfl
  rw [hm_eq, hmv]
  nlinarith [sq_nonneg (m - c)]

/-- Covariance matrix `Cov(μ)_{i,j} = ∫ x_i x_j dμ - (∫ x_i dμ)(∫ x_j dμ)` on `ℝ^d`. -/
def euclideanCovMatrix {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (∫ x, x i * x j ∂μ) - (∫ x, x i ∂μ) * (∫ x, x j ∂μ)

/-- Definitional expansion of `ProbabilityTheory.euclideanCovMatrix`. -/
theorem euclideanCovMatrix_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    euclideanCovMatrix μ =
      Matrix.of fun i j ↦ (∫ x, x i * x j ∂μ) - (∫ x, x i ∂μ) * (∫ x, x j ∂μ) := rfl

@[simp]
theorem euclideanCovMatrix_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    euclideanCovMatrix μ i j = (∫ x, x i * x j ∂μ) - (∫ x, x i ∂μ) * (∫ x, x j ∂μ) := rfl

theorem isHermitian_euclideanCovMatrix {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (euclideanCovMatrix μ).IsHermitian := by
  ext i j; simp [euclideanCovMatrix, mul_comm]

/-- Directional variance `V_μ(v) = ∫ ⟪v, x⟫^2 dμ - (∫ ⟪v, x⟫ dμ)^2` along `v ∈ E`. -/
def directionalVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (v : E) : ℝ :=
  (∫ x, ⟪v, x⟫ ^ 2 ∂μ) - (∫ x, ⟪v, x⟫ ∂μ) ^ 2

/-- Definitional expansion of `ProbabilityTheory.directionalVar`. -/
theorem directionalVar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (v : E) :
    directionalVar μ v = (∫ x, ⟪v, x⟫ ^ 2 ∂μ) - (∫ x, ⟪v, x⟫ ∂μ) ^ 2 := rfl

/-- Maximal unit-sphere directional variance `λ_μ = sup_{θ ∈ S(E)} V_μ(θ)`. -/
def maxDirectionalVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : ℝ :=
  sSup ((directionalVar μ) '' Metric.sphere (0 : E) 1)

/-- Definitional expansion of `ProbabilityTheory.maxDirectionalVar`. -/
theorem maxDirectionalVar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    maxDirectionalVar μ = sSup ((directionalVar μ) '' Metric.sphere (0 : E) 1) := rfl

section InnerProductSpaceBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
private lemma integrable_id_of_sq [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    Integrable (id : E → E) μ := by
  refine ((integrable_const (1 : ℝ)).add hx2).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  dsimp only [id_eq, Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1)]

private lemma integrable_inner_of_sq [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) (v : E) :
    Integrable (fun x : E ↦ ⟪v, x⟫) μ :=
  (innerSL ℝ v).integrable_comp (integrable_id_of_sq hx2)

private lemma integrable_inner_sq_of_sq {μ : Measure E}
    (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) (v : E) :
    Integrable (fun x : E ↦ ⟪v, x⟫ ^ 2) μ := by
  refine (hx2.const_mul (‖v‖ ^ 2)).mono'
    (((innerSL ℝ v).continuous.pow 2).measurable.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := abs_real_inner_le_norm v x
  calc ⟪v, x⟫ ^ 2 = |⟪v, x⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖v‖ * ‖x‖) ^ 2 := by nlinarith [abs_nonneg ⟪v, x⟫]
    _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring

/-- Identification `directionalVar μ v = measureVar μ (fun x ↦ ⟪v, x⟫)` under `L^2(μ)`. -/
theorem directionalVar_eq_measureVar [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) (v : E) :
    directionalVar μ v = measureVar μ (fun x ↦ ⟪v, x⟫) :=
  (measureVar_eq_sub μ (integrable_inner_of_sq hx2 v) (integrable_inner_sq_of_sq hx2 v)).symm

/-- Nonnegativity `0 ≤ directionalVar μ v` for every square-integrable probability measure. -/
theorem directionalVar_nonneg [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) (v : E) :
    0 ≤ directionalVar μ v := by
  rw [directionalVar_eq_measureVar hx2 v]
  exact measureVar_nonneg μ _

theorem bddAbove_directionalVar_sphere {μ : Measure E}
    (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    BddAbove ((directionalVar μ) '' Metric.sphere (0 : E) 1) := by
  refine ⟨∫ x, ‖x‖ ^ 2 ∂μ, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := by simpa using hv
  calc directionalVar μ v
      ≤ ∫ x, ⟪v, x⟫ ^ 2 ∂μ := by rw [directionalVar_def]; linarith [sq_nonneg (∫ x, ⟪v, x⟫ ∂μ)]
    _ ≤ ∫ x, ‖x‖ ^ 2 ∂μ := by
        refine integral_mono (integrable_inner_sq_of_sq hx2 v) hx2 fun x ↦ ?_
        have hcs := abs_real_inner_le_norm v x
        rw [hv1, one_mul] at hcs
        calc ⟪v, x⟫ ^ 2 = |⟪v, x⟫| ^ 2 := (sq_abs _).symm
          _ ≤ ‖x‖ ^ 2 := by nlinarith [abs_nonneg ⟪v, x⟫, norm_nonneg x]

/-- Nonnegativity `0 ≤ maxDirectionalVar μ` when `dim_ℝ E ≥ 1`. -/
theorem maxDirectionalVar_nonneg [FiniteDimensional ℝ E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hd : 1 ≤ Module.finrank ℝ E) (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    0 ≤ maxDirectionalVar μ := by
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  have hb_mem : b i₀ ∈ Metric.sphere (0 : E) 1 := by simp [b.orthonormal.1 i₀]
  exact (directionalVar_nonneg hx2 (b i₀)).trans
    (le_csSup (bddAbove_directionalVar_sphere hx2) ⟨b i₀, hb_mem, rfl⟩)

/-- **Centered Trace Lower Bound**: if `∫ x dμ = 0` and `dim_ℝ E ≥ 1`, then
`(dim_ℝ E)⁻¹ * ∫ ‖x‖^2 dμ ≤ maxDirectionalVar μ`. -/
theorem trace_div_finrank_le_maxDirectionalVar [FiniteDimensional ℝ E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hd : 1 ≤ Module.finrank ℝ E)
    (hx2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) (hcent : ∫ x, x ∂μ = 0) :
    (Module.finrank ℝ E : ℝ)⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ) ≤ maxDirectionalVar μ := by
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmean0 : ∀ i : Fin d, ∫ x, ⟪b i, x⟫ ∂μ = 0 := fun i ↦ by
    have hcomm := (innerSL ℝ (b i)).integral_comp_comm (integrable_id_of_sq hx2)
    simpa [hcent] using hcomm
  have hparseval : (∫ x, ‖x‖ ^ 2 ∂μ) = ∑ i : Fin d, directionalVar μ (b i) := by
    have hpt : (fun x : E ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ⟪b i, x⟫ ^ 2 := by
      ext x; exact (b.sum_sq_inner_right x).symm
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ integrable_inner_sq_of_sq hx2 (b i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [directionalVar_def, hmean0 i]; ring
  have hle_each : ∀ i : Fin d, directionalVar μ (b i) ≤ maxDirectionalVar μ := fun i ↦
    le_csSup (bddAbove_directionalVar_sphere hx2)
      ⟨b i, by simp [b.orthonormal.1 i], rfl⟩
  have hsum_le : (∫ x, ‖x‖ ^ 2 ∂μ) ≤ (d : ℝ) * maxDirectionalVar μ := by
    rw [hparseval]
    calc ∑ i : Fin d, directionalVar μ (b i)
        ≤ ∑ _i : Fin d, maxDirectionalVar μ := Finset.sum_le_sum fun i _ ↦ hle_each i
      _ = (d : ℝ) * maxDirectionalVar μ := by simp
  calc (d : ℝ)⁻¹ * (∫ x, ‖x‖ ^ 2 ∂μ)
      ≤ (d : ℝ)⁻¹ * ((d : ℝ) * maxDirectionalVar μ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hd_pos.le)
    _ = maxDirectionalVar μ := inv_mul_cancel_left₀ hd_pos.ne' _

end InnerProductSpaceBounds

/-! ### 2. Log-Concave Probability Measures and Uniform Laws on Convex Bodies -/

/-- Brunn–Minkowski log-concavity of a Borel measure `μ` on a real module `E`:
`μ(A)^(1 - θ) * μ(B)^θ ≤ μ((1 - θ) • A + θ • B)` for all `θ ∈ (0, 1)`. -/
def IsLogConcaveMeasure {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  ∀ ⦃θ : ℝ⦄, 0 < θ → θ < 1 → ∀ ⦃A B : Set E⦄,
    MeasurableSet A → MeasurableSet B → MeasurableSet ((1 - θ) • A + θ • B) →
    (μ A) ^ (1 - θ) * (μ B) ^ θ ≤ μ ((1 - θ) • A + θ • B)

/-- Definitional expansion of `ProbabilityTheory.IsLogConcaveMeasure`. -/
theorem isLogConcaveMeasure_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) :
    IsLogConcaveMeasure μ ↔
      ∀ ⦃θ : ℝ⦄, 0 < θ → θ < 1 → ∀ ⦃A B : Set E⦄,
        MeasurableSet A → MeasurableSet B → MeasurableSet ((1 - θ) • A + θ • B) →
        (μ A) ^ (1 - θ) * (μ B) ^ θ ≤ μ ((1 - θ) • A + θ • B) := Iff.rfl

/-- Every measure satisfying Prékopa–Leindler on `(0, 1)` is log-concave. -/
theorem IsLogConcaveMeasure.of_hasPrekopaLeindler {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] {μ : Measure E}
    (hPL : ∀ θ : ℝ, 0 < θ → θ < 1 → μ.HasPrekopaLeindler θ) :
    IsLogConcaveMeasure μ := by
  intro θ hθ0 hθ1 A B hA hB hAB
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hind := (Measure.hasPrekopaLeindler_def μ θ).mp (hPL θ hθ0 hθ1)
    (f := A.indicator 1) (g := B.indicator 1) (h := ((1 - θ) • A + θ • B).indicator 1)
    (measurable_one.indicator hA) (measurable_one.indicator hB) (measurable_one.indicator hAB)
    fun x y ↦ by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · have hmem : (1 - θ) • x + θ • y ∈ (1 - θ) • A + θ • B :=
            Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
          simp [hx, hy, hmem]
        · simp [hy, ENNReal.zero_rpow_of_pos hθ0]
      · simp [hx, ENNReal.zero_rpow_of_pos h1θ]
  simpa [lintegral_indicator_one hA, lintegral_indicator_one hB, lintegral_indicator_one hAB]
    using hind

/-- An absolutely continuous log-concave Borel probability measure on `E`. -/
def IsAbsContLogConcaveProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ (μ ≪ (volume : Measure E)) ∧ IsLogConcaveMeasure μ

/-- Definitional expansion of `ProbabilityTheory.IsAbsContLogConcaveProb`. -/
theorem isAbsContLogConcaveProb_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    IsAbsContLogConcaveProb μ ↔
      IsProbabilityMeasure μ ∧ (μ ≪ (volume : Measure E)) ∧ IsLogConcaveMeasure μ := Iff.rfl

/-- Normalized uniform probability measure `(volume K)⁻¹ • volume.restrict K` on `K ⊆ E`. -/
def uniformOnSet {E : Type*} [MeasureSpace E] (K : Set E) : Measure E :=
  (volume K)⁻¹ • volume.restrict K

/-- Definitional expansion of `ProbabilityTheory.uniformOnSet`. -/
theorem uniformOnSet_def {E : Type*} [MeasureSpace E] (K : Set E) :
    uniformOnSet K = (volume K)⁻¹ • volume.restrict K := rfl

theorem isProbabilityMeasure_uniformOnSet {E : Type*} [MeasureSpace E]
    {K : Set E} (hpos : 0 < volume K) (hfin : volume K < ⊤) :
    IsProbabilityMeasure (uniformOnSet K) := by
  refine ⟨?_⟩
  rw [uniformOnSet_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hfin.ne]

/-- **Brunn–Minkowski Log-Concavity of Uniform Laws on Convex Bodies**: for any convex measurable
set `K ⊆ E` with `0 < volume K < ⊤`, `uniformOnSet K` is an absolutely continuous log-concave
probability measure. -/
theorem isAbsContLogConcaveProb_uniformOnSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hpos : 0 < volume K) (hfin : volume K < ⊤) :
    IsAbsContLogConcaveProb (uniformOnSet K) := by
  refine ⟨isProbabilityMeasure_uniformOnSet hpos hfin, ?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    rw [uniformOnSet_def, smul_apply, Measure.restrict_apply' hK_meas,
      measure_mono_null inter_subset_left hs0, smul_zero]
  · refine IsLogConcaveMeasure.of_hasPrekopaLeindler fun θ hθ0 hθ1 ↦ ?_
    exact ((Measure.hasPrekopaLeindler_of_isAddHaarMeasure (volume : Measure E) hθ0.le hθ1.le
      |>.restrict hθ0.le hθ1.le hK_meas hK_conv).smul hθ0.le hθ1.le (volume K)⁻¹)

/-! ### 3. The KLS Variance Inequality, Open Conjecture, and One-Dimensional Witness -/

/-- A probability measure `μ` on `E` satisfies the **KLS variance inequality** with constant `C`
if `Var_μ(f) ≤ C * λ_μ * ∫ ‖∇f‖^2 dμ` for every smooth `f ∈ C^∞(E, ℝ)` in `H^1(μ)`. -/
def SatisfiesKLSInequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (C : ℝ) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ ∞ f →
    Integrable (fun x ↦ f x ^ 2) μ →
    Integrable (fun x ↦ ‖gradient f x‖ ^ 2) μ →
    measureVar μ f ≤ C * maxDirectionalVar μ * ∫ x, ‖gradient f x‖ ^ 2 ∂μ

/-- Definitional expansion of `ProbabilityTheory.SatisfiesKLSInequality`. -/
theorem satisfiesKLSInequality_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (C : ℝ) :
    SatisfiesKLSInequality μ C ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f →
        Integrable (fun x ↦ f x ^ 2) μ →
        Integrable (fun x ↦ ‖gradient f x‖ ^ 2) μ →
        measureVar μ f ≤ C * maxDirectionalVar μ * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := Iff.rfl

/-- **The Kannan–Lovász–Simonovits (KLS) Conjecture**: there exists a universal constant `C > 0`
such that for all `d ≥ 1` and every absolutely continuous log-concave probability measure `μ` on
`ℝ^d`, `μ` satisfies the KLS variance inequality with constant `C`. -/
def KLSConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsAbsContLogConcaveProb μ → SatisfiesKLSInequality μ C

/-- Definitional expansion of `ProbabilityTheory.KLSConjecture`. -/
theorem klsConjecture_def :
    KLSConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
        ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
          IsAbsContLogConcaveProb μ → SatisfiesKLSInequality μ C := Iff.rfl

private lemma volume_Icc_neg_one_one : volume (Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]; norm_num

private lemma integral_uniformOnSet_Icc (g : ℝ → ℝ) :
    (∫ x, g x ∂(uniformOnSet (Icc (-1 : ℝ) 1))) = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, g x := by
  rw [uniformOnSet_def, volume_Icc_neg_one_one, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, inv_eq_one_div,
    intervalIntegral.integral_of_le (by norm_num), restrict_Ioc_eq_restrict_Icc]

/-- Exact maximal directional variance `λ_μ = 1 / 3` for the uniform law on `[-1, 1]`. -/
theorem maxDirectionalVar_uniformOnSet_Icc :
    maxDirectionalVar (uniformOnSet (Icc (-1 : ℝ) 1)) = 1 / 3 := by
  have himg : ((directionalVar (uniformOnSet (Icc (-1 : ℝ) 1))) '' Metric.sphere (0 : ℝ) 1) =
      {1 / 3} := by
    ext y; simp only [mem_image, Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs,
      mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ⟨1, by norm_num, ?_⟩⟩
    · rintro ⟨v, hv, rfl⟩
      have hv2 : v ^ 2 = 1 := by
        rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
      rw [directionalVar_def, integral_uniformOnSet_Icc, integral_uniformOnSet_Icc]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsq : (fun x : ℝ ↦ (x * v) ^ 2) = fun x ↦ x ^ 2 := by
        ext x; calc (x * v) ^ 2 = x ^ 2 * v ^ 2 := by ring
          _ = x ^ 2 := by rw [hv2, mul_one]
      have hlin : (∫ x in (-1 : ℝ)..1, x * v) = 0 := by
        rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
      rw [hsq, integral_pow, hlin]; norm_num
    · rw [hy, directionalVar_def, integral_uniformOnSet_Icc, integral_uniformOnSet_Icc]
      simp only [RCLike.inner_apply, conj_trivial, mul_one, integral_pow, integral_id]; norm_num
  rw [maxDirectionalVar_def, himg, csSup_singleton]

/-- **One-Dimensional KLS Witness**: the uniform probability measure on `[-1, 1] ⊆ ℝ` satisfies
`SatisfiesKLSInequality` with explicit constant `C = 4`. -/
theorem satisfiesKLSInequality_uniformOnSet_Icc :
    SatisfiesKLSInequality (uniformOnSet (Icc (-1 : ℝ) 1)) 4 := by
  let μ := uniformOnSet (Icc (-1 : ℝ) 1)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOnSet (by rw [volume_Icc_neg_one_one]; norm_num)
      (by rw [volume_Icc_neg_one_one]; exact ENNReal.ofNat_lt_top)
  intro f hf hf2 _hg2
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdf2_cont : Continuous (fun t ↦ (deriv f t) ^ 2) := hcont_df.pow 2
  have hf_int : Integrable f μ := by
    refine ((integrable_const (1 : ℝ)).add hf2).mono' hcont_f.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    rcases abs_cases (f x) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  have hvar_le : measureVar μ f ≤ (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (f x - f 0) ^ 2 :=
    (measureVar_le_integral_sub_sq μ hf_int hf2 (f 0)).trans_eq (integral_uniformOnSet_Icc _)
  let J : ℝ := ∫ t in (-1 : ℝ)..1, (deriv f t) ^ 2
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, (f x - f 0) ^ 2 ≤ |x| * J := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · let a : ℝ := min 0 x
      let b : ℝ := max 0 x
      have hab : a < b := min_lt_max.mpr hx0.symm
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba_abs : b - a = |x| := by
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · simp [a, b, min_eq_right hlt.le, max_eq_left hlt.le, abs_of_neg hlt]
        · simp [a, b, min_eq_left hgt.le, max_eq_right hgt.le, abs_of_pos hgt]
      have hsq_eq : (f x - f 0) ^ 2 = (f b - f a) ^ 2 := by
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · simp only [a, b, min_eq_right hlt.le, max_eq_left hlt.le]; ring
        · simp only [a, b, min_eq_left hgt.le, max_eq_right hgt.le]
      have hftc : ∫ t in a..b, deriv f t = f b - f a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hf.differentiable (by simp)).differentiableAt.hasDerivAt)
          (hcont_df.intervalIntegrable a b)
      let c : ℝ := (f b - f a) / (b - a)
      have hcs0 : 0 ≤ ∫ t in a..b, (deriv f t - c) ^ 2 :=
        intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
      have hexp : (fun t : ℝ ↦ (deriv f t - c) ^ 2) =
          fun t ↦ ((deriv f t) ^ 2 - 2 * c * deriv f t) + c ^ 2 := by ext t; ring
      have hdf_ii : IntervalIntegrable (deriv f) volume a b := hcont_df.intervalIntegrable a b
      have hdf2_ii : IntervalIntegrable (fun t ↦ (deriv f t) ^ 2) volume a b :=
        hdf2_cont.intervalIntegrable a b
      have hsub_ii : IntervalIntegrable (fun t ↦ (deriv f t) ^ 2 - 2 * c * deriv f t) volume a b :=
        hdf2_ii.sub (hdf_ii.const_mul (2 * c))
      rw [hexp, intervalIntegral.integral_add hsub_ii intervalIntegrable_const,
        intervalIntegral.integral_sub hdf2_ii (hdf_ii.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hftc,
        smul_eq_mul] at hcs0
      have hcs1 : (f b - f a) ^ 2 / (b - a) ≤ ∫ t in a..b, (deriv f t) ^ 2 := by
        have hid : 2 * c * (f b - f a) - (b - a) * c ^ 2 = (f b - f a) ^ 2 / (b - a) := by
          dsimp only [c]; field_simp [hba_pos.ne']; ring
        linarith
      have hcs2 : (f b - f a) ^ 2 ≤ (b - a) * ∫ t in a..b, (deriv f t) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcs1 hba_pos.le
        rwa [mul_div_cancel₀ _ hba_pos.ne'] at this
      have ha_ge : -1 ≤ a := le_min (by norm_num) hx.1
      have hb_le : b ≤ 1 := max_le (by norm_num) hx.2
      have hsub_J : (∫ t in a..b, (deriv f t) ^ 2) ≤ J := by
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hdf2_cont.intervalIntegrable (μ := volume) (-1) a) hdf2_ii
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hdf2_cont.intervalIntegrable (μ := volume) (-1) b)
          (hdf2_cont.intervalIntegrable (μ := volume) b 1)
        have h1_nn : 0 ≤ ∫ t in (-1 : ℝ)..a, (deriv f t) ^ 2 :=
          intervalIntegral.integral_nonneg ha_ge fun _ _ ↦ sq_nonneg _
        have h2_nn : 0 ≤ ∫ t in b..1, (deriv f t) ^ 2 :=
          intervalIntegral.integral_nonneg hb_le fun _ _ ↦ sq_nonneg _
        linarith
      rw [hsq_eq]
      calc (f b - f a) ^ 2 ≤ (b - a) * ∫ t in a..b, (deriv f t) ^ 2 := hcs2
        _ ≤ |x| * J := by rw [hba_abs]; exact mul_le_mul_of_nonneg_left hsub_J (abs_nonneg x)
  have hint_bound : (∫ x in (-1 : ℝ)..1, (f x - f 0) ^ 2) ≤ J := by
    have hmono : (∫ x in (-1 : ℝ)..1, (f x - f 0) ^ 2) ≤ ∫ x in (-1 : ℝ)..1, |x| * J :=
      intervalIntegral.integral_mono_on (by norm_num)
        (((hcont_f.sub continuous_const).pow 2).intervalIntegrable (μ := volume) (-1) 1)
        ((continuous_abs.mul continuous_const).intervalIntegrable (μ := volume) (-1) 1) hpt
    have habs_int : (∫ x in (-1 : ℝ)..1, |x|) = 1 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (μ := volume) (-1) 0)
        (continuous_abs.intervalIntegrable (μ := volume) 0 1)]
      have hneg : (∫ x in (-1 : ℝ)..0, |x|) = ∫ x in (-1 : ℝ)..0, -x :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by norm_num)] at hx; exact abs_of_nonpos hx.2
      have hpos : (∫ x in (0 : ℝ)..1, |x|) = ∫ x in (0 : ℝ)..1, x :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by norm_num)] at hx; exact abs_of_nonneg hx.1
      rw [hneg, hpos, intervalIntegral.integral_neg, integral_id, integral_id]; norm_num
    simpa [intervalIntegral.integral_mul_const, habs_int] using hmono
  have hgrad_eq : (∫ x, ‖gradient f x‖ ^ 2 ∂μ) = (1 / 2 : ℝ) * J := by
    rw [integral_uniformOnSet_Icc]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
  rw [maxDirectionalVar_uniformOnSet_Icc, hgrad_eq]
  linarith

end ProbabilityTheory
