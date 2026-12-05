/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.PolydiscDirichletSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Polydisc Weighted Bergman Spaces and Bergman–Dirichlet Identifications

This module develops normalized weighted polydisc probability measures, a general product-measure
Parseval engine on polydisc dilations, the Hilbert space `Complex.PolydiscWeightedBergmanSpace β`
for `∀ i, -1 < β i`, and its continuous linear equivalence with `Complex.PolydiscDirichletSpace α`
for `∀ i, α i < 0`:

1. **Weighted area probability measures**: `Complex.weightedDiskProbMeasure`,
   `Complex.polydiscWeightedAreaMeasure`, monomial orthogonality, and product Fubini.
2. **Product Parseval engine**: `Complex.hasSum_norm_sq_dilate_pi` for arbitrary probability
   product measures supported on `closedBall 0 1` with orthogonal monomials.
3. **Polydisc weighted Bergman spaces**: `Complex.PolydiscWeightedBergmanSpace`, Hilbert space
   structure, Parseval identity `hasSum_norm_sq`, `memLp_of_summable_bergman`, Wendel/Gamma
   comparability `exists_bounds_bergmanMonomialWeight`, `equivWeightedBergman`, and 1D bridge
   `equivDiskWeightedBergmanTwo`.

## Main declarations

* `Complex.weightedDiskProbMeasure`, `Complex.polydiscWeightedAreaMeasure`,
  `Complex.hasSum_norm_sq_dilate_pi`, `Complex.PolydiscWeightedBergmanSpace`,
  `Complex.PolydiscWeightedBergmanSpace.hasSum_norm_sq`,
  `Complex.PolydiscWeightedBergmanSpace.memLp_of_summable_bergman`,
  `Complex.PolydiscDirichletSpace.exists_bounds_bergmanMonomialWeight`,
  `Complex.PolydiscDirichletSpace.equivWeightedBergman`,
  `Complex.PolydiscDirichletSpace.equivDiskWeightedBergmanTwo`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

/-! ### Section 1: Weighted Area Probability Measures -/

section WeightedAreaMeasures

/-- Normalized weighted disc area measure on `ℂ`, coinciding with
`ENNReal.ofReal (β + 1) • weightedDiskAreaMeasure β` when `-1 < β`. -/
def weightedDiskProbMeasure (β : ℝ) : Measure ℂ :=
  (Real.toNNReal (if -1 < β then β + 1 else 1)) • weightedDiskAreaMeasure β

theorem weightedDiskProbMeasure_def (β : ℝ) :
    weightedDiskProbMeasure β =
      (Real.toNNReal (if -1 < β then β + 1 else 1)) • weightedDiskAreaMeasure β := rfl

private lemma sigmaFinite_weightedDiskAreaMeasure (β : ℝ) :
    SigmaFinite (weightedDiskAreaMeasure β) := by
  rw [weightedDiskAreaMeasure_def]; infer_instance

instance instSigmaFiniteWeightedDiskProbMeasure (β : ℝ) :
    SigmaFinite (weightedDiskProbMeasure β) := by
  have := sigmaFinite_weightedDiskAreaMeasure β
  rw [weightedDiskProbMeasure_def]; infer_instance

/-- For `-1 < β`, `weightedDiskProbMeasure β` equals
`ENNReal.ofReal (β + 1) • weightedDiskAreaMeasure β`. -/
theorem weightedDiskProbMeasure_eq_of_gt {β : ℝ} (hβ : -1 < β) :
    weightedDiskProbMeasure β = ENNReal.ofReal (β + 1) • weightedDiskAreaMeasure β := by
  rw [weightedDiskProbMeasure_def]; split_ifs
  rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]
  congr 2; ext; simp [Real.coe_toNNReal _ (by linarith : 0 ≤ β + 1)]

/-- For `-1 < β`, `Complex.weightedDiskProbMeasure β` is a probability measure. -/
theorem isProbabilityMeasure_weightedDiskProbMeasure {β : ℝ} (hβ : -1 < β) :
    IsProbabilityMeasure (weightedDiskProbMeasure β) := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  refine ⟨?_⟩
  rw [weightedDiskProbMeasure_eq_of_gt hβ, _root_.smul_apply, smul_eq_mul,
    weightedDiskAreaMeasure_univ, ← ENNReal.ofReal_mul (by linarith),
    mul_one_div_cancel (by linarith : β + 1 ≠ 0), ENNReal.ofReal_one]

/-- For `-1 < β`, `Complex.weightedDiskProbMeasure β` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_weightedDiskProbMeasure {β : ℝ} (hβ : -1 < β) :
    ∀ᵐ z ∂weightedDiskProbMeasure β, z ∈ ball (0 : ℂ) 1 := by
  rw [weightedDiskProbMeasure_eq_of_gt hβ, ae_iff, _root_.smul_apply, smul_eq_mul,
    ae_iff.mp (ae_mem_ball_weightedDiskAreaMeasure β), mul_zero]

private lemma integrable_weightedDiskProbMeasure_of_bounded {β : ℝ} (hβ : -1 < β)
    {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) {C : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ C) :
    Integrable g (weightedDiskProbMeasure β) := by
  have : IsProbabilityMeasure (weightedDiskProbMeasure β) :=
    isProbabilityMeasure_weightedDiskProbMeasure hβ
  have hmeas : AEStronglyMeasurable g (weightedDiskProbMeasure β) := by
    rw [weightedDiskProbMeasure_eq_of_gt hβ]
    exact (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hg).smul_measure _
  exact Integrable.of_bound hmeas C ((ae_mem_ball_weightedDiskProbMeasure hβ).mono hC)

/-- Monomial orthogonality and exact $L^2$ norm on `Complex.weightedDiskProbMeasure β`
for `-1 < β`. -/
theorem integral_star_pow_mul_pow_weightedDiskProbMeasure {β : ℝ} (hβ : -1 < β) (j k : ℕ) :
    ∫ z : ℂ, star (z ^ j) * z ^ k ∂weightedDiskProbMeasure β =
      if j = k then
        ((Real.Gamma ((k : ℝ) + 1) * Real.Gamma (β + 2) /
          Real.Gamma ((k : ℝ) + β + 2) : ℝ) : ℂ)
      else 0 := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have hβ1 : 0 < β + 1 := by linarith
  have hint_prob : Integrable (fun z : ℂ ↦ star (z ^ j) * z ^ k) (weightedDiskProbMeasure β) :=
    integrable_weightedDiskProbMeasure_of_bounded hβ (by fun_prop) (C := 1) fun z hz ↦ by
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      rw [norm_mul, norm_star, norm_pow, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) hz1)).trans (pow_le_one₀ (norm_nonneg _) hz1)
  have hint_area : Integrable (fun z : ℂ ↦ star (z ^ j) * z ^ k) (weightedDiskAreaMeasure β) := by
    rw [weightedDiskProbMeasure_eq_of_gt hβ] at hint_prob
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hβ1).ne' ENNReal.ofReal_ne_top).mp
      hint_prob
  rw [weightedDiskProbMeasure_eq_of_gt hβ, integral_smul_measure,
    ENNReal.toReal_ofReal hβ1.le, Complex.real_smul,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint_area]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hmon := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := β) j
    have hint_mon2 : Integrable (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 β j z‖ ^ 2)
        (weightedDiskAreaMeasure β) := by
      simpa only [Real.rpow_two] using
        (DiskWeightedBergmanSpace.monomial 2 β j).integrable_norm_rpow
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
        (DiskWeightedBergmanSpace.monomial 2 β j).integrable_norm_rpow] at hmon
    have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
        (2 * r * (1 - r ^ 2) ^ β) •
          Real.circleAverage (fun z : ℂ ↦ star (z ^ j) * z ^ j) 0 r =
        Complex.ofRealCLM (2 * r * (1 - r ^ 2) ^ β *
          Real.circleAverage (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 β j z‖ ^ 2)
            0 r) := fun r ⟨hr0, hr1⟩ ↦ by
      have h1 : Real.circleAverage (fun z : ℂ ↦ star (z ^ j) * z ^ j) 0 r =
          Complex.ofRealCLM (Real.circleAverage (fun z : ℂ ↦ ‖z ^ j‖ ^ 2) 0 r) := by
        rw [Real.circleAverage_congr_sphere fun z _ ↦ by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]]
        exact Complex.ofRealCLM.circleAverage_comp_comm
          ((by fun_prop : Continuous fun z : ℂ ↦ ‖z ^ j‖ ^ 2).continuousOn.circleIntegrable')
      have h2 : Real.circleAverage (fun z : ℂ ↦ ‖z ^ j‖ ^ 2) 0 r =
          Real.circleAverage (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 β j z‖ ^ 2) 0 r :=
        Real.circleAverage_congr_sphere fun z hz ↦ by
          have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
          simp [mem_ball_zero_iff.mpr (hzn.symm ▸ hr1)]
      rw [h1, h2, Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
        ← Complex.ofReal_mul]
    have hcomp :
        (∫ r in Ioo (0 : ℝ) 1, Complex.ofRealCLM (2 * r * (1 - r ^ 2) ^ β *
          Real.circleAverage (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 β j z‖ ^ 2)
            0 r)) =
        Complex.ofRealCLM (∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β *
          Real.circleAverage (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 β j z‖ ^ 2)
            0 r) :=
      Complex.ofRealCLM.integral_comp_comm (integrableOn_radial_circleAverage_weighted hint_mon2)
    have hmon2 : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β *
        Real.circleAverage (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 β j z‖ ^ 2) 0 r =
        Real.Gamma ((j : ℝ) * 2 / 2 + 1) * Real.Gamma (β + 1) /
          Real.Gamma ((j : ℝ) * 2 / 2 + β + 2) := by
      simpa only [Real.rpow_two] using hmon
    rw [setIntegral_congr_fun measurableSet_Ioo havg, hcomp, Complex.ofRealCLM_apply,
      ← Complex.ofReal_mul, hmon2]
    norm_cast
    push_cast
    rw [show β + 2 = (β + 1) + 1 by ring, Real.Gamma_add_one hβ1.ne',
      show ((j : ℝ) * 2 / 2 + 1) = (j : ℝ) + 1 by ring,
      show ((j : ℝ) * 2 / 2 + β + 2) = (j : ℝ) + β + 2 by ring]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    have hzero : ∀ r ∈ Ioo (0 : ℝ) 1,
        (2 * r * (1 - r ^ 2) ^ β) •
          Real.circleAverage (fun z : ℂ ↦ star (z ^ j) * z ^ k) 0 r = 0 := fun r _ ↦ by
      have havg0 : Real.circleAverage (fun z : ℂ ↦ star (z ^ j) * z ^ k) 0 r = 0 := by
        rw [Real.circleAverage_def, Complex.real_smul]
        have hrew : ∀ θ : ℝ, star (circleMap 0 r θ ^ j) * circleMap 0 r θ ^ k =
            ((r ^ (j + k) : ℝ) : ℂ) * Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) *
              Complex.I * θ) := fun θ ↦ by
          simp only [circleMap, zero_add, Complex.star_def, map_pow, map_mul,
            Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj, Complex.conj_I,
            mul_pow, ← Complex.exp_nat_mul]
          push_cast; rw [pow_add, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
        simp_rw [hrew, intervalIntegral.integral_const_mul]
        have hc_ne : (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
        have heq := integral_exp_mul_complex hc_ne (a := (0 : ℝ)) (b := 2 * Real.pi)
        have hper : Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I *
            ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
          Complex.exp_eq_one_iff.mpr ⟨((k : ℤ) - (j : ℤ)), by push_cast; ring⟩
        have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) = 0 := by
          have heq' : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) =
              (Complex.exp (((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I) * (2 * Real.pi : ℝ)) -
                Complex.exp (((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I) * (0 : ℝ))) /
                ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I) := heq
          rw [heq']; push_cast at hper ⊢
          rw [hper, mul_zero, Complex.exp_zero, sub_self, zero_div]
        rw [hint0, mul_zero, mul_zero]
      rw [havg0, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero, mul_zero]

/-- Normalized weighted area probability measure on `unitPolydisc n`. -/
def polydiscWeightedAreaMeasure {n : ℕ} (β : Fin n → ℝ) : Measure (Fin n → ℂ) :=
  Measure.pi fun i ↦ weightedDiskProbMeasure (β i)

theorem polydiscWeightedAreaMeasure_def {n : ℕ} (β : Fin n → ℝ) :
    polydiscWeightedAreaMeasure β = Measure.pi fun i ↦ weightedDiskProbMeasure (β i) := rfl

instance instSigmaFinitePolydiscWeightedAreaMeasure {n : ℕ} (β : Fin n → ℝ) :
    SigmaFinite (polydiscWeightedAreaMeasure β) := by
  rw [polydiscWeightedAreaMeasure_def]; infer_instance

/-- For `∀ i, -1 < β i`, `Complex.polydiscWeightedAreaMeasure β` is a probability measure. -/
theorem isProbabilityMeasure_polydiscWeightedAreaMeasure {n : ℕ} {β : Fin n → ℝ}
    (hβ : ∀ i, -1 < β i) : IsProbabilityMeasure (polydiscWeightedAreaMeasure β) := by
  have : ∀ i, IsProbabilityMeasure (weightedDiskProbMeasure (β i)) :=
    fun i ↦ isProbabilityMeasure_weightedDiskProbMeasure (hβ i)
  rw [polydiscWeightedAreaMeasure_def]; infer_instance

/-- For `∀ i, -1 < β i`, `Complex.polydiscWeightedAreaMeasure β` is concentrated on
`unitPolydisc n`. -/
theorem ae_mem_unitPolydisc_polydiscWeightedAreaMeasure {n : ℕ} {β : Fin n → ℝ}
    (hβ : ∀ i, -1 < β i) : ∀ᵐ z ∂polydiscWeightedAreaMeasure β, z ∈ unitPolydisc n := by
  have : IsProbabilityMeasure (polydiscWeightedAreaMeasure β) :=
    isProbabilityMeasure_polydiscWeightedAreaMeasure hβ
  have huniv : unitPolydisc n = Set.univ.pi fun _ : Fin n ↦ ball (0 : ℂ) 1 := by
    ext z; simp [mem_unitPolydisc_iff]
  rw [ae_iff, huniv]
  refine (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ isOpen_ball.measurableSet)).mpr ?_
  rw [polydiscWeightedAreaMeasure_def, Measure.pi_pi]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have : IsProbabilityMeasure (weightedDiskProbMeasure (β i)) :=
    isProbabilityMeasure_weightedDiskProbMeasure (hβ i)
  exact (prob_compl_eq_zero_iff isOpen_ball.measurableSet).mp
    (ae_iff.mp (ae_mem_ball_weightedDiskProbMeasure (hβ i)))

/-- Product Fubini formula for `Complex.polydiscWeightedAreaMeasure β`. -/
theorem integral_polydiscWeightedAreaMeasure_prod {n : ℕ} (β : Fin n → ℝ)
    {𝕜 : Type*} [RCLike 𝕜] (f : (i : Fin n) → ℂ → 𝕜) :
    ∫ z : Fin n → ℂ, ∏ i, f i (z i) ∂polydiscWeightedAreaMeasure β =
      ∏ i, ∫ w : ℂ, f i w ∂weightedDiskProbMeasure (β i) := by
  rw [polydiscWeightedAreaMeasure_def]; exact integral_fintype_prod_eq_prod f

end WeightedAreaMeasures

/-! ### Section 2: Product Parseval Engine -/

section ProductParsevalEngine

/-- General product-measure Parseval identity on radial dilations `z ↦ f ((r : ℂ) • z)`
(`0 ≤ r < 1`) for any product of probability measures supported on `closedBall 0 1` whose
coordinate monomials are orthogonal. -/
theorem hasSum_norm_sq_dilate_pi {n : ℕ} {ν : Fin n → Measure ℂ} {w : Fin n → ℕ → ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (ν i))
    (hball : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ 1)
    (hortho : ∀ i j k, ∫ z : ℂ, star (z ^ j) * z ^ k ∂(ν i) = if j = k then (w i k : ℂ) else 0)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun k : Fin n → ℕ ↦ (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) *
        ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
      (∫ z : Fin n → ℂ, ‖f ((r : ℂ) • z)‖ ^ 2 ∂Measure.pi ν) := by
  have : ∀ i, IsProbabilityMeasure (ν i) := hprob
  have hpi_prob : IsProbabilityMeasure (Measure.pi ν) := inferInstance
  let S : Set (Fin n → ℂ) := Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
  have hpi_S : ∀ᵐ z ∂Measure.pi ν, z ∈ S := by
    rw [ae_iff]
    refine (prob_compl_eq_zero_iff hS_meas).mpr ?_
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ (prob_compl_eq_zero_iff measurableSet_closedBall).mp ?_
    have hi : (ν i) {z | ¬‖z‖ ≤ 1} = 0 := ae_iff.mp (hball i)
    convert hi using 2; ext z; simp
  let ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hsub : (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) ρ) ⊆ unitPolydisc n :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ (mem_closedBall_zero_iff.mp (hz i trivial)).trans_lt
      hρ1
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin n ↦
    isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hf.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  let c : (Fin n → ℕ) → ℂ := holomorphicTaylorCoeff f 0
  have hc_le : ∀ k : Fin n → ℕ, ‖(∏ i, (ρ : ℂ) ^ k i) • c k‖ ≤ M := fun k ↦ by
    have hca := norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n) hf (fun _ ↦ hρ0) hsub hM k
    rw [smul_eq_mul, norm_mul, norm_prod]
    calc (∏ i, ‖(ρ : ℂ) ^ k i‖) * ‖c k‖
        = (∏ i, ρ ^ k i) * ‖holomorphicTaylorCoeff f 0 k‖ := by
          dsimp [c]; simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      _ ≤ (∏ i, ρ ^ k i) * (M * ∏ i, ρ⁻¹ ^ k i) :=
          mul_le_mul_of_nonneg_left hca (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0.le _)
      _ = M * ∏ i, (ρ * ρ⁻¹) ^ k i := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [mul_pow]
      _ = M := by simp [mul_inv_cancel₀ hρ0.ne']
  let a : (Fin n → ℕ) → ℂ := fun k ↦ ((r ^ ∑ i, k i : ℝ) : ℂ) * c k
  have hpart_int : ∀ A : Finset (Fin n → ℕ),
      ∫ z, ‖∑ k ∈ A, (∏ i, z i ^ k i) • a k‖ ^ 2 ∂Measure.pi ν =
        ∑ k ∈ A, (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖c k‖ ^ 2 := fun A ↦ by
    have hint_jk : ∀ j k : Fin n → ℕ,
        Integrable (fun z : Fin n → ℂ ↦
          star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)) (Measure.pi ν) := fun j k ↦ by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (‖a j‖ * ‖a k‖) (hpi_S.mono fun z hz ↦ ?_)
      have hbd (m : Fin n → ℕ) : ‖∏ i, z i ^ m i‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hz i trivial))
      simp only [smul_eq_mul, norm_mul, norm_star]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hbd j))
        (mul_le_of_le_one_left (norm_nonneg _) (hbd k)) (by positivity) (norm_nonneg _)
    have hnorm_pt : (fun z : Fin n → ℂ ↦ ‖∑ k ∈ A, (∏ i, z i ^ k i) • a k‖ ^ 2) =
        fun z ↦ ∑ j ∈ A, ∑ k ∈ A,
          (star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)).re := by
      ext z
      rw [← Complex.ofReal_re (‖∑ k ∈ A, (∏ i, z i ^ k i) • a k‖ ^ 2), Complex.ofReal_pow,
        ← Complex.conj_mul']
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
      simp_rw [← Complex.reCLM_apply, map_sum, Complex.reCLM_apply]; exact Finset.sum_comm
    have hrow : ∀ j : Fin n → ℕ,
        ∫ z, ∑ k ∈ A, (star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)).re
            ∂Measure.pi ν =
          ∑ k ∈ A, ∫ z, (star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)).re
            ∂Measure.pi ν := fun j ↦ integral_finsetSum A fun k _ ↦ (hint_jk j k).re
    have houter :
        ∫ z, ∑ j ∈ A, ∑ k ∈ A, (star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)).re
            ∂Measure.pi ν =
          ∑ j ∈ A, ∫ z, ∑ k ∈ A,
            (star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)).re ∂Measure.pi ν :=
      integral_finsetSum A fun j _ ↦ integrable_finsetSum A fun k _ ↦ (hint_jk j k).re
    rw [hnorm_pt, houter]
    simp_rw [hrow]
    have hterm : ∀ j k : Fin n → ℕ,
        (∫ z : Fin n → ℂ, (star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)).re
            ∂Measure.pi ν) =
          if j = k then (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖c k‖ ^ 2 else 0 := by
      intro j k
      simp_rw [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm (hint_jk j k), Complex.reCLM_apply]
      have hfac : (fun z : Fin n → ℂ ↦
          star ((∏ i, z i ^ j i) • a j) * ((∏ i, z i ^ k i) • a k)) =
          fun z ↦ (star (a j) * a k) * ∏ i, (star (z i ^ j i) * z i ^ k i) := by
        ext z; simp only [smul_eq_mul, star_mul', star_prod, Finset.prod_mul_distrib]; ring
      rw [hfac, integral_const_mul,
        integral_fintype_prod_eq_prod (fun i w ↦ star (w ^ j i) * w ^ k i)]
      simp_rw [hortho _ _ _]
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_eq_left, Complex.star_def, Complex.conj_mul']
        rw [← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        dsimp [a]; rw [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hr0 _), ← pow_mul, mul_comm (∑ i, j i) 2]; ring
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hjk
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀),
          mul_zero, Complex.zero_re, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    simp_rw [hterm, Finset.sum_ite_eq]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hsum_bd : Summable fun k : Fin n → ℕ ↦ ‖a k‖ := by
    refine ((TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ ↦ r / ρ) fun _ ↦ by
      rw [Real.norm_of_nonneg (div_nonneg hr0 hρ0.le), div_lt_one hρ0]; exact hrρ).summable.mul_left
      M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hck_le : ‖c k‖ ≤ M * ∏ i, ρ⁻¹ ^ k i := by
      have h1 := hc_le k; rw [smul_eq_mul, norm_mul, norm_prod] at h1
      have hprod_pos : 0 < ∏ i : Fin n, ρ ^ k i := Finset.prod_pos fun _ _ ↦ pow_pos hρ0 _
      rw [show (∏ i : Fin n, ‖(ρ : ℂ) ^ k i‖) = ∏ i, ρ ^ k i from by
        simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]] at h1
      calc ‖c k‖ ≤ M / ∏ i, ρ ^ k i := (le_div_iff₀ hprod_pos).mpr (by rwa [mul_comm])
        _ = M * ∏ i, ρ⁻¹ ^ k i := by rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]; simp [inv_pow]
    calc ‖a k‖ = r ^ (∑ i, k i) * ‖c k‖ := by
          dsimp [a]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _)]
      _ ≤ (∏ i, r ^ k i) * (M * ∏ i, ρ⁻¹ ^ k i) := by
          rw [Finset.prod_pow_eq_pow_sum]; exact mul_le_mul_of_nonneg_left hck_le (pow_nonneg hr0 _)
      _ = M * ∏ i, (r / ρ) ^ k i := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [mul_pow, div_eq_mul_inv]
  let B : ℝ := ∑' k : Fin n → ℕ, ‖a k‖
  have hlim : Tendsto (fun A : Finset (Fin n → ℕ) ↦
      ∫ z, ‖∑ k ∈ A, (∏ i, z i ^ k i) • a k‖ ^ 2 ∂Measure.pi ν)
      (SummationFilter.unconditional (Fin n → ℕ)).filter
      (𝓝 (∫ z, ‖f ((r : ℂ) • z)‖ ^ 2 ∂Measure.pi ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B ^ 2)
      (Eventually.of_forall fun A ↦ (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      (integrable_const (B ^ 2)) ?_
    · refine Eventually.of_forall fun A ↦ hpi_S.mono fun z hz ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖∑ k ∈ A, (∏ i, z i ^ k i) • a k‖ ≤ ∑ k ∈ A, ‖(∏ i, z i ^ k i) • a k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ A, ‖a k‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [smul_eq_mul, norm_mul, norm_prod]
            refine mul_le_of_le_one_left (norm_nonneg _)
              (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hz i trivial))
        _ ≤ B := hsum_bd.sum_le_tsum A (fun _ _ ↦ norm_nonneg _)
    · refine hpi_S.mono fun z hz ↦ ?_
      have hrz_mem : (r : ℂ) • z ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp (hz i trivial))).trans_lt hr1
      have hsum_z : HasSum (fun k : Fin n → ℕ ↦ (∏ i, z i ^ k i) • a k) (f ((r : ℂ) • z)) := by
        have h0 := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
          (isOpen_unitPolydisc n) (isCompleteReinhardt_unitPolydisc n) hf hrz_mem
        refine h0.congr_fun fun k ↦ ?_
        dsimp [a, c]
        simp only [mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Complex.ofReal_pow]; ring
      exact hsum_z.norm.pow 2
  rw [HasSum]; exact hlim.congr hpart_int

end ProductParsevalEngine

/-! ### Section 3: Polydisc Weighted Bergman, Hardy, and 1D Identifications -/

section PolydiscWeightedBergman

/-- The holomorphic weighted Bergman space $A_{\overline{\beta}}^2(\mathbb{D}^n) =
\mathrm{Hol}(\mathbb{D}^n) \cap L^2(\mu_{\overline{\beta}})$, normalized to `0` outside
`unitPolydisc n`. -/
structure PolydiscWeightedBergmanSpace {n : ℕ} (β : Fin n → ℝ) where
  /-- Underlying function `(Fin n → ℂ) → ℂ`, normalized to vanish outside `unitPolydisc n`. -/
  toFun : (Fin n → ℂ) → ℂ
  /-- Holomorphicity on `unitPolydisc n`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (unitPolydisc n)
  /-- Weighted $L^2$ integrability with respect to `polydiscWeightedAreaMeasure β`. -/
  memLp' : MemLp toFun 2 (polydiscWeightedAreaMeasure β)
  /-- Zero normalization outside `unitPolydisc n`. -/
  eq_zero_of_notMem' : ∀ ⦃z : Fin n → ℂ⦄, z ∉ unitPolydisc n → toFun z = 0

namespace PolydiscWeightedBergmanSpace

section BasicAPI

variable {n : ℕ} {β : Fin n → ℝ}

/-- `FunLike` coercion viewing `PolydiscWeightedBergmanSpace β` as `(Fin n → ℂ) → ℂ`. -/
instance instFunLike : FunLike (PolydiscWeightedBergmanSpace β) (Fin n → ℂ) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

theorem differentiableOn (f : PolydiscWeightedBergmanSpace β) :
    DifferentiableOn ℂ f (unitPolydisc n) := f.differentiableOn'

theorem continuousOn (f : PolydiscWeightedBergmanSpace β) :
    ContinuousOn f (unitPolydisc n) := f.differentiableOn.continuousOn

theorem memLp (f : PolydiscWeightedBergmanSpace β) :
    MemLp f 2 (polydiscWeightedAreaMeasure β) := f.memLp'

@[simp, grind =]
theorem apply_of_notMem (f : PolydiscWeightedBergmanSpace β) {z : Fin n → ℂ}
    (hz : z ∉ unitPolydisc n) : f z = 0 := f.eq_zero_of_notMem' hz

@[ext]
theorem ext {f g : PolydiscWeightedBergmanSpace β}
    (h : ∀ z ∈ unitPolydisc n, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ unitPolydisc n
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Constructs an element of `PolydiscWeightedBergmanSpace β` from any holomorphic `L^2` function
on `unitPolydisc n` by indicator extension. -/
def mkOfDifferentiableOn (β : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hm : MemLp f 2 (polydiscWeightedAreaMeasure β)) (hβ : ∀ i, -1 < β i) :
    PolydiscWeightedBergmanSpace β where
  toFun := (unitPolydisc n).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq ((ae_mem_unitPolydisc_polydiscWeightedAreaMeasure hβ).mono fun _ hz ↦
    (indicator_of_mem hz f).symm)
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (β : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hm : MemLp f 2 (polydiscWeightedAreaMeasure β)) (hβ : ∀ i, -1 < β i)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mkOfDifferentiableOn β f hf hm hβ z = f z := indicator_of_mem hz f

instance instZero : Zero (PolydiscWeightedBergmanSpace β) :=
  ⟨⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩⟩

instance instAdd : Add (PolydiscWeightedBergmanSpace β) :=
  ⟨fun f g ↦ ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩⟩

instance instNeg : Neg (PolydiscWeightedBergmanSpace β) :=
  ⟨fun f ↦ ⟨-f, f.differentiableOn.neg, f.memLp.neg, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩⟩

instance instSub : Sub (PolydiscWeightedBergmanSpace β) :=
  ⟨fun f g ↦ ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩⟩

instance instSMulComplex : SMul ℂ (PolydiscWeightedBergmanSpace β) :=
  ⟨fun c f ↦ ⟨c • (f : (Fin n → ℂ) → ℂ), f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩⟩

instance instSMulReal : SMul ℝ (PolydiscWeightedBergmanSpace β) :=
  ⟨fun r f ↦ ⟨r • (f : (Fin n → ℂ) → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (r : ℂ),
    f.memLp.const_smul r, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩⟩

@[simp, grind =] theorem zero_apply (z : Fin n → ℂ) :
    (0 : PolydiscWeightedBergmanSpace β) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : PolydiscWeightedBergmanSpace β) (z : Fin n → ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : PolydiscWeightedBergmanSpace β) (z : Fin n → ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : PolydiscWeightedBergmanSpace β) (z : Fin n → ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : PolydiscWeightedBergmanSpace β) (z : Fin n → ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : PolydiscWeightedBergmanSpace β)
    (z : Fin n → ℂ) : (r • f) z = (r : ℂ) * f z := rfl

instance instAddCommGroup : AddCommGroup (PolydiscWeightedBergmanSpace β) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ add_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ zero_add _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ add_zero _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ add_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance instModuleComplex : Module ℂ (PolydiscWeightedBergmanSpace β) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ mul_zero _
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ add_mul _ _ _
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ zero_mul _

instance instModuleReal : Module ℝ (PolydiscWeightedBergmanSpace β) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ by simp
  mul_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [mul_assoc]
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ by simp
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ by simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (PolydiscWeightedBergmanSpace β) where
  smul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ by
    rw [smul_apply, real_smul_apply, smul_apply, Complex.real_smul, mul_assoc]

private lemma weightedDiskProbMeasure_ball_pos {b : ℝ} (hb : -1 < b) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) :
    0 < weightedDiskProbMeasure b (ball z₀ δ ∩ ball (0 : ℂ) 1) := by
  let r : ℝ := (‖z₀‖ + 1) / 2
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz₀_r : ‖z₀‖ < r := by dsimp [r]; linarith
  let V₁ : Set ℂ := (ball z₀ δ ∩ ball (0 : ℂ) 1) ∩ ball (0 : ℂ) r
  have hV₁_open : IsOpen V₁ := (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  have hV₁_vol : 0 < volume V₁ :=
    hV₁_open.measure_pos volume ⟨z₀, ⟨⟨mem_ball_self hδ, hz₀⟩, mem_ball_zero_iff.mpr hz₀_r⟩⟩
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z₀]
  let c : ℝ := min 1 ((1 - r ^ 2) ^ b)
  have hV₁_sub : V₁ ⊆ ball z₀ δ ∩ ball (0 : ℂ) 1 := Set.inter_subset_left
  have hdisk_pos : 0 < diskAreaMeasure V₁ := by
    rw [diskAreaMeasure_def, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply hV₁_open.measurableSet,
      Set.inter_eq_left.mpr (hV₁_sub.trans Set.inter_subset_right)]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hV₁_vol.ne'
  have hwt_pos : 0 < weightedDiskAreaMeasure b V₁ := by
    rw [weightedDiskAreaMeasure_def, withDensity_apply _ hV₁_open.measurableSet]
    have hlow : ENNReal.ofReal c * diskAreaMeasure V₁ ≤
        ∫⁻ z in V₁, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ b) ∂diskAreaMeasure := by
      rw [← setLIntegral_const V₁ (ENNReal.ofReal c)]
      refine setLIntegral_mono_ae' hV₁_open.measurableSet (Eventually.of_forall fun w hw ↦ ?_)
      have hwr : ‖w‖ < r := mem_ball_zero_iff.mp hw.2
      have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hle : c ≤ (1 - ‖w‖ ^ 2) ^ b := by
        rcases le_or_gt 0 b with hb0 | hb0
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow h1r_pos.le
            (by nlinarith [norm_nonneg w]) hb0)
        · refine (min_le_left _ _).trans ?_
          have h1w1 : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
          simpa using Real.rpow_le_rpow_of_nonpos h1w_pos h1w1 hb0.le
      exact ENNReal.ofReal_le_ofReal hle
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (lt_min zero_lt_one (Real.rpow_pos_of_pos h1r_pos b))).ne' hdisk_pos.ne') hlow
  rw [weightedDiskProbMeasure_eq_of_gt hb, _root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    (lt_of_lt_of_le hwt_pos (measure_mono hV₁_sub)).ne'

private lemma continuous_to_lp_eq_ae (hβ : ∀ i, -1 < β i)
    {f g : PolydiscWeightedBergmanSpace β}
    (h : (f : (Fin n → ℂ) → ℂ) =ᵐ[polydiscWeightedAreaMeasure β] g) : f = g := by
  ext z hz; by_contra hne
  have hcont : ContinuousAt (fun w ↦ f w - g w) z :=
    (f.continuousOn.sub g.continuousOn).continuousAt ((isOpen_unitPolydisc n).mem_nhds hz)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)))
  let P : Set (Fin n → ℂ) := Set.univ.pi fun i ↦ ball (z i) δ ∩ ball (0 : ℂ) 1
  have hP_zero : polydiscWeightedAreaMeasure β P = 0 := by
    refine measure_mono_null (fun w hw ↦ hsub (by
      rw [ball_pi z hδ]; exact fun i _ ↦ (hw i trivial).1)) ?_
    change (polydiscWeightedAreaMeasure β) {w | f w - g w ≠ 0} = 0
    have hae0 : ∀ᵐ w ∂polydiscWeightedAreaMeasure β, f w - g w = 0 :=
      h.mono fun w hw ↦ sub_eq_zero.mpr hw
    simpa only [ne_eq, ← ae_iff] using hae0
  have hP_pos : 0 < polydiscWeightedAreaMeasure β P := by
    rw [polydiscWeightedAreaMeasure_def, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ (weightedDiskProbMeasure_ball_pos (hβ i)
      (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz i)) hδ).ne'
  exact hP_pos.ne' hP_zero

end BasicAPI

section HilbertStructure

variable {n : ℕ} (β : Fin n → ℝ)

/-- Linear embedding of `PolydiscWeightedBergmanSpace β` into `Lp ℂ 2`. -/
def toLpLinearMap :
    PolydiscWeightedBergmanSpace β →ₗ[ℂ] Lp ℂ 2 (polydiscWeightedAreaMeasure β) where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [f.memLp.coeFn_toLp, g.memLp.coeFn_toLp, (f + g).memLp.coeFn_toLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g)] with z hf hg hfg hadd
    rw [hadd, Pi.add_apply, hf, hg, hfg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [f.memLp.coeFn_toLp, (c • f).memLp.coeFn_toLp,
      Lp.coeFn_smul c (f.memLp.toLp f)] with z hf hcf hsmul
    rw [RingHom.id_apply, hsmul, Pi.smul_apply, hf, hcf]; rfl

theorem toLpLinearMap_injective {β : Fin n → ℝ} (hβ : ∀ i, -1 < β i) :
    Function.Injective (toLpLinearMap β) := fun f g hfg ↦
  continuous_to_lp_eq_ae hβ
    (f.memLp.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hfg).trans g.memLp.coeFn_toLp))

/-- Induced `L^2` norm structure on `PolydiscWeightedBergmanSpace β`. -/
instance instNormedAddCommGroup [hβ : Fact (∀ i, -1 < β i)] :
    NormedAddCommGroup (PolydiscWeightedBergmanSpace β) :=
  NormedAddCommGroup.induced (PolydiscWeightedBergmanSpace β)
    (Lp ℂ 2 (polydiscWeightedAreaMeasure β))
    (toLpLinearMap β).toAddMonoidHom (toLpLinearMap_injective hβ.out)

/-- Induced `L^2` inner-product space structure on `PolydiscWeightedBergmanSpace β`. -/
instance instInnerProductSpace [Fact (∀ i, -1 < β i)] :
    InnerProductSpace ℂ (PolydiscWeightedBergmanSpace β) :=
  InnerProductSpace.induced (toLpLinearMap β)

/-- Real normed-space structure on `PolydiscWeightedBergmanSpace β`. -/
instance instNormedSpaceReal [Fact (∀ i, -1 < β i)] :
    NormedSpace ℝ (PolydiscWeightedBergmanSpace β) :=
  NormedSpace.restrictScalars ℝ ℂ (PolydiscWeightedBergmanSpace β)

/-- Isometric linear embedding of `PolydiscWeightedBergmanSpace β` into `Lp ℂ 2`. -/
def toLp [Fact (∀ i, -1 < β i)] :
    PolydiscWeightedBergmanSpace β →ₗᵢ[ℂ] Lp ℂ 2 (polydiscWeightedAreaMeasure β) where
  toLinearMap := toLpLinearMap β
  norm_map' _ := rfl

private lemma enorm_sq_eq_ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem norm_sq_eq_integral {β : Fin n → ℝ} (f : PolydiscWeightedBergmanSpace β)
    [Fact (∀ i, -1 < β i)] :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂polydiscWeightedAreaMeasure β := by
  change ‖f.memLp.toLp f‖ ^ 2 = _
  rw [Lp.norm_toLp f f.memLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      f.memLp.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (f.memLp.norm.integrable_sq.aestronglyMeasurable)]
  congr 1; refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  exact enorm_sq_eq_ofReal_norm_sq (f z)

end HilbertStructure

section BergmanParsevalAndEquiv

private lemma lintegral_norm_sq_dilate_weightedDiskProbMeasure_le {b : ℝ} (hb : -1 < b)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_lt : r < 1) :
    ∫⁻ w, ‖(ball (0 : ℂ) 1).indicator g ((r : ℂ) * w)‖ₑ ^ (2 : ℝ) ∂weightedDiskProbMeasure b ≤
      ∫⁻ w, ‖(ball (0 : ℂ) 1).indicator g w‖ₑ ^ (2 : ℝ) ∂weightedDiskProbMeasure b := by
  classical
  by_cases htop : ∫⁻ w, ‖(ball (0 : ℂ) 1).indicator g w‖ₑ ^ (2 : ℝ)
      ∂weightedDiskProbMeasure b = ⊤
  · rw [htop]; exact le_top
  have hb1 : 0 < b + 1 := by linarith
  have : IsProbabilityMeasure (weightedDiskProbMeasure b) :=
    isProbabilityMeasure_weightedDiskProbMeasure hb
  have hg_cont : ContinuousOn ((ball (0 : ℂ) 1).indicator g) (ball (0 : ℂ) 1) :=
    hg.continuousOn.congr fun _ hw ↦ indicator_of_mem hw g
  have hmeas_g : Measurable ((ball (0 : ℂ) 1).indicator g) := by
    have hpw : (ball (0 : ℂ) 1).piecewise g 0 = (ball (0 : ℂ) 1).indicator g := by
      ext w; by_cases hw : w ∈ ball (0 : ℂ) 1 <;> simp [hw]
    rw [← hpw]; exact hg.continuousOn.measurable_piecewise
      continuous_zero.continuousOn isOpen_ball.measurableSet
  have hgr_cont : ContinuousOn (fun w ↦ (ball (0 : ℂ) 1).indicator g ((r : ℂ) * w))
      (closedBall (0 : ℂ) 1) :=
    hg_cont.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp hw)).trans_lt hr_lt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgr_cont
  have hint_gr : Integrable (fun w ↦ ‖(ball (0 : ℂ) 1).indicator g ((r : ℂ) * w)‖ ^ 2)
      (weightedDiskProbMeasure b) :=
    integrable_weightedDiskProbMeasure_of_bounded hb
      ((hgr_cont.mono ball_subset_closedBall).norm.pow 2) (C := (max M 0) ^ 2) fun w hw ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hM w (ball_subset_closedBall hw)).trans
        (le_max_left _ _)) 2
  have hint_g : Integrable (fun w ↦ ‖(ball (0 : ℂ) 1).indicator g w‖ ^ 2)
      (weightedDiskProbMeasure b) := by
    refine ⟨(hmeas_g.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) (lt_top_iff_ne_top.mpr htop)
    dsimp only
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ← enorm_sq_eq_ofReal_norm_sq]
  have toArea {h : ℂ → ℝ} (hh : Integrable h (weightedDiskProbMeasure b)) :
      Integrable h (weightedDiskAreaMeasure b) := by
    rw [weightedDiskProbMeasure_eq_of_gt hb] at hh
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hb1).ne' ENNReal.ofReal_ne_top).mp hh
  have hreal_le :
      ∫ w, ‖(ball (0 : ℂ) 1).indicator g ((r : ℂ) * w)‖ ^ 2 ∂weightedDiskProbMeasure b ≤
        ∫ w, ‖(ball (0 : ℂ) 1).indicator g w‖ ^ 2 ∂weightedDiskProbMeasure b := by
    rw [weightedDiskProbMeasure_eq_of_gt hb, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hb1.le, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hb1.le
    rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real (toArea hint_gr),
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real (toArea hint_g)]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted (toArea hint_gr))
      (integrableOn_radial_circleAverage_weighted (toArea hint_g)) measurableSet_Ioo
      fun ρ ⟨hρ0, hρ1⟩ ↦ mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
    have hca (c s : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
        Real.circleAverage (fun w ↦ ‖(ball (0 : ℂ) 1).indicator g ((c : ℂ) * w)‖ ^ 2) 0 s =
          ∫ θ, ‖g (((c * s : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2
            ∂PolydiscHardyCore.unitCircleMeasure := by
      let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
      simp only [inv_one, one_smul]
      have hcomp : ∀ t : ℝ,
          ‖g (((c * s : ℝ) : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)))‖ ^ 2 =
            ‖(ball (0 : ℂ) 1).indicator g ((c : ℂ) * circleMap 0 s (2 * Real.pi * t))‖ ^ 2 :=
        fun t ↦ by
          have hm : (c : ℂ) * circleMap 0 s (2 * Real.pi * t) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0,
              norm_circleMap_zero, abs_of_nonneg hs0]
            exact (mul_le_of_le_one_left hs0 hc1).trans_lt hs1
          rw [indicator_of_mem hm, PolydiscHardyCore.circleChar_coe_real, circleMap_zero,
            Complex.ofReal_mul, mul_assoc,
            show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
              ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp_rw [hcomp]
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun θ : ℝ ↦ ‖(ball (0 : ℂ) 1).indicator g ((c : ℂ) * circleMap 0 s θ)‖ ^ 2)
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'
      rw [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [Real.circleAverage_def, smul_eq_mul]; exact hsub.symm
    have hr_one : (fun w ↦ ‖(ball (0 : ℂ) 1).indicator g w‖ ^ 2) =
        fun w ↦ ‖(ball (0 : ℂ) 1).indicator g (((1 : ℝ) : ℂ) * w)‖ ^ 2 := by ext w; simp
    rw [hca r ρ hr0 hr_lt.le hρ0.le hρ1, hr_one, hca 1 ρ zero_le_one le_rfl hρ0.le hρ1, one_mul]
    simpa [Real.rpow_two] using PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn
      hg (by norm_num : (0 : ℝ) < 2) (mul_nonneg hr0 hρ0.le)
      (mul_le_of_le_one_left hρ0.le hr_lt.le) hρ1
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_gr (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at hreal_le
  refine le_trans (le_of_eq (lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)))
    (hreal_le.trans_eq (lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)))
  · exact enorm_sq_eq_ofReal_norm_sq _
  · exact (enorm_sq_eq_ofReal_norm_sq _).symm

private lemma continuous_fin_cons {n : ℕ} :
    Continuous (fun p : ℂ × (Fin n → ℂ) ↦ Fin.cons (α := fun _ ↦ ℂ) p.1 p.2) := by
  rw [continuous_pi_iff]; intro i
  refine i.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd)

private lemma lintegral_norm_sq_dilate_polydisc_step1 {n : ℕ}
    {β : Fin (n + 1) → ℝ} (hβ : ∀ i, -1 < β i)
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc (n + 1)))
    (hF_meas : Measurable ((unitPolydisc (n + 1)).indicator f))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ p : ℂ × (Fin n → ℂ),
        ‖(unitPolydisc (n + 1)).indicator f ((r : ℂ) • Fin.cons p.1 p.2)‖ₑ ^ (2 : ℝ)
        ∂((weightedDiskProbMeasure (β 0)).prod (polydiscWeightedAreaMeasure (Fin.tail β))) ≤
      ∫⁻ p : ℂ × (Fin n → ℂ),
        ‖(unitPolydisc (n + 1)).indicator f (Fin.cons p.1 ((r : ℂ) • p.2))‖ₑ ^ (2 : ℝ)
        ∂((weightedDiskProbMeasure (β 0)).prod (polydiscWeightedAreaMeasure (Fin.tail β))) := by
  classical
  have : IsProbabilityMeasure (weightedDiskProbMeasure (β 0)) :=
    isProbabilityMeasure_weightedDiskProbMeasure (hβ 0)
  have : IsProbabilityMeasure (polydiscWeightedAreaMeasure (Fin.tail β)) :=
    isProbabilityMeasure_polydiscWeightedAreaMeasure fun i ↦ hβ i.succ
  let F := (unitPolydisc (n + 1)).indicator f
  have hcons_mem : ∀ {w : ℂ} {z' : Fin n → ℂ},
      Fin.cons w z' ∈ unitPolydisc (n + 1) ↔ w ∈ ball (0 : ℂ) 1 ∧ z' ∈ unitPolydisc n :=
    fun {w z'} ↦ by
      rw [mem_unitPolydisc_iff, mem_unitPolydisc_iff, mem_ball_zero_iff]
      exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨hw, hz'⟩ ↦ Fin.cases hw hz'⟩
  have hcont_cons_smul : Continuous (fun p : ℂ × (Fin n → ℂ) ↦
      Fin.cons (α := fun _ ↦ ℂ) p.1 ((r : ℂ) • p.2)) :=
    continuous_fin_cons.comp (continuous_fst.prodMk
      (continuous_snd.const_smul (r : ℂ)))
  have hmeas_L : Measurable (fun p : ℂ × (Fin n → ℂ) ↦
      ‖F ((r : ℂ) • Fin.cons p.1 p.2)‖ₑ ^ (2 : ℝ)) :=
    ((hF_meas.comp (continuous_fin_cons.const_smul (r : ℂ)).measurable).eNorm).pow_const 2
  have hmeas_mid : Measurable (fun p : ℂ × (Fin n → ℂ) ↦
      ‖F (Fin.cons p.1 ((r : ℂ) • p.2))‖ₑ ^ (2 : ℝ)) :=
    ((hF_meas.comp hcont_cons_smul.measurable).eNorm).pow_const 2
  rw [lintegral_prod_symm _ hmeas_L.aemeasurable, lintegral_prod_symm _ hmeas_mid.aemeasurable]
  refine lintegral_mono_ae ((ae_mem_unitPolydisc_polydiscWeightedAreaMeasure
    fun i ↦ hβ i.succ).mono fun z' hz' ↦ ?_)
  have hrz' : (r : ℂ) • z' ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 (mem_unitPolydisc_iff.mp hz' i).le).trans_lt hr1
  let g : ℂ → ℂ := fun w ↦ f (Fin.cons w ((r : ℂ) • z'))
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hf.comp (differentiable_pi.mpr (Fin.cases differentiable_id fun _ ↦
      differentiable_const _)).differentiableOn fun _ hw ↦ hcons_mem.mpr ⟨hw, hrz'⟩
  have hL : (∫⁻ w : ℂ, ‖F ((r : ℂ) • Fin.cons w z')‖ₑ ^ (2 : ℝ) ∂weightedDiskProbMeasure (β 0)) =
      ∫⁻ w : ℂ, ‖(ball (0 : ℂ) 1).indicator g ((r : ℂ) * w)‖ₑ ^ (2 : ℝ)
        ∂weightedDiskProbMeasure (β 0) := by
    refine lintegral_congr_ae ((ae_mem_ball_weightedDiskProbMeasure (hβ 0)).mono fun w hw ↦ ?_)
    have hrw : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hw).le).trans_lt hr1
    have hsc : (r : ℂ) • Fin.cons w z' = Fin.cons ((r : ℂ) * w) ((r : ℂ) • z') := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hm1 : Fin.cons ((r : ℂ) * w) ((r : ℂ) • z') ∈ unitPolydisc (n + 1) :=
      hcons_mem.mpr ⟨hrw, hrz'⟩
    dsimp only [F, g]
    rw [hsc, indicator_of_mem hm1, indicator_of_mem hrw]
  have hR : (∫⁻ w : ℂ, ‖F (Fin.cons w ((r : ℂ) • z'))‖ₑ ^ (2 : ℝ)
        ∂weightedDiskProbMeasure (β 0)) =
      ∫⁻ w : ℂ, ‖(ball (0 : ℂ) 1).indicator g w‖ₑ ^ (2 : ℝ) ∂weightedDiskProbMeasure (β 0) := by
    refine lintegral_congr_ae ((ae_mem_ball_weightedDiskProbMeasure (hβ 0)).mono fun w hw ↦ ?_)
    have hm1 : Fin.cons w ((r : ℂ) • z') ∈ unitPolydisc (n + 1) := hcons_mem.mpr ⟨hw, hrz'⟩
    dsimp only [F, g]
    rw [indicator_of_mem hm1, indicator_of_mem hw]
  rw [hL, hR]
  exact lintegral_norm_sq_dilate_weightedDiskProbMeasure_le (hβ 0) hg_diff hr0 hr1

private lemma lintegral_norm_sq_dilate_polydisc_step2 {n : ℕ}
    {β : Fin (n + 1) → ℝ} (hβ : ∀ i, -1 < β i)
    (ih : ∀ {f : (Fin n → ℂ) → ℂ}, DifferentiableOn ℂ f (unitPolydisc n) →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∫⁻ z, ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure (Fin.tail β) ≤
        ∫⁻ z, ‖(unitPolydisc n).indicator f z‖ₑ ^ (2 : ℝ)
          ∂polydiscWeightedAreaMeasure (Fin.tail β))
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc (n + 1)))
    (hF_meas : Measurable ((unitPolydisc (n + 1)).indicator f))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ p : ℂ × (Fin n → ℂ),
        ‖(unitPolydisc (n + 1)).indicator f (Fin.cons p.1 ((r : ℂ) • p.2))‖ₑ ^ (2 : ℝ)
        ∂((weightedDiskProbMeasure (β 0)).prod (polydiscWeightedAreaMeasure (Fin.tail β))) ≤
      ∫⁻ p : ℂ × (Fin n → ℂ),
        ‖(unitPolydisc (n + 1)).indicator f (Fin.cons p.1 p.2)‖ₑ ^ (2 : ℝ)
        ∂((weightedDiskProbMeasure (β 0)).prod (polydiscWeightedAreaMeasure (Fin.tail β))) := by
  classical
  have : IsProbabilityMeasure (weightedDiskProbMeasure (β 0)) :=
    isProbabilityMeasure_weightedDiskProbMeasure (hβ 0)
  have : IsProbabilityMeasure (polydiscWeightedAreaMeasure (Fin.tail β)) :=
    isProbabilityMeasure_polydiscWeightedAreaMeasure fun i ↦ hβ i.succ
  let F := (unitPolydisc (n + 1)).indicator f
  have hcons_mem : ∀ {w : ℂ} {z' : Fin n → ℂ},
      Fin.cons w z' ∈ unitPolydisc (n + 1) ↔ w ∈ ball (0 : ℂ) 1 ∧ z' ∈ unitPolydisc n :=
    fun {w z'} ↦ by
      rw [mem_unitPolydisc_iff, mem_unitPolydisc_iff, mem_ball_zero_iff]
      exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨hw, hz'⟩ ↦ Fin.cases hw hz'⟩
  have hcont_cons_smul : Continuous (fun p : ℂ × (Fin n → ℂ) ↦
      Fin.cons (α := fun _ ↦ ℂ) p.1 ((r : ℂ) • p.2)) :=
    continuous_fin_cons.comp (continuous_fst.prodMk
      (continuous_snd.const_smul (r : ℂ)))
  have hmeas_mid : Measurable (fun p : ℂ × (Fin n → ℂ) ↦
      ‖F (Fin.cons p.1 ((r : ℂ) • p.2))‖ₑ ^ (2 : ℝ)) :=
    ((hF_meas.comp hcont_cons_smul.measurable).eNorm).pow_const 2
  have hmeas_R : Measurable (fun p : ℂ × (Fin n → ℂ) ↦
      ‖F (Fin.cons p.1 p.2)‖ₑ ^ (2 : ℝ)) :=
    ((hF_meas.comp continuous_fin_cons.measurable).eNorm).pow_const 2
  rw [lintegral_prod _ hmeas_mid.aemeasurable, lintegral_prod _ hmeas_R.aemeasurable]
  refine lintegral_mono_ae ((ae_mem_ball_weightedDiskProbMeasure (hβ 0)).mono fun w hw ↦ ?_)
  let h : (Fin n → ℂ) → ℂ := fun z' ↦ f (Fin.cons w z')
  have hh_diff : DifferentiableOn ℂ h (unitPolydisc n) :=
    hf.comp (differentiable_pi.mpr (Fin.cases (differentiable_const w)
      fun i ↦ differentiable_apply i)).differentiableOn fun _ hz' ↦ hcons_mem.mpr ⟨hw, hz'⟩
  have hL : (∫⁻ z' : Fin n → ℂ, ‖F (Fin.cons w ((r : ℂ) • z'))‖ₑ ^ (2 : ℝ)
        ∂polydiscWeightedAreaMeasure (Fin.tail β)) =
      ∫⁻ z' : Fin n → ℂ, ‖h ((r : ℂ) • z')‖ₑ ^ (2 : ℝ)
        ∂polydiscWeightedAreaMeasure (Fin.tail β) := by
    refine lintegral_congr_ae ((ae_mem_unitPolydisc_polydiscWeightedAreaMeasure
      fun i ↦ hβ i.succ).mono fun z' hz' ↦ ?_)
    have hrz' : (r : ℂ) • z' ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_unitPolydisc_iff.mp hz' i).le).trans_lt hr1
    have hmem' : Fin.cons w ((r : ℂ) • z') ∈ unitPolydisc (n + 1) := hcons_mem.mpr ⟨hw, hrz'⟩
    change ‖(unitPolydisc (n + 1)).indicator f (Fin.cons w ((r : ℂ) • z'))‖ₑ ^ (2 : ℝ) =
      ‖f (Fin.cons w ((r : ℂ) • z'))‖ₑ ^ (2 : ℝ)
    rw [indicator_of_mem hmem']
  have hR : (∫⁻ z' : Fin n → ℂ, ‖F (Fin.cons w z')‖ₑ ^ (2 : ℝ)
        ∂polydiscWeightedAreaMeasure (Fin.tail β)) =
      ∫⁻ z' : Fin n → ℂ, ‖(unitPolydisc n).indicator h z'‖ₑ ^ (2 : ℝ)
        ∂polydiscWeightedAreaMeasure (Fin.tail β) := by
    refine lintegral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
    by_cases hz' : z' ∈ unitPolydisc n
    · simp [F, h, hcons_mem.mpr ⟨hw, hz'⟩, hz']
    · have hnot : Fin.cons w z' ∉ unitPolydisc (n + 1) := fun hm ↦ hz' (hcons_mem.mp hm).2
      simp [F, hnot, hz']
  rw [hL, hR]
  exact ih hh_diff hr0 hr1

private lemma lintegral_norm_sq_dilate_polydiscWeightedAreaMeasure_step {n : ℕ}
    {β : Fin (n + 1) → ℝ} (hβ : ∀ i, -1 < β i)
    (ih : ∀ {f : (Fin n → ℂ) → ℂ}, DifferentiableOn ℂ f (unitPolydisc n) →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∫⁻ z, ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure (Fin.tail β) ≤
        ∫⁻ z, ‖(unitPolydisc n).indicator f z‖ₑ ^ (2 : ℝ)
          ∂polydiscWeightedAreaMeasure (Fin.tail β))
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc (n + 1)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ z, ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β ≤
      ∫⁻ z, ‖(unitPolydisc (n + 1)).indicator f z‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β := by
  classical
  let μ₀ := weightedDiskProbMeasure (β 0)
  let μ' := polydiscWeightedAreaMeasure (Fin.tail β)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_weightedDiskProbMeasure (hβ 0)
  have hμ'_prob : IsProbabilityMeasure μ' :=
    isProbabilityMeasure_polydiscWeightedAreaMeasure fun i ↦ hβ i.succ
  let F := (unitPolydisc (n + 1)).indicator f
  have hF_meas : Measurable F := by
    have hpw : (unitPolydisc (n + 1)).piecewise f 0 = F := by
      ext z; by_cases hz : z ∈ unitPolydisc (n + 1) <;> simp [F, hz]
    rw [← hpw]; exact hf.continuousOn.measurable_piecewise continuous_zero.continuousOn
      (isOpen_unitPolydisc (n + 1)).measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
  have hmp : MeasurePreserving e.symm (μ₀.prod μ') (polydiscWeightedAreaMeasure β) := by
    rw [polydiscWeightedAreaMeasure_def]
    exact (measurePreserving_piFinSuccAbove (fun i ↦ weightedDiskProbMeasure (β i)) 0).symm
  have hcons_eq : ∀ p : ℂ × (Fin n → ℂ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hL_eq : ∫⁻ z, ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β =
      ∫⁻ p : ℂ × (Fin n → ℂ), ‖F ((r : ℂ) • Fin.cons p.1 p.2)‖ₑ ^ (2 : ℝ) ∂(μ₀.prod μ') := by
    have h1 : ∫⁻ z, ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β =
        ∫⁻ z, ‖F ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β :=
      lintegral_congr_ae ((ae_mem_unitPolydisc_polydiscWeightedAreaMeasure hβ).mono fun z hz ↦ by
        have hrz : (r : ℂ) • z ∈ unitPolydisc (n + 1) := mem_unitPolydisc_iff.mpr fun i ↦ by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
          exact (mul_le_of_le_one_right hr0 (mem_unitPolydisc_iff.mp hz i).le).trans_lt hr1
        dsimp only [F]
        rw [indicator_of_mem hrz f])
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
    exact lintegral_congr_ae (Eventually.of_forall fun p ↦ by simp [hcons_eq p])
  have hR_eq : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β =
      ∫⁻ p : ℂ × (Fin n → ℂ), ‖F (Fin.cons p.1 p.2)‖ₑ ^ (2 : ℝ) ∂(μ₀.prod μ') := by
    rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
    exact lintegral_congr_ae (Eventually.of_forall fun p ↦ by simp [hcons_eq p])
  rw [hL_eq, hR_eq]
  exact (lintegral_norm_sq_dilate_polydisc_step1 hβ hf hF_meas hr0 hr1).trans
    (lintegral_norm_sq_dilate_polydisc_step2 hβ ih hf hF_meas hr0 hr1)

private lemma lintegral_norm_sq_dilate_polydiscWeightedAreaMeasure_le :
    ∀ {n : ℕ} {β : Fin n → ℝ}, (∀ i, -1 < β i) →
      ∀ {f : (Fin n → ℂ) → ℂ}, DifferentiableOn ℂ f (unitPolydisc n) →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∫⁻ z, ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β ≤
        ∫⁻ z, ‖(unitPolydisc n).indicator f z‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β
  | 0, β, _, f, _, r, _, _ => by
    have heq : (fun z : Fin 0 → ℂ ↦ ‖f ((r : ℂ) • z)‖ₑ ^ (2 : ℝ)) =
        fun z ↦ ‖(unitPolydisc 0).indicator f z‖ₑ ^ (2 : ℝ) := by
      ext z
      rw [Subsingleton.elim ((r : ℂ) • z) z,
        indicator_of_mem (mem_unitPolydisc_iff.mpr fun i ↦ Fin.elim0 i)]
    rw [heq]
  | n + 1, β, hβ, f, hf, r, hr0, hr1 =>
    lintegral_norm_sq_dilate_polydiscWeightedAreaMeasure_step hβ
      (fun {g} hg {s} hs0 hs1 ↦ lintegral_norm_sq_dilate_polydiscWeightedAreaMeasure_le
        (fun i ↦ hβ i.succ) hg hs0 hs1) hf hr0 hr1

/-- Monomial weight under `polydiscWeightedAreaMeasure β`. -/
def bergmanMonomialWeight {n : ℕ} (β : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, Real.Gamma ((k i : ℝ) + 1) * Real.Gamma (β i + 2) /
    Real.Gamma ((k i : ℝ) + β i + 2)

/-- Definitional expansion of `PolydiscWeightedBergmanSpace.bergmanMonomialWeight`. -/
theorem bergmanMonomialWeight_def {n : ℕ} (β : Fin n → ℝ) (k : Fin n → ℕ) :
    bergmanMonomialWeight β k =
      ∏ i : Fin n, Real.Gamma ((k i : ℝ) + 1) * Real.Gamma (β i + 2) /
        Real.Gamma ((k i : ℝ) + β i + 2) := by
  rw [bergmanMonomialWeight]

theorem bergmanMonomialWeight_pos {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, -1 < β i)
    (k : Fin n → ℕ) : 0 < bergmanMonomialWeight β k :=
  Finset.prod_pos fun i _ ↦ div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith [hβ i])))
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k i), hβ i]))

private lemma integrable_dilate_sq {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, -1 < β i)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (fun z ↦ ‖f ((r : ℂ) • z)‖ ^ 2) (polydiscWeightedAreaMeasure β) := by
  have : IsProbabilityMeasure (polydiscWeightedAreaMeasure β) :=
    isProbabilityMeasure_polydiscWeightedAreaMeasure hβ
  let S : Set (Fin n → ℂ) := Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1
  have hpi_S : ∀ᵐ z ∂polydiscWeightedAreaMeasure β, z ∈ S :=
    (ae_mem_unitPolydisc_polydiscWeightedAreaMeasure hβ).mono fun z hz i _ ↦
      mem_closedBall_zero_iff.mpr (mem_unitPolydisc_iff.mp hz i).le
  have hf_cont : ContinuousOn (fun z : Fin n → ℂ ↦ f ((r : ℂ) • z)) S :=
    hf.continuousOn.comp (continuous_pi fun i ↦ continuous_const.mul
      (continuous_apply i)).continuousOn fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp (hz i trivial))).trans_lt hr1
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin n ↦
    isCompact_closedBall 0 1).exists_bound_of_continuousOn hf_cont
  refine Integrable.of_bound ?_ ((max B 0) ^ 2) (hpi_S.mono fun z hz ↦ ?_)
  · have hasm : AEStronglyMeasurable (fun z ↦ ‖f ((r : ℂ) • z)‖ ^ 2)
        ((polydiscWeightedAreaMeasure β).restrict S) :=
      (ContinuousOn.pow (hf_cont.norm) 2).aestronglyMeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall)
    rwa [Measure.restrict_eq_self_of_ae_mem hpi_S] at hasm
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hB z hz).trans (le_max_left _ _)) 2

private lemma hasSum_norm_sq_dilate_bergman {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, -1 < β i)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : Fin n → ℕ ↦
        bergmanMonomialWeight β k * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
      (∫ z, ‖f ((r : ℂ) • z)‖ ^ 2 ∂polydiscWeightedAreaMeasure β) :=
  hasSum_norm_sq_dilate_pi
    (fun i ↦ isProbabilityMeasure_weightedDiskProbMeasure (hβ i))
    (fun i ↦ (ae_mem_ball_weightedDiskProbMeasure (hβ i)).mono fun _ hw ↦
      (mem_ball_zero_iff.mp hw).le)
    (fun i j k ↦ integral_star_pow_mul_pow_weightedDiskProbMeasure (hβ i) j k)
    hf hr0 hr1

private lemma lintegral_enorm_sq_eq_ofReal {n : ℕ} {β : Fin n → ℝ} {g : (Fin n → ℂ) → ℂ}
    (hg : Integrable (fun z ↦ ‖g z‖ ^ 2) (polydiscWeightedAreaMeasure β)) :
    ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β =
      ENNReal.ofReal (∫ z, ‖g z‖ ^ 2 ∂polydiscWeightedAreaMeasure β) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr_ae (Eventually.of_forall fun z ↦ enorm_sq_eq_ofReal_norm_sq (g z))

private lemma fatou_dilate_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, -1 < β i)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n)) {S : ℝ}
    (hS : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∫ z, ‖f ((r : ℂ) • z)‖ ^ 2 ∂polydiscWeightedAreaMeasure β ≤ S) :
    ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β ≤ ENNReal.ofReal S := by
  let rm : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hrm_mem : ∀ m : ℕ, 0 ≤ rm m ∧ rm m < 1 := fun m ↦ by
    have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by dsimp [rm]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
      by dsimp [rm]; rw [sub_lt_self_iff]; positivity⟩
  have hrm_lim : Tendsto rm atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [rm] using tendsto_const_nhds.sub h0
  have haesm_enorm : ∀ m : ℕ, AEMeasurable (fun z ↦ ‖f ((rm m : ℂ) • z)‖ₑ ^ (2 : ℝ))
      (polydiscWeightedAreaMeasure β) := fun m ↦ by
    have hcont : ContinuousOn (fun z : Fin n → ℂ ↦ f ((rm m : ℂ) • z)) (unitPolydisc n) :=
      hf.continuousOn.comp
        (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn
        fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hrm_mem m).1]
          exact (mul_le_of_le_one_right (hrm_mem m).1 (mem_unitPolydisc_iff.mp hz i).le).trans_lt
            (hrm_mem m).2
    have hmeas : AEMeasurable (fun z ↦ f ((rm m : ℂ) • z)) (polydiscWeightedAreaMeasure β) := by
      have hae := ae_mem_unitPolydisc_polydiscWeightedAreaMeasure hβ
      have hm : AEStronglyMeasurable (fun z ↦ f ((rm m : ℂ) • z))
          ((polydiscWeightedAreaMeasure β).restrict (unitPolydisc n)) :=
        hcont.aestronglyMeasurable (isOpen_unitPolydisc n).measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem hae] at hm
      exact hm.aemeasurable
    exact hmeas.eNorm.pow_const 2
  have hfatou : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂polydiscWeightedAreaMeasure β ≤
      liminf (fun m ↦ ∫⁻ z, ‖f ((rm m : ℂ) • z)‖ₑ ^ (2 : ℝ)
        ∂polydiscWeightedAreaMeasure β) atTop := by
    refine (lintegral_mono_ae ((ae_mem_unitPolydisc_polydiscWeightedAreaMeasure hβ).mono
      fun z hz ↦ ?_)).trans (lintegral_liminf_le' haesm_enorm)
    have hcont_at : ContinuousAt f z :=
      hf.continuousOn.continuousAt ((isOpen_unitPolydisc n).mem_nhds hz)
    have harg : Tendsto (fun m ↦ (rm m : ℂ) • z) atTop (𝓝 z) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hrm_lim).mul
          tendsto_const_nhds
    exact (((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp (hcont_at.tendsto.comp harg))).liminf_eq.symm.le
  refine hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall fun m ↦ ?_).frequently)
  rw [lintegral_enorm_sq_eq_ofReal (integrable_dilate_sq hβ hf (hrm_mem m).1 (hrm_mem m).2)]
  exact ENNReal.ofReal_le_ofReal (hS (hrm_mem m).1 (hrm_mem m).2)

/-- **Parseval identity for `PolydiscWeightedBergmanSpace β`** (`∀ i, -1 < β i`). -/
theorem hasSum_norm_sq {n : ℕ} {β : Fin n → ℝ} (f : PolydiscWeightedBergmanSpace β)
    [hβ : Fact (∀ i, -1 < β i)] :
    HasSum (fun k : Fin n → ℕ ↦ bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
      (‖f‖ ^ 2) := by
  have hdil_le : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∫ z, ‖f ((r : ℂ) • z)‖ ^ 2 ∂polydiscWeightedAreaMeasure β ≤ ‖f‖ ^ 2 := fun {r} hr0 hr1 ↦ by
    have hl := lintegral_norm_sq_dilate_polydiscWeightedAreaMeasure_le hβ.out
      f.differentiableOn hr0 hr1
    have hind : (unitPolydisc n).indicator (f : (Fin n → ℂ) → ℂ) = f := by
      ext z; by_cases hz : z ∈ unitPolydisc n
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, f.apply_of_notMem hz]
    rw [hind, lintegral_enorm_sq_eq_ofReal (integrable_dilate_sq hβ.out f.differentiableOn hr0 hr1),
      lintegral_enorm_sq_eq_ofReal f.memLp.norm.integrable_sq] at hl
    rw [norm_sq_eq_integral]
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hl
  have hfin_le : ∀ A : Finset (Fin n → ℕ),
      ∑ k ∈ A, bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    fun A ↦ by
      have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ A,
          bergmanMonomialWeight β k * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
          (𝓝[<] (1 : ℝ))
          (𝓝 (∑ k ∈ A, bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)) := by
        have h1 : Tendsto (fun r : ℝ ↦ ∑ k ∈ A,
            bergmanMonomialWeight β k * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
            (𝓝 (1 : ℝ))
            (𝓝 (∑ k ∈ A, bergmanMonomialWeight β k * (1 : ℝ) ^ (2 * ∑ i, k i) *
              ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)) :=
          tendsto_finsetSum A fun k _ ↦
            ((continuous_const.mul (continuous_pow (2 * ∑ i, k i))).mul continuous_const).tendsto 1
        simpa only [one_pow, mul_one] using h1.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact ((hasSum_norm_sq_dilate_bergman hβ.out f.differentiableOn hr0 hr1).summable.sum_le_tsum
        A (fun k _ ↦ mul_nonneg (mul_nonneg (bergmanMonomialWeight_pos hβ.out k).le
          (pow_nonneg hr0 _)) (sq_nonneg _))).trans
        ((hasSum_norm_sq_dilate_bergman hβ.out f.differentiableOn hr0 hr1).tsum_eq.le.trans
          (hdil_le hr0 hr1))
  have hsum : Summable (fun k : Fin n → ℕ ↦
      bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) :=
    summable_of_sum_le (fun k ↦ mul_nonneg (bergmanMonomialWeight_pos hβ.out k).le (sq_nonneg _))
      hfin_le
  have htsum_le : ∑' k : Fin n → ℕ,
      bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    hsum.tsum_le_of_sum_le hfin_le
  have hfatou := fatou_dilate_le hβ.out f.differentiableOn fun {r} hr0 hr1 ↦ by
    rw [← (hasSum_norm_sq_dilate_bergman hβ.out f.differentiableOn hr0 hr1).tsum_eq]
    exact (hasSum_norm_sq_dilate_bergman hβ.out f.differentiableOn hr0 hr1).summable.tsum_le_tsum
      (fun k ↦ by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr0 hr1.le))
          (bergmanMonomialWeight_pos hβ.out k).le) hsum
  rw [lintegral_enorm_sq_eq_ofReal f.memLp.norm.integrable_sq, ← norm_sq_eq_integral] at hfatou
  have hnorm_le := (ENNReal.ofReal_le_ofReal_iff
    (tsum_nonneg fun k ↦ mul_nonneg (bergmanMonomialWeight_pos hβ.out k).le
      (sq_nonneg _))).mp hfatou
  have heq : ∑' k : Fin n → ℕ,
      bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 = ‖f‖ ^ 2 :=
    le_antisymm htsum_le hnorm_le
  exact heq ▸ hsum.hasSum

/-- Converse of Parseval: if `f` is holomorphic on `unitPolydisc n` and its weighted Taylor series
is summable, then `f ∈ L²(polydiscWeightedAreaMeasure β)`. -/
theorem memLp_of_summable_bergman {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, -1 < β i)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hs : Summable fun k : Fin n → ℕ ↦
      bergmanMonomialWeight β k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) :
    MemLp f 2 (polydiscWeightedAreaMeasure β) := by
  classical
  have haesm : AEStronglyMeasurable f (polydiscWeightedAreaMeasure β) := by
    have hpw : (unitPolydisc n).piecewise f 0 = (unitPolydisc n).indicator f := by
      ext z; by_cases hz : z ∈ unitPolydisc n <;> simp [hz]
    have hmeas : Measurable ((unitPolydisc n).indicator f) := by
      rw [← hpw]; exact hf.continuousOn.measurable_piecewise continuous_zero.continuousOn
        (isOpen_unitPolydisc n).measurableSet
    exact hmeas.aestronglyMeasurable.congr
      ((ae_mem_unitPolydisc_polydiscWeightedAreaMeasure hβ).mono fun z hz ↦ indicator_of_mem hz f)
  have hfatou := fatou_dilate_le hβ hf fun {r} hr0 hr1 ↦ by
    rw [← (hasSum_norm_sq_dilate_bergman hβ hf hr0 hr1).tsum_eq]
    exact (hasSum_norm_sq_dilate_bergman hβ hf hr0 hr1).summable.tsum_le_tsum (fun k ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (mul_le_of_le_one_right (bergmanMonomialWeight_pos hβ k).le
        (pow_le_one₀ hr0 hr1.le)).trans_eq (by ring)) hs
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) haesm, eLpNorm',
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  exact (hfatou.trans_lt ENNReal.ofReal_lt_top).ne

end BergmanParsevalAndEquiv

end PolydiscWeightedBergmanSpace

end PolydiscWeightedBergman

namespace PolydiscDirichletSpace

section WeightedBergmanAndHardyEquiv

/-- Wendel/Gamma two-sided comparability between `bergmanMonomialWeight (fun i ↦ -α i - 1)`
and `polydiscDirichletWeight α` whenever `∀ i, α i < 0`. -/
theorem exists_bounds_bergmanMonomialWeight {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : Fin n → ℕ,
      c * polydiscDirichletWeight α k ≤
        PolydiscWeightedBergmanSpace.bergmanMonomialWeight (fun i ↦ -α i - 1) k ∧
      PolydiscWeightedBergmanSpace.bergmanMonomialWeight (fun i ↦ -α i - 1) k ≤
        C * polydiscDirichletWeight α k := by
  have hcoord : ∀ i : Fin n, ∃ cᵢ Cᵢ : ℝ, 0 < cᵢ ∧ 0 < Cᵢ ∧ ∀ m : ℕ,
      cᵢ * ((m : ℝ) + 1) ^ (α i) ≤
        Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((-α i - 1) + 2) /
          Real.Gamma ((m : ℝ) + (-α i - 1) + 2) ∧
      Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((-α i - 1) + 2) /
          Real.Gamma ((m : ℝ) + (-α i - 1) + 2) ≤
        Cᵢ * ((m : ℝ) + 1) ^ (α i) := fun i ↦ by
    have ha1 : (1 : ℝ) < -α i + 1 := by linarith [hα i]
    obtain ⟨c₀, hc₀, hc₀_le⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio zero_lt_one ha1
    obtain ⟨C₀, hC₀, hC₀_le⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow zero_lt_one ha1
    have hG_pos : 0 < Real.Gamma (-α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
    refine ⟨Real.Gamma (-α i + 1) / C₀, Real.Gamma (-α i + 1) / c₀,
      div_pos hG_pos hC₀, div_pos hG_pos hc₀, fun m ↦ ?_⟩
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hratio : Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((-α i - 1) + 2) /
        Real.Gamma ((m : ℝ) + (-α i - 1) + 2) =
        Real.Gamma (-α i + 1) / Real.shiftedGammaRatio (-α i + 1) 1 m := by
      rw [Real.shiftedGammaRatio_def, show (-α i - 1) + 2 = -α i + 1 by ring,
        show (m : ℝ) + (-α i - 1) + 2 = (-α i + 1) + (m : ℝ) by ring,
        show (m : ℝ) + 1 = 1 + (m : ℝ) by ring, div_div_eq_mul_div, mul_comm]
    have hsr_pos : 0 < Real.shiftedGammaRatio (-α i + 1) 1 m :=
      Real.shiftedGammaRatio_pos (by linarith [hα i]) (by linarith)
    have hpow_eq : ((m : ℝ) + 1) ^ (α i) = (((m : ℝ) + 1) ^ ((-α i + 1) - 1))⁻¹ := by
      rw [← Real.rpow_neg hm1.le]; congr 1; ring
    rw [hratio, hpow_eq]
    constructor
    · calc Real.Gamma (-α i + 1) / C₀ * (((m : ℝ) + 1) ^ (-α i + 1 - 1))⁻¹
          = Real.Gamma (-α i + 1) / (C₀ * ((m : ℝ) + 1) ^ (-α i + 1 - 1)) := by ring
        _ ≤ Real.Gamma (-α i + 1) / Real.shiftedGammaRatio (-α i + 1) 1 m :=
              div_le_div_of_nonneg_left hG_pos.le hsr_pos (hC₀_le m hm0)
    · calc Real.Gamma (-α i + 1) / Real.shiftedGammaRatio (-α i + 1) 1 m
          ≤ Real.Gamma (-α i + 1) / (c₀ * ((m : ℝ) + 1) ^ (-α i + 1 - 1)) :=
              div_le_div_of_nonneg_left hG_pos.le (mul_pos hc₀ (Real.rpow_pos_of_pos hm1 _))
                (hc₀_le m hm0)
        _ = Real.Gamma (-α i + 1) / c₀ * (((m : ℝ) + 1) ^ (-α i + 1 - 1))⁻¹ := by ring
  choose cᵢ Cᵢ hcᵢ hCᵢ hbounds using hcoord
  refine ⟨∏ i, cᵢ i, ∏ i, Cᵢ i, Finset.prod_pos fun i _ ↦ hcᵢ i,
    Finset.prod_pos fun i _ ↦ hCᵢ i, fun k ↦ ?_⟩
  simp only [polydiscDirichletWeight_def, PolydiscWeightedBergmanSpace.bergmanMonomialWeight,
    ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hcᵢ i).le (Real.rpow_nonneg (by positivity) _))
      fun i _ ↦ (hbounds i (k i)).1,
    Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos
      (by positivity)).le (Real.Gamma_pos_of_pos (by linarith [hα i])).le)
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k i), hα i])).le)
      fun i _ ↦ (hbounds i (k i)).2⟩

/-- For `∀ i, α i < 0`, `PolydiscWeightedBergmanSpace (fun i ↦ -α i - 1)` is canonically
continuous-linearly isomorphic to `PolydiscDirichletSpace α`. -/
def equivWeightedBergman {n : ℕ} (α : Fin n → ℝ) [hα : Fact (∀ i, α i < 0)]
    [hβ : Fact (∀ i, -1 < (-α i - 1))] :
    PolydiscDirichletSpace α ≃L[ℂ] PolydiscWeightedBergmanSpace (fun i ↦ -α i - 1) := by
  let β : Fin n → ℝ := fun i ↦ -α i - 1
  have hmem_to : ∀ f : PolydiscDirichletSpace α,
      MemLp (f : (Fin n → ℂ) → ℂ) 2 (polydiscWeightedAreaMeasure β) := fun f ↦ by
    obtain ⟨_, C, _, _, hcmp⟩ := exists_bounds_bergmanMonomialWeight hα.out
    exact PolydiscWeightedBergmanSpace.memLp_of_summable_bergman hβ.out f.differentiableOn
      ((f.summable_weight_mul_sq.mul_left C).of_nonneg_of_le
        (fun k ↦ mul_nonneg (PolydiscWeightedBergmanSpace.bergmanMonomialWeight_pos hβ.out k).le
          (sq_nonneg _))
        fun k ↦ (mul_le_mul_of_nonneg_right (hcmp k).2 (sq_nonneg _)).trans_eq (by ring))
  have hmem_inv : ∀ g : PolydiscWeightedBergmanSpace β,
      Summable fun k : Fin n → ℕ ↦
        polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 := fun g ↦ by
    obtain ⟨c, _, hc0, _, hcmp⟩ := exists_bounds_bergmanMonomialWeight hα.out
    exact (((PolydiscWeightedBergmanSpace.hasSum_norm_sq g).summable.mul_left c⁻¹).of_nonneg_of_le
      (fun k ↦ mul_nonneg (polydiscDirichletWeight_nonneg α k) (sq_nonneg _)) fun k ↦ by
        rw [mul_comm c⁻¹, le_mul_inv_iff₀ hc0, mul_comm _ c]
        have h1 : c * (polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2) ≤
            PolydiscWeightedBergmanSpace.bergmanMonomialWeight β k *
              ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcmp k).1 (sq_nonneg _)
        exact h1)
  let lin : PolydiscDirichletSpace α ≃ₗ[ℂ] PolydiscWeightedBergmanSpace β :=
    { toFun := fun f ↦ PolydiscWeightedBergmanSpace.mkOfDifferentiableOn β f
        f.differentiableOn (hmem_to f) hβ.out
      invFun := fun g ↦ mkOfDifferentiableOn α g g.differentiableOn (hmem_inv g)
      map_add' := fun _ _ ↦ by ext z hz; simp [hz]
      map_smul' := fun _ _ ↦ by ext z hz; simp [hz]
      left_inv := fun _ ↦ by ext z hz; simp [hz]
      right_inv := fun _ ↦ by ext z hz; simp [hz] }
  have hcont_to : Continuous lin := by
    obtain ⟨_, C, _, hC0, hcmp⟩ := exists_bounds_bergmanMonomialWeight hα.out
    let toCLM := LinearMap.mkContinuous lin.toLinearMap (Real.sqrt C) fun f ↦ by
      change ‖lin f‖ ≤ Real.sqrt C * ‖f‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
        Real.sq_sqrt hC0.le, ← (PolydiscWeightedBergmanSpace.hasSum_norm_sq (lin f)).tsum_eq,
        norm_sq_eq_tsum f, ← tsum_mul_left]
      have hf_sum : Summable fun k : Fin n → ℕ ↦
          C * (polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) :=
        f.summable_weight_mul_sq.mul_left C
      refine (PolydiscWeightedBergmanSpace.hasSum_norm_sq (lin f)).summable.tsum_le_tsum
        (fun k ↦ ?_) (by simpa only [taylorCoeff_def] using hf_sum)
      have hcoeff : holomorphicTaylorCoeff (lin f : (Fin n → ℂ) → ℂ) 0 k =
          holomorphicTaylorCoeff f 0 k := by
        have heq : (lin f : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 (0 : Fin n → ℂ)] f := by
          filter_upwards [(isOpen_unitPolydisc n).mem_nhds (zero_mem_unitPolydisc n)] with z hz
          simp [lin, hz]
        simp only [holomorphicTaylorCoeff_def]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq (∑ j, k j)).eq_of_nhds]
      rw [hcoeff, taylorCoeff_def]
      exact (mul_le_mul_of_nonneg_right (hcmp k).2 (sq_nonneg _)).trans_eq (by ring)
    exact toCLM.continuous
  have hcont_inv : Continuous lin.symm := by
    obtain ⟨c, _, hc0, _, hcmp⟩ := exists_bounds_bergmanMonomialWeight hα.out
    let invCLM := LinearMap.mkContinuous lin.symm.toLinearMap (Real.sqrt c)⁻¹ fun g ↦ by
      change ‖lin.symm g‖ ≤ (Real.sqrt c)⁻¹ * ‖g‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (norm_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt hc0.le,
        norm_sq_eq_tsum (lin.symm g), ← (PolydiscWeightedBergmanSpace.hasSum_norm_sq g).tsum_eq,
        ← tsum_mul_left]
      have hg_sum : Summable fun k : Fin n → ℕ ↦
          polydiscDirichletWeight α k * ‖taylorCoeff (lin.symm g) k‖ ^ 2 := by
        simpa only [taylorCoeff_def] using (lin.symm g).summable_weight_mul_sq
      refine hg_sum.tsum_le_tsum (fun k ↦ ?_)
        ((PolydiscWeightedBergmanSpace.hasSum_norm_sq g).summable.mul_left c⁻¹)
      have htc : taylorCoeff (lin.symm g) k = holomorphicTaylorCoeff g 0 k :=
        taylorCoeff_mkOfDifferentiableOn α _ _ _ k
      rw [htc, inv_mul_eq_div, le_div_iff₀ hc0]
      calc polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 * c
          = c * polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 := by ring
        _ ≤ PolydiscWeightedBergmanSpace.bergmanMonomialWeight β k *
              ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hcmp k).1 (sq_nonneg _)
    exact invCLM.continuous
  exact { toLinearEquiv := lin, continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

@[simp, grind =]
theorem equivWeightedBergman_apply_of_mem {n : ℕ} (α : Fin n → ℝ) [Fact (∀ i, α i < 0)]
    [Fact (∀ i, -1 < (-α i - 1))] (f : PolydiscDirichletSpace α) {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) : equivWeightedBergman α f z = f z := by
  dsimp [equivWeightedBergman]; simp [hz]

@[simp, grind =]
theorem equivWeightedBergman_symm_apply_of_mem {n : ℕ} (α : Fin n → ℝ) [Fact (∀ i, α i < 0)]
    [Fact (∀ i, -1 < (-α i - 1))] (g : PolydiscWeightedBergmanSpace (fun i ↦ -α i - 1))
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (equivWeightedBergman α).symm g z = g z := by
  dsimp [equivWeightedBergman]
  change mkOfDifferentiableOn α g _ _ z = g z
  simp [hz]

/-- Canonical 1D `ContinuousLinearEquiv` `DiskWeightedBergmanSpace 2 β ≃L[ℂ]
PolydiscDirichletSpace (fun _ : Fin 1 ↦ -(β + 1))` for `-1 < β`. -/
def equivDiskWeightedBergmanTwo (β : ℝ) [hβ : Fact (-1 < β)] :
    DiskWeightedBergmanSpace 2 β ≃L[ℂ] PolydiscDirichletSpace (fun _ : Fin 1 ↦ -(β + 1)) := by
  let _ : Fact (∀ _ : Fin 1, -(β + 1) < 0) := ⟨fun _ ↦ by linarith [hβ.out]⟩
  let β' : Fin 1 → ℝ := fun _ ↦ -(-(β + 1)) - 1
  have hβ'_eq : β' = fun _ ↦ β := by ext; ring
  let _ : Fact (∀ i : Fin 1, -1 < β' i) := ⟨fun _ ↦ by dsimp [β']; linarith [hβ.out]⟩
  have hmp_eval : MeasurePreserving (Function.eval (0 : Fin 1))
      (polydiscWeightedAreaMeasure β') (weightedDiskProbMeasure β) := by
    simp only [polydiscWeightedAreaMeasure_def, hβ'_eq]
    have : IsProbabilityMeasure (weightedDiskProbMeasure β) :=
      isProbabilityMeasure_weightedDiskProbMeasure hβ.out
    simpa using MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 ↦ weightedDiskProbMeasure β) 0
  have hmem_pi : ∀ f : DiskWeightedBergmanSpace 2 β,
      MemLp (fun z : Fin 1 → ℂ ↦ f (z 0)) 2 (polydiscWeightedAreaMeasure β') := fun f ↦ by
    have hprob : MemLp (f : ℂ → ℂ) 2 (weightedDiskProbMeasure β) := by
      rw [weightedDiskProbMeasure_eq_of_gt hβ.out,
        ENNReal.ofReal_eq_coe_nnreal (by linarith [hβ.out])]
      have := f.memLp
      rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at this
      exact this.smul_measure ENNReal.coe_ne_top
    exact hprob.comp_measurePreserving hmp_eval
  have hmem_disk : ∀ g : PolydiscWeightedBergmanSpace β',
      MemLp (fun w : ℂ ↦ g (fun _ ↦ w)) (ENNReal.ofReal 2) (weightedDiskAreaMeasure β) :=
    fun g ↦ by
      have heq_m : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
          (weightedDiskProbMeasure β) (polydiscWeightedAreaMeasure β') := by
        simp only [polydiscWeightedAreaMeasure_def, hβ'_eq]
        exact (MeasureTheory.measurePreserving_funUnique (weightedDiskProbMeasure β) (Fin 1)).symm
      have hg_prob : MemLp (fun w : ℂ ↦ g (fun _ ↦ w)) 2 (weightedDiskProbMeasure β) :=
        g.memLp.comp_measurePreserving heq_m
      have hne0 : ENNReal.ofReal (β + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith [hβ.out])).ne'
      rw [memLp_iff, show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
      have hg_e : eLpNorm (fun w : ℂ ↦ g (fun _ ↦ w)) 2
          (ENNReal.ofReal (β + 1) • weightedDiskAreaMeasure β) < ∞ := by
        simpa [memLp_iff, weightedDiskProbMeasure_eq_of_gt hβ.out] using hg_prob
      rw [eLpNorm_smul_measure_of_ne_zero hne0 _ 2 (weightedDiskAreaMeasure β)] at hg_e
      have hpow0 : ENNReal.ofReal (β + 1) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ 0 := by
        rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by simp [ENNReal.toReal_ofNat]]
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith [hβ.out]))
          ENNReal.ofReal_ne_top).ne'
      have hfin : eLpNorm (fun w : ℂ ↦ g (fun _ ↦ w)) 2 (weightedDiskAreaMeasure β) ≠ ∞ := by
        intro htop
        rw [htop, smul_eq_mul, ENNReal.mul_top hpow0] at hg_e
        exact lt_irrefl ∞ hg_e
      exact lt_top_iff_ne_top.mpr hfin
  let lin1 : DiskWeightedBergmanSpace 2 β ≃ₗ[ℂ] PolydiscWeightedBergmanSpace β' :=
    { toFun := fun f ↦ PolydiscWeightedBergmanSpace.mkOfDifferentiableOn β'
        (fun z ↦ f (z 0)) (f.differentiableOn.comp (differentiable_apply 0).differentiableOn
          fun _ hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
        (hmem_pi f) (fun _ ↦ by dsimp [β']; linarith [hβ.out])
      invFun := fun g ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 β
        (fun w ↦ g (fun _ ↦ w))
        (g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
          fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw)
        (hmem_disk g)
      map_add' := fun _ _ ↦ by ext z hz; simp [hz]
      map_smul' := fun _ _ ↦ by ext z hz; simp [hz]
      left_inv := fun _ ↦ by
        ext w hw
        have hmem1 : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
          mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
        simp [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem,
          PolydiscWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem, hmem1, hw]
      right_inv := fun _ ↦ by
        ext z hz
        have hz0 : z 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
        simp [PolydiscWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem,
          DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem, hz, hz0,
          show (fun _ : Fin 1 ↦ z 0) = z from funext fun i ↦ by fin_cases i; rfl] }
  have hnorm_eq : ∀ f : DiskWeightedBergmanSpace 2 β, ‖lin1 f‖ ^ 2 = (β + 1) * ‖f‖ ^ 2 :=
    fun f ↦ by
      rw [PolydiscWeightedBergmanSpace.norm_sq_eq_integral,
        show ‖f‖ ^ 2 = ‖f‖ ^ (2 : ℝ) by norm_cast, DiskWeightedBergmanSpace.norm_rpow_eq_integral]
      have hae : (fun z : Fin 1 → ℂ ↦ ‖lin1 f z‖ ^ 2) =ᵐ[polydiscWeightedAreaMeasure β']
          fun z ↦ ‖f (z 0)‖ ^ 2 :=
        (ae_mem_unitPolydisc_polydiscWeightedAreaMeasure (fun _ ↦ by
          dsimp [β']; linarith [hβ.out])).mono fun z hz ↦ by simp [lin1, hz]
      have hcomp_eq : ∫ z : Fin 1 → ℂ, ‖f (z 0)‖ ^ 2 ∂polydiscWeightedAreaMeasure β' =
          ∫ w : ℂ, ‖f w‖ ^ 2 ∂weightedDiskProbMeasure β := by
        have heq_m : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ)
            (polydiscWeightedAreaMeasure β') (weightedDiskProbMeasure β) := by
          simp only [polydiscWeightedAreaMeasure_def, hβ'_eq]
          exact MeasureTheory.measurePreserving_funUnique (weightedDiskProbMeasure β) (Fin 1)
        exact heq_m.integral_comp' (fun w : ℂ ↦ ‖f w‖ ^ 2)
      rw [integral_congr_ae hae, hcomp_eq, weightedDiskProbMeasure_eq_of_gt hβ.out,
        integral_smul_measure, ENNReal.toReal_ofReal (by linarith [hβ.out]), smul_eq_mul]
      simp only [Real.rpow_two]
  let toCLM := LinearMap.mkContinuous lin1.toLinearMap (Real.sqrt (β + 1)) fun f ↦ by
    change ‖lin1 f‖ ≤ Real.sqrt (β + 1) * ‖f‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (by linarith [hβ.out]), hnorm_eq]
  let invCLM := LinearMap.mkContinuous lin1.symm.toLinearMap (Real.sqrt (β + 1))⁻¹ fun g ↦ by
    change ‖lin1.symm g‖ ≤ (Real.sqrt (β + 1))⁻¹ * ‖g‖
    rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by linarith [hβ.out])]
    have h1 := (hnorm_eq (lin1.symm g)).symm; rw [lin1.apply_symm_apply] at h1
    have hpos : 0 < β + 1 := by linarith [hβ.out]
    calc ‖lin1.symm g‖ ^ 2 = (β + 1)⁻¹ * ((β + 1) * ‖lin1.symm g‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (β + 1)⁻¹ * ‖g‖ ^ 2 := by rw [h1]
  let e1 : DiskWeightedBergmanSpace 2 β ≃L[ℂ] PolydiscWeightedBergmanSpace β' :=
    { toLinearEquiv := lin1, continuous_toFun := toCLM.continuous
      continuous_invFun := invCLM.continuous }
  exact e1.trans (equivWeightedBergman (fun _ : Fin 1 ↦ -(β + 1))).symm

end WeightedBergmanAndHardyEquiv

end PolydiscDirichletSpace

end Complex
