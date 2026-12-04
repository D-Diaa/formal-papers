/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.Bergman
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Weighted Bergman Bridges on $A_\alpha^2(\mathbb{D})$ and Parameterized Schwarz Conjugations

Develops the weighted Bergman weight sequence
$w^{\mathrm{B},\alpha}_n = \binom{n + \alpha + 1}{n}^{-1}$
($\alpha > -1$), closed-form reproducing kernels, derivative reproducing kernels, and orthonormal
basis on `WeightedHardySpace (weightedBergmanWeight α)`, the Parseval identity and canonical linear
isometric equivalence between `NormalizedWeightedBergmanSpace 2 α` ($A_\alpha^2(\mathbb{D})$) and
`WeightedHardySpace (weightedBergmanWeight α)`, and the parameterized Schwarz conjugation
`WeightedHardySpace.paramSchwarzConj` ($C_{\mu,\eta} f(z) = \mu \overline{f(\overline{\eta z})}$).

## Main declarations

* `Complex.weightedBergmanWeight`, `Complex.weightedBergmanWeight_def`,
  `Complex.weightedBergmanWeight_zero`, `Complex.weightedBergmanWeight_succ`,
  `Complex.weightedBergmanWeight_pos`, `Complex.weightedBergmanWeight_eq_gamma`,
  `Complex.weightedBergmanWeight_zero_param`,
  `Complex.isDiscWeight_weightedBergman`, `Complex.instIsDiscWeightWeightedBergman`:
  the weighted Bergman weight sequence, Gamma representation, and disc-weight admissibility.
* `Complex.weightedKernelSeries_weightedBergman`,
  `Complex.WeightedHardySpace.reproducingKernel_weightedBergman_apply`,
  `Complex.WeightedHardySpace.derivReproducingKernel_weightedBergman_apply`,
  `Complex.WeightedHardySpace.hilbertBasis_weightedBergman_apply`,
  `Complex.WeightedHardySpace.hilbertBasis_weightedBergman_apply_eq_gamma`:
  closed-form kernel series, reproducing kernels, derivative kernels, and orthonormal basis.
* `Complex.WeightedHardySpace.parseval_normalizedWeightedBergman`,
  `Complex.WeightedHardySpace.normalizedWeightedBergmanEquiv`,
  `Complex.WeightedHardySpace.normalizedWeightedBergmanEquiv_def`,
  `Complex.WeightedHardySpace.normalizedWeightedBergmanEquiv_apply_fun`,
  `Complex.WeightedHardySpace.normalizedWeightedBergmanEquiv_symm_apply_fun`,
  `Complex.WeightedHardySpace.coeff_normalizedWeightedBergmanEquiv`,
  `Complex.WeightedHardySpace.norm_normalizedWeightedBergmanEquiv`,
  `Complex.WeightedHardySpace.normalizedWeightedBergmanEquiv_monomial`,
  `Complex.WeightedHardySpace.integral_star_mul_eq_inner_normalizedWeightedBergman`:
  Parseval identity, linear isometric equivalence
  $A_\alpha^2(\mathbb{D}) \simeq H^2(w^{\mathrm{B},\alpha})$, and area-integral inner-product
  bridge.
* `Complex.WeightedHardySpace.paramSchwarzConj`,
  `Complex.WeightedHardySpace.paramSchwarzConj_def`,
  `Complex.WeightedHardySpace.paramSchwarzConj_apply`,
  `Complex.WeightedHardySpace.paramSchwarzConj_symm`,
  `Complex.WeightedHardySpace.isConjugation_paramSchwarzConj`,
  `Complex.WeightedHardySpace.coeff_paramSchwarzConj`,
  `Complex.WeightedHardySpace.paramSchwarzConj_reproducingKernel`,
  `Complex.WeightedHardySpace.paramSchwarzConj_reproducingKernel_apply`,
  `Complex.WeightedHardySpace.paramSchwarzConj_reproducingKernel_weightedBergman_apply`,
  `Complex.WeightedHardySpace.paramSchwarzConj_derivReproducingKernel_apply`,
  `Complex.WeightedHardySpace.paramSchwarzConj_derivReproducingKernel_weightedBergman_apply`:
  parameterized Schwarz conjugation involution $C_{\mu,\eta}$ on `WeightedHardySpace w` and its
  action on reproducing kernels and derivative reproducing kernels.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

/-! ### Section 1: Weighted Bergman Weight Sequence (`α > -1`) -/

section WeightedBergmanWeight

/-- The normalized weighted Bergman weight sequence
`w_n = (risingCoeff (α + 2) n)⁻¹ = n! Γ(α + 2) / Γ(n + α + 2)`. -/
def weightedBergmanWeight (α : ℝ) (n : ℕ) : ℝ :=
  (risingCoeff (α + 2) n)⁻¹

/-- Definitional formula for `Complex.weightedBergmanWeight`. -/
theorem weightedBergmanWeight_def (α : ℝ) (n : ℕ) :
    weightedBergmanWeight α n = (risingCoeff (α + 2) n)⁻¹ := by
  rfl

/-- At `n = 0`, `weightedBergmanWeight α 0 = 1`. -/
@[simp, grind =]
theorem weightedBergmanWeight_zero (α : ℝ) : weightedBergmanWeight α 0 = 1 := by
  rw [weightedBergmanWeight_def, risingCoeff_zero, inv_one]

/-- Recurrence relation for `Complex.weightedBergmanWeight`. -/
theorem weightedBergmanWeight_succ (α : ℝ) (n : ℕ) :
    weightedBergmanWeight α (n + 1) =
      weightedBergmanWeight α n * ((n : ℝ) + 1) / (α + 2 + (n : ℝ)) := by
  rw [weightedBergmanWeight_def, weightedBergmanWeight_def, risingCoeff_succ, inv_div,
    div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- Positivity of `weightedBergmanWeight α n` for `-1 < α`. -/
theorem weightedBergmanWeight_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < weightedBergmanWeight α n := by
  rw [weightedBergmanWeight_def, risingCoeff_def]
  exact inv_pos.mpr (div_pos
    (Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])
    (Nat.cast_pos.mpr (Nat.factorial_pos n)))

private lemma prod_add_two_mul_gamma {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (∏ i ∈ Finset.range n, (α + 2 + (i : ℝ))) * Real.Gamma (α + 2) =
      Real.Gamma ((n : ℝ) + α + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (α + 2 + (n : ℝ)) (Real.Gamma (α + 2)),
      ← mul_assoc, ih]
    have hpos : (n : ℝ) + α + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep := Real.Gamma_add_one hpos
    rw [show ((n + 1 : ℕ) : ℝ) + α + 2 = (n : ℝ) + α + 2 + 1 by push_cast; ring, hstep]
    ring

/-- Gamma-function formula for `Complex.weightedBergmanWeight` when `-1 < α`:
`weightedBergmanWeight α n = n! * Γ(α + 2) / Γ(n + α + 2)`. -/
theorem weightedBergmanWeight_eq_gamma {α : ℝ} (hα : -1 < α) (n : ℕ) :
    weightedBergmanWeight α n =
      (n.factorial : ℝ) * Real.Gamma (α + 2) / Real.Gamma ((n : ℝ) + α + 2) := by
  rw [weightedBergmanWeight_def, risingCoeff_def, inv_div, ← prod_add_two_mul_gamma hα n]
  have hγ : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hprod : ∏ i ∈ Finset.range n, (α + 2 + (i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]).ne'
  field_simp [hγ, hprod]

/-- At `α = 0`, `weightedBergmanWeight 0 n = ((n : ℝ) + 1)⁻¹` recovers the unweighted Bergman
weight. -/
theorem weightedBergmanWeight_zero_param (n : ℕ) :
    weightedBergmanWeight 0 n = ((n : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weightedBergmanWeight_succ, ih, zero_add]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hn1, hn2]
    ring

/-- For `-1 < α`, `Complex.weightedBergmanWeight α` is an admissible disc weight. -/
theorem isDiscWeight_weightedBergman {α : ℝ} (hα : -1 < α) :
    IsDiscWeight (weightedBergmanWeight α) := by
  rw [isDiscWeight_iff_summable_pow_two_mul_div (weightedBergmanWeight_pos hα)]
  intro r hr
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  refine (hasSum_one_sub_mul_rpow_real hr2_nn hr2_lt (α + 2)).summable.congr fun n ↦ ?_
  rw [weightedBergmanWeight_def, div_inv_eq_mul, mul_comm, pow_mul]

/-- Canonical `IsDiscWeight` instance for `Complex.weightedBergmanWeight α` under
`[Fact (-1 < α)]`. -/
instance instIsDiscWeightWeightedBergman (α : ℝ) [Fact (-1 < α)] :
    IsDiscWeight (weightedBergmanWeight α) :=
  isDiscWeight_weightedBergman Fact.out

private lemma weightedBergmanWeight_inv_eq_risingCoeff {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (weightedBergmanWeight α n)⁻¹ = risingCoeff (α + 2) n := by
  have hne : risingCoeff (α + 2) n ≠ 0 := fun h ↦ by
    have hp := weightedBergmanWeight_pos hα n
    rw [weightedBergmanWeight_def, h, inv_zero] at hp
    exact lt_irrefl 0 hp
  rw [weightedBergmanWeight_def]
  exact (eq_inv_of_mul_eq_one_right (inv_mul_cancel₀ hne)).symm

/-- Closed-form kernel series for `Complex.weightedBergmanWeight α` (`-1 < α`) on `ball 0 1`:
`weightedKernelSeries (weightedBergmanWeight α) ζ = (1 - ζ) ^ (-(α + 2) : ℂ)`. -/
theorem weightedKernelSeries_weightedBergman {α : ℝ} (hα : -1 < α) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    weightedKernelSeries (weightedBergmanWeight α) ζ = (1 - ζ) ^ ((-(α + 2) : ℝ) : ℂ) := by
  have h := hasSum_one_sub_mul_cpow (mem_ball_zero_iff.mp hζ) (z := 1) (by simp) (α + 2)
  rw [weightedKernelSeries_def]
  refine (h.congr_fun fun m ↦ ?_).tsum_eq.trans ?_
  · rw [one_pow, mul_one, ← Complex.ofReal_inv, weightedBergmanWeight_inv_eq_risingCoeff hα m]
  · simp

end WeightedBergmanWeight

namespace WeightedHardySpace

/-! ### Section 2: Closed-Form Reproducing Kernels and Orthonormal Basis -/

section ReproducingKernelsAndBasis

/-- Closed-form reproducing kernel on `WeightedHardySpace (weightedBergmanWeight α)`:
`reproducingKernel (weightedBergmanWeight α) hw z = (1 - star w * z) ^ (-(α + 2) : ℂ)`. -/
theorem reproducingKernel_weightedBergman_apply {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel (weightedBergmanWeight α) hw z =
      (1 - star w * z) ^ ((-(α + 2) : ℝ) : ℂ) := by
  have hmul : star w * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_star]
    nlinarith [norm_nonneg w, norm_nonneg z, mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hz]
  rw [reproducingKernel_apply_of_mem _ hw hz]
  have hser : (∑' n : ℕ, (starRingEnd ℂ w * z) ^ n / (weightedBergmanWeight α n : ℂ)) =
      weightedKernelSeries (weightedBergmanWeight α) (star w * z) := by
    rw [weightedKernelSeries_def]
    exact tsum_congr fun n ↦ by rw [div_eq_inv_mul, Complex.star_def]
  rw [hser, weightedKernelSeries_weightedBergman hα hmul]

private lemma descFactorial_mul_risingCoeff {α : ℝ} (n j : ℕ) :
    (((n + j).descFactorial n : ℝ) : ℝ) * risingCoeff (α + 2) (n + j) =
      (∏ i ∈ Finset.range n, (α + 2 + (i : ℝ))) * risingCoeff ((n : ℝ) + α + 2) j := by
  rw [risingCoeff_def, risingCoeff_def, Finset.prod_range_add]
  have hdesc : ((n + j).descFactorial n : ℝ) * (j.factorial : ℝ) = ((n + j).factorial : ℝ) := by
    have h1 : (n + j).descFactorial n * j.factorial = (n + j).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm n.factorial]
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n j)
    exact_mod_cast h1
  have hfac1 : ((n + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hprod : (∏ x ∈ Finset.range j, (α + 2 + ((n + x : ℕ) : ℝ))) =
      ∏ i ∈ Finset.range j, ((n : ℝ) + α + 2 + (i : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hprod]
  calc
    ((n + j).descFactorial n : ℝ) *
        ((∏ i ∈ Finset.range n, (α + 2 + (i : ℝ))) *
          (∏ i ∈ Finset.range j, ((n : ℝ) + α + 2 + (i : ℝ))) / ((n + j).factorial : ℝ))
        = (((n + j).descFactorial n : ℝ) / ((n + j).factorial : ℝ)) *
            (∏ i ∈ Finset.range n, (α + 2 + (i : ℝ))) *
            (∏ i ∈ Finset.range j, ((n : ℝ) + α + 2 + (i : ℝ))) := by ring
    _ = ((j.factorial : ℝ)⁻¹) * (∏ i ∈ Finset.range n, (α + 2 + (i : ℝ))) *
            (∏ i ∈ Finset.range j, ((n : ℝ) + α + 2 + (i : ℝ))) := by
          congr 2
          field_simp [hfac1, hfac2]
          linarith
    _ = (∏ i ∈ Finset.range n, (α + 2 + (i : ℝ))) *
            ((∏ i ∈ Finset.range j, ((n : ℝ) + α + 2 + (i : ℝ))) / (j.factorial : ℝ)) := by ring

/-- Closed-form `n`-th derivative reproducing kernel on
`WeightedHardySpace (weightedBergmanWeight α)`:
`derivReproducingKernel (weightedBergmanWeight α) n hw z =
  (∏ i ∈ Finset.range n, ((α + 2 + i : ℝ) : ℂ)) * z ^ n *
    (1 - star w * z) ^ (-(n + α + 2 : ℝ) : ℂ)`. -/
theorem derivReproducingKernel_weightedBergman_apply {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (n : ℕ) {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    derivReproducingKernel (weightedBergmanWeight α) n hw z =
      (∏ i ∈ Finset.range n, ((α + 2 + (i : ℝ) : ℝ) : ℂ)) * z ^ n *
        (1 - star w * z) ^ ((-(n + α + 2 : ℝ) : ℝ) : ℂ) := by
  set β := weightedBergmanWeight α
  have hsum_f := (derivReproducingKernel β n hw).hasSum_coeff_mul_pow hz
  have hsum_j := (hasSum_one_sub_mul_cpow (c := star w) (z := z)
    (by simpa using mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp hz).le
    ((n : ℝ) + α + 2)).mul_left ((∏ i ∈ Finset.range n, ((α + 2 + (i : ℝ) : ℝ) : ℂ)) * z ^ n)
  have hsum_shifted :
      HasSum (fun k : ℕ ↦ (derivReproducingKernel β n hw).coeff k * z ^ k)
        ((∏ i ∈ Finset.range n, ((α + 2 + (i : ℝ) : ℝ) : ℂ)) * z ^ n *
          (1 - star w * z) ^ ((-(n + α + 2 : ℝ) : ℝ) : ℂ)) := by
    rw [← hasSum_nat_add_iff' n]
    have hvan : ∑ k ∈ Finset.range n, (derivReproducingKernel β n hw).coeff k * z ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [coeff_derivReproducingKernel,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr (Finset.mem_range.mp hk) h)),
          zero_mul]
    rw [hvan, sub_zero]
    refine hsum_j.congr_fun fun j ↦ ?_
    have hkn : n ≤ n + j := Nat.le_add_right n j
    rw [add_comm j n, coeff_derivReproducingKernel, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
      Nat.add_sub_cancel_left]
    have hcoeff_eq :
        (((n + j).descFactorial n : ℝ) : ℂ) / (β (n + j) : ℂ) =
          (∏ i ∈ Finset.range n, ((α + 2 + (i : ℝ) : ℝ) : ℂ)) *
            (risingCoeff ((n : ℝ) + α + 2) j : ℂ) := by
      have hr := descFactorial_mul_risingCoeff (α := α) n j
      rw [← weightedBergmanWeight_inv_eq_risingCoeff hα (n + j), ← div_eq_mul_inv] at hr
      simpa [β, Complex.ofReal_prod] using congrArg (fun r : ℝ ↦ (r : ℂ)) hr
    have hterm :
        (((n + j).descFactorial n : ℝ) : ℂ) * (starRingEnd ℂ w) ^ j / (β (n + j) : ℂ) *
            z ^ (n + j) =
          ((((n + j).descFactorial n : ℝ) : ℂ) / (β (n + j) : ℂ)) *
            ((starRingEnd ℂ w) ^ j * z ^ (n + j)) := by ring
    rw [hterm, hcoeff_eq, pow_add, Complex.star_def]
    ring
  exact hsum_f.unique hsum_shifted

/-- Closed-form formula for the orthonormal basis `hilbertBasis (weightedBergmanWeight α) n` on
`ball (0 : ℂ) 1` in terms of `risingCoeff`. -/
theorem hilbertBasis_weightedBergman_apply {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertBasis (weightedBergmanWeight α) n z =
      ((Real.sqrt (risingCoeff (α + 2) n) : ℝ) : ℂ) * z ^ n := by
  have hpos := weightedBergmanWeight_pos hα n
  have hsqrt : (Real.sqrt (weightedBergmanWeight α n))⁻¹ = Real.sqrt (risingCoeff (α + 2) n) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← Real.sqrt_mul hpos.le, ← weightedBergmanWeight_inv_eq_risingCoeff hα n,
      mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
  rw [hilbertBasis_apply, smul_apply, monomial_apply_of_mem _ n hz, ← Complex.ofReal_inv, hsqrt]

/-- Gamma-function closed-form formula for the orthonormal basis
`hilbertBasis (weightedBergmanWeight α) n` on `ball (0 : ℂ) 1`. -/
theorem hilbertBasis_weightedBergman_apply_eq_gamma {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertBasis (weightedBergmanWeight α) n z =
      ((Real.sqrt (Real.Gamma ((n : ℝ) + α + 2) /
          ((n.factorial : ℝ) * Real.Gamma (α + 2))) : ℝ) : ℂ) * z ^ n := by
  have hα2 : 0 < α + 2 := by linarith
  have hnα2 : 0 ≤ (n : ℝ) + α + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnum : 0 ≤ (n.factorial : ℝ) * Real.Gamma (α + 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos hα2).le
  have hden : 0 ≤ Real.Gamma ((n : ℝ) + α + 2) :=
    (Real.Gamma_pos_of_pos (by linarith)).le
  rw [hilbertBasis_apply, smul_apply, monomial_apply_of_mem _ n hz,
    weightedBergmanWeight_eq_gamma hα n, Real.sqrt_div hnum, Real.sqrt_div hden,
    ← Complex.ofReal_inv, inv_div, ← Real.sqrt_div hden]

end ReproducingKernelsAndBasis

/-! ### Section 3: Parseval Identity and Bridge for `NormalizedWeightedBergmanSpace 2 α` -/

section NormalizedWeightedBergmanBridge

private lemma summable_norm_taylorCoeff_mul_pow_of_holo {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n := by
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ : r / ρ < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)
  have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) ρ) :=
    ⟨hF.mono (ball_subset_ball hρ1.le),
      hF.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hF.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)))
  refine ((summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le) hrρ).mul_left
    (max M 0)).of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) fun n ↦ ?_
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0 hdiff
    (C := max M 0) fun w hw ↦ (hM w hw).trans (le_max_left _ _)
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n
        = (‖iteratedDeriv n F 0‖ * (n.factorial : ℝ)⁻¹) * r ^ n := by
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    _ ≤ ((n.factorial * max M 0 / ρ ^ n) * (n.factorial : ℝ)⁻¹) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hfac.le)) (pow_nonneg hr0 n)
    _ = max M 0 * (r / ρ) ^ n := by
          simp only [ρ, div_pow]
          field_simp [hfac.ne', (by linarith : r + 1 ≠ 0)]

private lemma setLIntegral_ball_enorm_sq_eq_tsum {α : ℝ} (hα : -1 < α) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α =
      ∑' n : ℕ, ENNReal.ofReal
        (‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ^ 2 * weightedBergmanWeight α n) := by
  classical
  let c : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 / (n.factorial : ℂ)
  let F₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator F
  have hF₀_meas : Measurable F₀ := by
    have hp : F₀ = (ball (0 : ℂ) 1).piecewise F 0 := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [F₀, hz]
    rw [hp]
    exact hF.continuousOn.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  have hcongr_ball :
      ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α =
        ∫⁻ z, ‖F₀ z‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α := by
    rw [← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [F₀, hz]
    · simp [F₀, hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hcongr_ball,
    lintegral_normalizedWeightedDiskAreaMeasure hα (hF₀_meas.eNorm.pow_const 2)]
  have hinner_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
        (∫⁻ ψ : AddCircle (1 : ℝ),
          ‖F₀ ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ (2 : ℝ)
            ∂PolydiscHardyCore.unitCircleMeasure) =
        ∑' n : ℕ,
          ENNReal.ofReal (‖c n‖ ^ 2) *
            ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ n) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hα1 : 0 < α + 1 := by linarith
    have hdens_nn : 0 ≤ 2 * (α + 1) * r * (1 - r ^ 2) ^ α := by positivity
    let b : ℕ → ℂ := fun n ↦ c n * (r : ℂ) ^ n
    have hb_norm : Summable fun n : ℕ ↦ ‖b n‖ := by
      refine (summable_norm_taylorCoeff_mul_pow_of_holo hF hr0.le hr1).congr fun n ↦ ?_
      dsimp only [b, c]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    let f_circ : AddCircle (1 : ℝ) → ℂ := fun ψ ↦ F ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
    have hf_hasSum : ∀ ψ : AddCircle (1 : ℝ),
        HasSum (fun n : ℕ ↦ b n * PolydiscHardyCore.circleChar ψ ^ n) (f_circ ψ) := fun ψ ↦ by
      have hz_mem : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr1
      refine (Complex.hasSum_taylorSeries_on_ball hF hz_mem).congr_fun fun n ↦ ?_
      simp only [b, c, sub_zero, smul_eq_mul, div_eq_inv_mul, mul_pow]
      ring
    have hparseval := hasSum_norm_sq_unitCircle hb_norm hf_hasSum
    have hb_sq : ∀ n : ℕ, ‖b n‖ ^ 2 = ‖c n‖ ^ 2 * (r ^ 2) ^ n := fun n ↦ by
      simp only [b, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
      ring
    simp_rw [hb_sq] at hparseval
    have hcont_f2 : Continuous fun ψ : AddCircle (1 : ℝ) ↦ ‖f_circ ψ‖ ^ 2 := by
      refine (Continuous.norm ?_).pow 2
      exact hF.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun ψ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
          exact hr1
    have hint_f2 : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ ‖f_circ ψ‖ ^ 2)
        PolydiscHardyCore.unitCircleMeasure :=
      hcont_f2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hofReal_int := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_f2
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← hparseval.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hparseval.summable] at hofReal_int
    have hcongr_circ :
        (∫⁻ ψ : AddCircle (1 : ℝ),
          ‖F₀ ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ (2 : ℝ)
            ∂PolydiscHardyCore.unitCircleMeasure) =
          ∫⁻ ψ : AddCircle (1 : ℝ),
            ENNReal.ofReal (‖f_circ ψ‖ ^ 2) ∂PolydiscHardyCore.unitCircleMeasure := by
      refine lintegral_congr fun ψ ↦ ?_
      have hz_mem : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr1
      simp only [F₀, f_circ, indicator_of_mem hz_mem, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_cast
    rw [hcongr_circ, ← hofReal_int, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul hdens_nn, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_r]
  have hmeas_term : ∀ n : ℕ, Measurable fun r : ℝ ↦
      ENNReal.ofReal (‖c n‖ ^ 2) *
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ n) := fun n ↦
    measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp
      ((((measurable_const.mul measurable_id).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const α))).mul
        ((measurable_id.pow_const 2).pow_const n)))
  rw [MeasureTheory.lintegral_tsum fun n ↦ (hmeas_term n).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  have hmeas_r : Measurable fun r : ℝ ↦
      ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ n) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((measurable_const.mul measurable_id).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const α))).mul
        ((measurable_id.pow_const 2).pow_const n))
  rw [lintegral_const_mul _ hmeas_r, lintegral_radial_pow_mul_one_sub_sq_rpow hα n,
    ← weightedBergmanWeight_def, ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- **Parseval's identity in $A_\alpha^2(\mathbb{D})$**: for `-1 < α` and
`f : NormalizedWeightedBergmanSpace 2 α`, the weighted squared norms of the Taylor coefficients of
`f` at `0` sum to `‖f‖ ^ 2`. -/
theorem parseval_normalizedWeightedBergman {α : ℝ} (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace 2 α) :
    HasSum
      (fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * weightedBergmanWeight α n)
      (‖f‖ ^ 2) := by
  let a : ℕ → ℝ := fun n ↦
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * weightedBergmanWeight α n
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    mul_nonneg (sq_nonneg _) (weightedBergmanWeight_pos hα n).le
  have hnorm_enn :
      ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α =
        ENNReal.ofReal (‖f‖ ^ 2) := by
    have hf_eq := NormalizedWeightedBergmanSpace.lintegral_enorm_rpow_eq_ofReal_norm_rpow
      (by norm_num : (0 : ℝ) < 2) f
    rw [Real.rpow_two] at hf_eq
    rw [← hf_eq, ← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz]
    · simp [hz, f.eq_zero_of_notMem hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htsum_eq : ∑' n : ℕ, ENNReal.ofReal (a n) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hnorm_enn]
    exact (setLIntegral_ball_enorm_sq_eq_tsum hα f.differentiableOn).symm
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ ‖f‖ ^ 2 := fun N ↦ by
    have hle_enn : ENNReal.ofReal (∑ n ∈ Finset.range N, a n) ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ ha_nn n), ← htsum_eq]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle_enn
  have hsum : Summable a := summable_of_sum_range_le ha_nn hfin_le
  have hreal_eq : ∑' n : ℕ, a n = ‖f‖ ^ 2 := by
    have henn : ENNReal.ofReal (∑' n : ℕ, a n) = ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg ha_nn hsum, htsum_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nn) (sq_nonneg _)).mp henn
  exact hreal_eq ▸ hsum.hasSum

private lemma lintegral_guardedEnormRpow_lt_top_of_weightedBergman {α : ℝ} (hα : -1 < α)
    [Fact (-1 < α)] (g : WeightedHardySpace (weightedBergmanWeight α)) :
    ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow 2 (g z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤ := by
  have hcongr :
      (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow 2 (g z) ∂normalizedWeightedDiskAreaMeasure α) =
        ∫⁻ z in ball (0 : ℂ) 1, ‖g z‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α := by
    refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
    exact guardedEnormRpow_of_pos (by norm_num : (0 : ℝ) < 2) (g z)
  rw [hcongr, setLIntegral_ball_enorm_sq_eq_tsum hα g.differentiableOn]
  have hterm :
      (fun n : ℕ ↦
        ENNReal.ofReal (‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 *
          weightedBergmanWeight α n)) =
      fun n : ℕ ↦ ENNReal.ofReal (‖g.coeff n‖ ^ 2 * weightedBergmanWeight α n) := by
    funext n
    rw [g.coeff_eq_iteratedDeriv n]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (sq_nonneg _) (weightedBergmanWeight_pos hα n).le)
    g.summable_norm_sq_mul]
  exact ENNReal.ofReal_lt_top

/-- Canonical complex-linear equivalence between `NormalizedWeightedBergmanSpace 2 α`
($A_\alpha^2(\mathbb{D})$) and `WeightedHardySpace (weightedBergmanWeight α)`, preserving pointwise
values on `ℂ` and Hilbert-space norms. -/
def normalizedWeightedBergmanEquiv (α : ℝ) (hα : -1 < α) [Fact (-1 < α)] :
    NormalizedWeightedBergmanSpace 2 α ≃ₗ[ℂ] WeightedHardySpace (weightedBergmanWeight α) where
  toFun f :=
    ofHolomorphicOn (β := weightedBergmanWeight α) f f.differentiableOn
      (parseval_normalizedWeightedBergman hα f).summable
  invFun g :=
    NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α g g.differentiableOn
      (lintegral_guardedEnormRpow_lt_top_of_weightedBergman hα g)
  left_inv f := NormalizedWeightedBergmanSpace.ext fun z hz ↦ by
    rw [NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 α _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz]
  right_inv g := ext fun z hz ↦ by
    rw [ofHolomorphicOn_apply_of_mem _ _ _ hz,
      NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 α _ _ _ hz]
  map_add' f₁ f₂ := ext fun z hz ↦ by
    rw [add_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      NormalizedWeightedBergmanSpace.add_apply]
  map_smul' c f := ext fun z hz ↦ by
    rw [RingHom.id_apply, smul_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, NormalizedWeightedBergmanSpace.smul_apply]

/-- Definitional function-level characterization of `normalizedWeightedBergmanEquiv`. -/
theorem normalizedWeightedBergmanEquiv_def {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (f : NormalizedWeightedBergmanSpace 2 α) :
    (normalizedWeightedBergmanEquiv α hα f : ℂ → ℂ) = f := by
  funext z
  change (ofHolomorphicOn (β := weightedBergmanWeight α) (f : ℂ → ℂ) f.differentiableOn
    (parseval_normalizedWeightedBergman hα f).summable) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact ofHolomorphicOn_apply_of_mem _ _ _ hz
  · rw [ofHolomorphicOn_apply_of_notMem _ _ _ hz, f.eq_zero_of_notMem hz]

/-- `normalizedWeightedBergmanEquiv` preserves pointwise function values on `ℂ`. -/
@[simp, grind =]
theorem normalizedWeightedBergmanEquiv_apply_fun {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (f : NormalizedWeightedBergmanSpace 2 α) (z : ℂ) :
    normalizedWeightedBergmanEquiv α hα f z = f z :=
  congrFun (normalizedWeightedBergmanEquiv_def hα f) z

/-- `(normalizedWeightedBergmanEquiv α hα).symm` preserves pointwise function values on `ℂ`. -/
@[simp, grind =]
theorem normalizedWeightedBergmanEquiv_symm_apply_fun {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (g : WeightedHardySpace (weightedBergmanWeight α)) (z : ℂ) :
    (normalizedWeightedBergmanEquiv α hα).symm g z = g z := by
  change (NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α (g : ℂ → ℂ) g.differentiableOn
    (lintegral_guardedEnormRpow_lt_top_of_weightedBergman hα g)) z = g z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 α _ _ _ hz
  · rw [NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem 2 α _ _ _ hz,
      g.eq_zero_of_notMem hz]

/-- `normalizedWeightedBergmanEquiv` preserves Taylor coefficients at `0`. -/
@[simp, grind =]
theorem coeff_normalizedWeightedBergmanEquiv {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (f : NormalizedWeightedBergmanSpace 2 α) (n : ℕ) :
    (normalizedWeightedBergmanEquiv α hα f).coeff n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  change (ofHolomorphicOn (β := weightedBergmanWeight α) (f : ℂ → ℂ) f.differentiableOn
    (parseval_normalizedWeightedBergman hα f).summable).coeff n =
      iteratedDeriv n f 0 / (n.factorial : ℂ)
  rw [coeff_ofHolomorphicOn]

/-- `normalizedWeightedBergmanEquiv` is an isometry:
`‖normalizedWeightedBergmanEquiv α hα f‖ = ‖f‖`. -/
theorem norm_normalizedWeightedBergmanEquiv {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (f : NormalizedWeightedBergmanSpace 2 α) :
    ‖normalizedWeightedBergmanEquiv α hα f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (NormalizedWeightedBergmanSpace.norm_nonneg f)).mp ?_
  rw [norm_sq_eq_tsum, ← (parseval_normalizedWeightedBergman hα f).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_normalizedWeightedBergmanEquiv]

/-- `normalizedWeightedBergmanEquiv` sends `NormalizedWeightedBergmanSpace.monomial 2 α hα n` to
`WeightedHardySpace.monomial (weightedBergmanWeight α) n`. -/
@[simp]
theorem normalizedWeightedBergmanEquiv_monomial (α : ℝ) (hα : -1 < α) [Fact (-1 < α)] (n : ℕ) :
    normalizedWeightedBergmanEquiv α hα (NormalizedWeightedBergmanSpace.monomial 2 α hα n) =
      monomial (weightedBergmanWeight α) n := by
  ext z hz
  rw [normalizedWeightedBergmanEquiv_apply_fun,
    NormalizedWeightedBergmanSpace.monomial_apply_of_mem 2 α hα n hz, monomial_apply_of_mem _ n hz]

private lemma memLp_normalizedWeightedBergman {α : ℝ} (f : NormalizedWeightedBergmanSpace 2 α) :
    MemLp f 2 (normalizedWeightedDiskAreaMeasure α) := by
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    f.measurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hlt := f.lintegral_lt_top
  simp_rw [guardedEnormRpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt
  exact hlt.ne

private def weightedBergmanToL2 (α : ℝ) (hα : -1 < α) [Fact (-1 < α)] :
    WeightedHardySpace (weightedBergmanWeight α) →ₗᵢ[ℂ]
      Lp ℂ 2 (normalizedWeightedDiskAreaMeasure α) where
  toFun g := (memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g)).toLp
    ((normalizedWeightedBergmanEquiv α hα).symm g)
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp
        (memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm (g₁ + g₂))),
       Lp.coeFn_add
         ((memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g₁)).toLp
           ((normalizedWeightedBergmanEquiv α hα).symm g₁))
         ((memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g₂)).toLp
           ((normalizedWeightedBergmanEquiv α hα).symm g₂)),
       MemLp.coeFn_toLp
         (memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g₁)),
       MemLp.coeFn_toLp
         (memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g₂))]
      with z h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2, map_add, NormalizedWeightedBergmanSpace.add_apply]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp
        (memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm (c • g))),
       Lp.coeFn_smul c
         ((memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g)).toLp
           ((normalizedWeightedBergmanEquiv α hα).symm g)),
       MemLp.coeFn_toLp
         (memLp_normalizedWeightedBergman ((normalizedWeightedBergmanEquiv α hα).symm g))]
      with z hcg hsmul hg
    rw [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, hg, map_smul,
      NormalizedWeightedBergmanSpace.smul_apply, smul_eq_mul]
  norm_map' g := by
    set f := (normalizedWeightedBergmanEquiv α hα).symm g
    have heq_f : ‖(memLp_normalizedWeightedBergman f).toLp f‖ = ‖f‖ := by
      rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        f.measurable.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
      exact (NormalizedWeightedBergmanSpace.norm_def (by norm_num : (0 : ℝ) < 2) f).symm
    change ‖(memLp_normalizedWeightedBergman f).toLp f‖ = ‖g‖
    rw [heq_f, ← norm_normalizedWeightedBergmanEquiv hα f]
    simp [f]

/-- Area-integral inner-product bridge for $A_\alpha^2(\mathbb{D})$: the $L^2(\mathbb{D},
\mathrm{d}A_\alpha)$ inner product of `f, g : NormalizedWeightedBergmanSpace 2 α` equals the
weighted Hardy inner product
`⟪normalizedWeightedBergmanEquiv α hα f, normalizedWeightedBergmanEquiv α hα g⟫_ℂ`. -/
theorem integral_star_mul_eq_inner_normalizedWeightedBergman {α : ℝ} (hα : -1 < α) [Fact (-1 < α)]
    (f g : NormalizedWeightedBergmanSpace 2 α) :
    ∫ z, star (f z) * g z ∂normalizedWeightedDiskAreaMeasure α =
      ⟪normalizedWeightedBergmanEquiv α hα f, normalizedWeightedBergmanEquiv α hα g⟫_ℂ := by
  have hinner_L2 :
      ⟪weightedBergmanToL2 α hα (normalizedWeightedBergmanEquiv α hα f),
        weightedBergmanToL2 α hα (normalizedWeightedBergmanEquiv α hα g)⟫_ℂ =
        ∫ z, star (f z) * g z ∂normalizedWeightedDiskAreaMeasure α := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards
      [MemLp.coeFn_toLp (memLp_normalizedWeightedBergman
        ((normalizedWeightedBergmanEquiv α hα).symm (normalizedWeightedBergmanEquiv α hα f))),
       MemLp.coeFn_toLp (memLp_normalizedWeightedBergman
        ((normalizedWeightedBergmanEquiv α hα).symm (normalizedWeightedBergmanEquiv α hα g)))]
      with z hf hg
    change ⟪((memLp_normalizedWeightedBergman _).toLp _ : ℂ → ℂ) z,
      ((memLp_normalizedWeightedBergman _).toLp _ : ℂ → ℂ) z⟫_ℂ = _
    rw [hf, hg, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, RCLike.inner_apply,
      Complex.star_def, mul_comm]
  rw [← hinner_L2, (weightedBergmanToL2 α hα).inner_map_map]

end NormalizedWeightedBergmanBridge

/-! ### Section 4: Parameterized Schwarz Conjugation $C_{\mu,\eta}$ -/

section ParameterizedSchwarzConjugation

private lemma circle_mul_star_self (u : Circle) : (u : ℂ) * star (u : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
    Complex.ofReal_one]

private lemma star_circle_mul_self (u : Circle) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [mul_comm, circle_mul_star_self]

/-- The parameterized Schwarz conjugation involution
`C_{μ,η} f(z) = μ * star (f (star (η * z)))` (`μ, η : Circle`) on `WeightedHardySpace w`. -/
def paramSchwarzConj (w : ℕ → ℝ) [IsDiscWeight w] (μ η : Circle) :
    WeightedHardySpace w ≃ₗᵢ⋆[ℂ] WeightedHardySpace w where
  toFun f := (μ : ℂ) • rotationIso w η (schwarzConj w f)
  invFun f := (μ : ℂ) • rotationIso w η (schwarzConj w f)
  map_add' f g := by simp only [map_add, smul_add]
  map_smul' c f := by
    simp only [map_smulₛₗ, smul_comm (μ : ℂ), RingHom.id_apply]
  left_inv f := by
    refine ext_coeff fun n ↦ ?_
    simp only [coeff_smul, coeff_rotationIso, coeff_schwarzConj, star_mul, star_pow, star_star]
    calc
      (μ : ℂ) * ((η : ℂ) ^ n * (f.coeff n * star (η : ℂ) ^ n * star (μ : ℂ)))
          = ((μ : ℂ) * star (μ : ℂ)) * (((η : ℂ) * star (η : ℂ)) ^ n) * f.coeff n := by
            rw [mul_pow]; ring
      _ = f.coeff n := by
            rw [circle_mul_star_self, circle_mul_star_self, one_pow, one_mul, one_mul]
  right_inv f := by
    refine ext_coeff fun n ↦ ?_
    simp only [coeff_smul, coeff_rotationIso, coeff_schwarzConj, star_mul, star_pow, star_star]
    calc
      (μ : ℂ) * ((η : ℂ) ^ n * (f.coeff n * star (η : ℂ) ^ n * star (μ : ℂ)))
          = ((μ : ℂ) * star (μ : ℂ)) * (((η : ℂ) * star (η : ℂ)) ^ n) * f.coeff n := by
            rw [mul_pow]; ring
      _ = f.coeff n := by
            rw [circle_mul_star_self, circle_mul_star_self, one_pow, one_mul, one_mul]
  norm_map' f := by
    change ‖(μ : ℂ) • rotationIso w η (schwarzConj w f)‖ = ‖f‖
    rw [norm_smul, Circle.norm_coe, one_mul, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]

/-- Definitional formula for `WeightedHardySpace.paramSchwarzConj`. -/
theorem paramSchwarzConj_def (w : ℕ → ℝ) [IsDiscWeight w] (μ η : Circle)
    (f : WeightedHardySpace w) :
    paramSchwarzConj w μ η f = (μ : ℂ) • rotationIso w η (schwarzConj w f) := by
  rfl

variable {w : ℕ → ℝ} [IsDiscWeight w]

/-- Pointwise evaluation of `WeightedHardySpace.paramSchwarzConj` on all of `ℂ`. -/
@[simp, grind =]
theorem paramSchwarzConj_apply {μ η : Circle} (f : WeightedHardySpace w) (z : ℂ) :
    paramSchwarzConj w μ η f z = (μ : ℂ) * star (f (star ((η : ℂ) * z))) := by
  rw [paramSchwarzConj_def, smul_apply, rotationIso_apply, schwarzConj_apply]

/-- `WeightedHardySpace.paramSchwarzConj` is its own inverse. -/
@[simp]
theorem paramSchwarzConj_symm {μ η : Circle} :
    (paramSchwarzConj w μ η).symm = paramSchwarzConj w μ η := by
  rfl

/-- `WeightedHardySpace.paramSchwarzConj` is a conjugation in the sense of
`InnerProductSpace.IsConjugation`. -/
theorem isConjugation_paramSchwarzConj (μ η : Circle) :
    InnerProductSpace.IsConjugation (paramSchwarzConj w μ η) :=
  fun f ↦ by
    ext z hz
    simp only [paramSchwarzConj_apply, star_mul, star_star]
    rw [mul_right_comm (η : ℂ) z, circle_mul_star_self, one_mul, mul_left_comm,
      circle_mul_star_self, mul_one]

/-- `paramSchwarzConj` sends the `n`-th Taylor coefficient to
`(μ : ℂ) * (η : ℂ) ^ n * star (f.coeff n)`. -/
@[simp, grind =]
theorem coeff_paramSchwarzConj {μ η : Circle} (f : WeightedHardySpace w) (n : ℕ) :
    (paramSchwarzConj w μ η f).coeff n = (μ : ℂ) * (η : ℂ) ^ n * star (f.coeff n) := by
  rw [paramSchwarzConj_def, coeff_smul, coeff_rotationIso, coeff_schwarzConj, mul_assoc]

/-- Action of `paramSchwarzConj` on reproducing kernels:
`paramSchwarzConj w μ η (reproducingKernel w hu) = (μ : ℂ) • reproducingKernel w hv` where
`v = star (η : ℂ) * star u`. -/
@[simp]
theorem paramSchwarzConj_reproducingKernel {μ η : Circle} {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) :
    paramSchwarzConj w μ η (reproducingKernel w hu) =
      (μ : ℂ) • reproducingKernel w
        (by simpa [norm_mul] using hu : star (η : ℂ) * star u ∈ ball (0 : ℂ) 1) := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_paramSchwarzConj, coeff_smul, coeff_reproducingKernel, coeff_reproducingKernel]
  simp only [Complex.star_def, map_div₀, map_pow, map_mul, Complex.conj_conj,
    Complex.conj_ofReal, mul_pow, mul_div_assoc']
  ring

/-- Pointwise evaluation of `paramSchwarzConj w μ η (reproducingKernel w hu)` on
`ball (0 : ℂ) 1`. -/
theorem paramSchwarzConj_reproducingKernel_apply {μ η : Circle} {u z : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    paramSchwarzConj w μ η (reproducingKernel w hu) z =
      (μ : ℂ) * weightedKernelSeries w ((η : ℂ) * u * z) := by
  have hv : star (η : ℂ) * star u ∈ ball (0 : ℂ) 1 := by simpa [norm_mul] using hu
  rw [paramSchwarzConj_reproducingKernel hu, smul_apply, reproducingKernel_apply_of_mem w hv hz,
    weightedKernelSeries_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [div_eq_inv_mul, Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_conj, mul_assoc]

/-- Closed-form pointwise evaluation of `paramSchwarzConj` on reproducing kernels of
`WeightedHardySpace (weightedBergmanWeight α)`. -/
theorem paramSchwarzConj_reproducingKernel_weightedBergman_apply {α : ℝ} (hα : -1 < α)
    [Fact (-1 < α)] {μ η : Circle} {u z : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    paramSchwarzConj (weightedBergmanWeight α) μ η
        (reproducingKernel (weightedBergmanWeight α) hu) z =
      (μ : ℂ) * (1 - (η : ℂ) * u * z) ^ ((-(α + 2) : ℝ) : ℂ) := by
  have hmem : (η : ℂ) * u * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_mul, Circle.norm_coe, one_mul]
    nlinarith [norm_nonneg u, norm_nonneg z, mem_ball_zero_iff.mp hu, mem_ball_zero_iff.mp hz]
  rw [paramSchwarzConj_reproducingKernel_apply hu hz,
    weightedKernelSeries_weightedBergman hα hmem]

/-- Pointwise series formula for `paramSchwarzConj w μ η (derivReproducingKernel w k hu)` on
`ball (0 : ℂ) 1`. -/
theorem paramSchwarzConj_derivReproducingKernel_apply {μ η : Circle} (k : ℕ) {u z : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    paramSchwarzConj w μ η (derivReproducingKernel w k hu) z =
      (μ : ℂ) * ((η : ℂ) * z) ^ k *
        ∑' m : ℕ, (((m + k).descFactorial k : ℝ) : ℂ) * ((η : ℂ) * u * z) ^ m /
          (w (m + k) : ℂ) := by
  let g := paramSchwarzConj w μ η (derivReproducingKernel w k hu)
  have hg_sum := g.hasSum_coeff_mul_pow hz
  have hshift := (hasSum_nat_add_iff' k).mpr hg_sum
  have hvan : ∑ i ∈ Finset.range k, g.coeff i * z ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [g, coeff_paramSchwarzConj, coeff_derivReproducingKernel,
        not_le.mpr (Finset.mem_range.mp hi)]
  rw [hvan, sub_zero] at hshift
  have heq : (fun m : ℕ ↦ g.coeff (m + k) * z ^ (m + k)) =
      fun m : ℕ ↦ ((μ : ℂ) * ((η : ℂ) * z) ^ k) *
        ((((m + k).descFactorial k : ℝ) : ℂ) * ((η : ℂ) * u * z) ^ m / (w (m + k) : ℂ)) := by
    funext m
    have hkm : k ≤ m + k := Nat.le_add_left k m
    simp only [g, coeff_paramSchwarzConj, coeff_derivReproducingKernel, hkm, ↓reduceIte,
      Nat.add_sub_cancel, star_div₀, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, pow_add, mul_pow]
    ring
  rw [heq] at hshift
  rw [← tsum_mul_left]
  exact hshift.tsum_eq.symm

/-- Closed-form pointwise formula for `paramSchwarzConj` applied to the `k`-th derivative
reproducing kernel on `WeightedHardySpace (weightedBergmanWeight α)`. -/
theorem paramSchwarzConj_derivReproducingKernel_weightedBergman_apply {α : ℝ} (hα : -1 < α)
    [Fact (-1 < α)] {μ η : Circle} (k : ℕ) {u z : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    paramSchwarzConj (weightedBergmanWeight α) μ η
        (derivReproducingKernel (weightedBergmanWeight α) k hu) z =
      (μ : ℂ) * (∏ i ∈ Finset.range k, ((α + 2 + (i : ℝ) : ℝ) : ℂ)) * ((η : ℂ) * z) ^ k *
        (1 - (η : ℂ) * u * z) ^ ((-(k + α + 2 : ℝ) : ℝ) : ℂ) := by
  rw [paramSchwarzConj_derivReproducingKernel_apply k hu hz]
  have hmul_lt : ‖(η : ℂ) * u‖ < 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp hu
  have hsum := (hasSum_one_sub_mul_cpow hmul_lt (mem_ball_zero_iff.mp hz).le
    ((k : ℝ) + α + 2)).mul_left (∏ i ∈ Finset.range k, ((α + 2 + (i : ℝ) : ℝ) : ℂ))
  have hcongr :
      (fun m : ℕ ↦
        (((m + k).descFactorial k : ℝ) : ℂ) * ((η : ℂ) * u * z) ^ m /
          (weightedBergmanWeight α (m + k) : ℂ)) =
      fun m : ℕ ↦
        (∏ i ∈ Finset.range k, ((α + 2 + (i : ℝ) : ℝ) : ℂ)) *
          ((risingCoeff ((k : ℝ) + α + 2) m : ℂ) * ((η : ℂ) * u) ^ m * z ^ m) := by
    funext m
    have hinv : (weightedBergmanWeight α (m + k) : ℂ)⁻¹ =
        (risingCoeff (α + 2) (m + k) : ℂ) := by
      rw [← Complex.ofReal_inv, weightedBergmanWeight_inv_eq_risingCoeff hα (m + k)]
    have hr := congrArg (fun r : ℝ ↦ (r : ℂ)) (descFactorial_mul_risingCoeff (α := α) k m)
    rw [add_comm k m] at hr
    simp only [div_eq_mul_inv, hinv, Complex.ofReal_mul, Complex.ofReal_prod] at hr ⊢
    rw [mul_right_comm _ (((η : ℂ) * u * z) ^ m), hr, mul_pow]
    ring
  rw [hcongr, hsum.tsum_eq]
  ring

end ParameterizedSchwarzConjugation

end WeightedHardySpace

end Complex
