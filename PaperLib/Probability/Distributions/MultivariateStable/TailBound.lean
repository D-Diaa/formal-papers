/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.MultivariateStable.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import TauCeti.Analysis.SpecialFunctions.Gamma.FractionalMoment
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Euclidean Norm Tail Bounds for Multivariate Symmetric α-Stable Laws

Non-asymptotic Euclidean norm tail bounds for multivariate symmetric `α`-stable probability
measures on finite-dimensional real inner product spaces:
1. The symmetric stable fractional-moment tail constant `symmStableTailConst`, its positivity,
   Euler reflection formula, Cauchy/Gaussian evaluations, and exact `α / 2`-moment formulas.
2. Coordinate `α`-power and square-root directional scale-power sum bounds on the unit sphere over
   arbitrary finite orthonormal bases.
3. The Byczkowski–Nolan–Rajput `R ^ (-α / 2)` Euclidean norm tail bound, its `ε`-threshold
   corollary, and `HasLaw` companions for random vectors.
4. Univariate characteristic-function truncation tail bounds and the sharp `R ^ (-α)` multivariate
   Euclidean norm tail bound across all `α ∈ (0, 2]`.
5. Scale-homogeneity sharpness under standard Lean axioms refuting
   `(Γ.real Set.univ) ^ (1 / α) / R ^ (α / 2)` bounds for `α ∈ (0, 2)` and `[Nontrivial]`
   active witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.symmStableTailConst`, `ProbabilityTheory.symmStableTailConst_pos`,
  `ProbabilityTheory.symmStableTailConst_one`, `ProbabilityTheory.symmStableTailConst_two`,
  `ProbabilityTheory.symmStableTailConst_eq_div_gamma_cos`,
  `ProbabilityTheory.integral_abs_rpow_half_stableMeasure`,
  `ProbabilityTheory.integral_abs_inner_rpow_half_multivariateSymmStable`.
* `ProbabilityTheory.sum_abs_inner_rpow_le`, `ProbabilityTheory.sum_spectralScalePow_le`,
  `ProbabilityTheory.sum_sqrt_spectralScalePow_le`.
* `ProbabilityTheory.measureReal_norm_gt_multivariateSymmStable_le`,
  `ProbabilityTheory.measureReal_norm_gt_multivariateSymmStable_le_of_rpow_ge`,
  `ProbabilityTheory.HasLaw.measureReal_norm_gt_le_of_multivariateSymmStable`,
  `ProbabilityTheory.HasLaw.measureReal_norm_gt_le_of_rpow_ge`.
* `ProbabilityTheory.measureReal_abs_gt_le_integral_re_charFun`,
  `ProbabilityTheory.measureReal_abs_gt_stableMeasure_le`,
  `ProbabilityTheory.measureReal_norm_gt_multivariateSymmStable_le_rpow_neg_alpha`,
  `ProbabilityTheory.HasLaw.measureReal_norm_gt_le_rpow_neg_alpha`.
* `ProbabilityTheory.not_forall_measureReal_norm_gt_le_rpow_inv_alpha_of_ne_zero`,
  `ProbabilityTheory.not_forall_measureReal_norm_gt_le_rpow_inv_alpha`,
  `ProbabilityTheory.exists_pos_tail_and_le_byczkowski_euclidean2`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Symmetric Stable Fractional-Moment Tail Constant -/

section SymmStableTailConst

/-- Symmetric stable fractional-moment tail constant
`2 * Real.Gamma (α / 2) * Real.sin (Real.pi * α / 4) / Real.sqrt Real.pi`. -/
def symmStableTailConst (α : ℝ) : ℝ :=
  2 * Real.Gamma (α / 2) * Real.sin (Real.pi * α / 4) / Real.sqrt Real.pi

theorem symmStableTailConst_def (α : ℝ) :
    symmStableTailConst α =
      2 * Real.Gamma (α / 2) * Real.sin (Real.pi * α / 4) / Real.sqrt Real.pi := by rfl

/-- `symmStableTailConst α` is strictly positive throughout `α ∈ (0, 2]`. -/
theorem symmStableTailConst_pos {α : ℝ} (hα : α ∈ Ioc 0 2) :
    0 < symmStableTailConst α := by
  rw [symmStableTailConst_def]
  refine div_pos (mul_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (half_pos hα.1))) ?_)
    (Real.sqrt_pos.mpr Real.pi_pos)
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hα.1) (by norm_num))
    (by nlinarith [Real.pi_pos, hα.2])

/-- At the Cauchy index `α = 1`, `symmStableTailConst 1 = Real.sqrt 2`. -/
@[simp, grind =] theorem symmStableTailConst_one : symmStableTailConst 1 = Real.sqrt 2 := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [symmStableTailConst_def, Real.Gamma_one_half_eq,
    show Real.pi * 1 / 4 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  field_simp [hsqrt]

/-- At the Gaussian boundary `α = 2`, `symmStableTailConst 2 = 2 / Real.sqrt Real.pi`. -/
@[simp, grind =] theorem symmStableTailConst_two :
    symmStableTailConst 2 = 2 / Real.sqrt Real.pi := by
  rw [symmStableTailConst_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
    show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  ring

/-- Euler reflection identity for `symmStableTailConst` on `α ∈ (0, 2)`. -/
theorem symmStableTailConst_eq_div_gamma_cos {α : ℝ} (hα : α ∈ Ioo 0 2) :
    symmStableTailConst α =
      Real.sqrt Real.pi / (Real.Gamma (1 - α / 2) * Real.cos (Real.pi * α / 4)) := by
  have hθ_pos : 0 < Real.pi * α / 4 := div_pos (mul_pos Real.pi_pos hα.1) (by norm_num)
  have hθ_lt : Real.pi * α / 4 < Real.pi / 2 := by nlinarith [Real.pi_pos, hα.2]
  have hsin : Real.sin (Real.pi * α / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).ne'
  have hcos : Real.cos (Real.pi * α / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'
  have hΓ : Real.Gamma (1 - α / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [hα.2])).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrefl := Real.Gamma_mul_Gamma_one_sub (α / 2)
  rw [show Real.pi * (α / 2) = 2 * (Real.pi * α / 4) by ring, Real.sin_two_mul] at hrefl
  have hprod : Real.Gamma (α / 2) * Real.Gamma (1 - α / 2) *
      (2 * Real.sin (Real.pi * α / 4) * Real.cos (Real.pi * α / 4)) = Real.pi := by
    have h2sc : 2 * Real.sin (Real.pi * α / 4) * Real.cos (Real.pi * α / 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
    exact (eq_div_iff h2sc).mp hrefl
  rw [symmStableTailConst_def, div_eq_div_iff hsqrt (mul_ne_zero hΓ hcos),
    Real.mul_self_sqrt Real.pi_pos.le]
  linear_combination hprod

/-- Exact half-`α` absolute moment of a centered symmetric scalar `α`-stable law (`α ∈ (0, 2]`). -/
theorem integral_abs_rpow_half_stableMeasure {α : ℝ} (hα : α ∈ Ioc 0 2) (s : ℝ≥0) :
    ∫ x : ℝ, |x| ^ (α / 2) ∂TauCeti.Probability.stableMeasure α 0 s 0 =
      symmStableTailConst α * (s : ℝ) ^ (α / 2) := by
  have h := TauCeti.Probability.integral_abs_sub_rpow_stableMeasure hα
    (half_pos hα.1) (half_lt_self hα.1) s 0
  simp only [sub_zero] at h
  have hcoeff := Real.Gamma_mul_sin_pi_div_two (half_pos hα.1)
  rw [show Real.pi * (α / 2) / 2 = Real.pi * α / 4 by ring] at hcoeff
  have hpow : (2 : ℝ) ^ (α / 2) = 2 * 2 ^ (α / 2 - 1) := by
    calc (2 : ℝ) ^ (α / 2) = 2 ^ (1 + (α / 2 - 1)) := by congr 1; ring
      _ = 2 * 2 ^ (α / 2 - 1) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h, show 1 - α / 2 / α = 1 / 2 by field_simp [hα.1.ne']; ring,
    Real.Gamma_one_half_eq, hpow, symmStableTailConst_def]
  calc (s : ℝ) ^ (α / 2) * (2 * 2 ^ (α / 2 - 1)) * Real.Gamma ((α / 2 + 1) / 2) * √Real.pi /
          (√Real.pi * Real.Gamma (1 - α / 2 / 2))
      = 2 * (2 ^ (α / 2 - 1) * Real.Gamma ((α / 2 + 1) / 2) /
          (√Real.pi * Real.Gamma (1 - α / 2 / 2))) * √Real.pi * (s : ℝ) ^ (α / 2) := by ring
    _ = 2 * (Real.Gamma (α / 2) * Real.sin (Real.pi * α / 4) / Real.pi) * √Real.pi *
          (s : ℝ) ^ (α / 2) := by rw [← hcoeff]
    _ = 2 * Real.Gamma (α / 2) * Real.sin (Real.pi * α / 4) / √Real.pi * (s : ℝ) ^ (α / 2) := by
          field_simp [hsqrt, Real.pi_pos.ne']
          rw [Real.sq_sqrt Real.pi_pos.le]
          ring

end SymmStableTailConst

/-! ### Section 2: Sphere Power-Sum & Directional Scale-Sum Inequalities -/

private lemma sum_rpow_le_card_rpow_mul_rpow_sum {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i : ι, x i ^ q ≤ (Fintype.card ι : ℝ) ^ (1 - q) * (∑ i : ι, x i) ^ q := by
  let d : ℝ := Fintype.card ι
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hj := (Real.concaveOn_rpow hq0 hq1).le_map_sum (t := Finset.univ) (w := fun _ : ι ↦ d⁻¹)
    (p := x) (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) (by simp [d, hd_pos.ne']) (fun i _ ↦ hx i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hd_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul,
    Real.mul_rpow (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun i _ ↦ hx i),
    Real.inv_rpow hd_pos.le, ← mul_assoc] at hmul
  refine hmul.trans_eq ?_
  congr 1
  calc d * (d ^ q)⁻¹ = d ^ (1 : ℝ) * d ^ (-q) := by rw [Real.rpow_one, Real.rpow_neg hd_pos.le]
    _ = d ^ (1 - q) := by rw [← Real.rpow_add hd_pos, sub_eq_add_neg]

section SpherePowerSum

/-- Coordinate `α`-power sum inequality on the unit sphere over any finite orthonormal basis `b`
(`α ∈ (0, 2]`): `∑ r : ι, |⟪(u : E), b r⟫_ℝ| ^ α ≤ (Fintype.card ι : ℝ) ^ (1 - α / 2)`. -/
theorem sum_abs_inner_rpow_le {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {α : ℝ} (hα : α ∈ Ioc 0 2)
    (u : sphere (0 : E) 1) :
    ∑ r : ι, |⟪(u : E), b r⟫_ℝ| ^ α ≤ (Fintype.card ι : ℝ) ^ (1 - α / 2) := by
  have hparseval : ∑ r : ι, ⟪(u : E), b r⟫_ℝ ^ 2 = 1 := by
    rw [b.sum_sq_inner_left, norm_eq_of_mem_sphere u, one_pow]
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp at hparseval
  have hterm : ∑ r : ι, |⟪(u : E), b r⟫_ℝ| ^ α =
      ∑ r : ι, (⟪(u : E), b r⟫_ℝ ^ 2) ^ (α / 2) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  rw [hterm]
  refine (sum_rpow_le_card_rpow_mul_rpow_sum (half_pos hα.1).le (by linarith [hα.2])
    (fun r ↦ sq_nonneg _)).trans_eq ?_
  rw [hparseval, Real.one_rpow, mul_one]

/-- Sum of directional scale powers `spectralScalePow α Γ (b r)` over a finite orthonormal basis
(`α ∈ (0, 2]`): bounded by `(Module.finrank ℝ E : ℝ) ^ (1 - α / 2) * Γ.real Set.univ`. -/
theorem sum_spectralScalePow_le {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    ∑ r : ι, spectralScalePow α Γ (b r) ≤
      (Module.finrank ℝ E : ℝ) ^ (1 - α / 2) * Γ.real univ := by
  have hdim : Module.finrank ℝ E = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hempty | _
  · have hzero : Γ.real univ = 0 := by
      rw [eq_empty_of_isEmpty (univ : Set (sphere (0 : E) 1)), measureReal_empty]
    have hterm (r : ι) : spectralScalePow α Γ (b r) = 0 := by
      rw [spectralScalePow_def, integral_of_isEmpty]
    simp [hterm, hzero]
  · have hint (r : ι) : Integrable (fun s : sphere (0 : E) 1 ↦ |⟪(s : E), b r⟫_ℝ| ^ α) Γ := by
      refine Integrable.of_bound (((continuous_subtype_val.inner continuous_const).abs.rpow_const
        fun _ ↦ Or.inr hα.1.le).aestronglyMeasurable) 1 (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      refine (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.1.le).trans_eq (Real.one_rpow α)
      exact (abs_real_inner_le_norm (s : E) (b r)).trans_eq
        (by rw [norm_eq_of_mem_sphere s, b.norm_eq_one r, one_mul])
    simp_rw [spectralScalePow_def]
    rw [← integral_finsetSum Finset.univ (fun r _ ↦ hint r), hdim, mul_comm,
      ← smul_eq_mul, ← integral_const]
    exact integral_mono (integrable_finsetSum Finset.univ fun r _ ↦ hint r)
      (integrable_const _) fun s ↦ sum_abs_inner_rpow_le b hα s

/-- Cauchy–Schwarz square-root sum of directional scale powers over a finite orthonormal basis
(`α ∈ (0, 2]`): `∑ r, √(spectralScalePow α Γ (b r)) ≤ d ^ (1 - α / 4) * √(Γ.real Set.univ)`. -/
theorem sum_sqrt_spectralScalePow_le {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    ∑ r : ι, Real.sqrt (spectralScalePow α Γ (b r)) ≤
      (Module.finrank ℝ E : ℝ) ^ (1 - α / 4) * Real.sqrt (Γ.real univ) := by
  have hdim : Module.finrank ℝ E = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have hsphere : IsEmpty (sphere (0 : E) 1) := by
      refine ⟨fun s ↦ ?_⟩
      have h0 : (s : E) = 0 := by rw [← b.sum_repr' (s : E)]; simp
      have h1 := norm_eq_of_mem_sphere s
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hzero : Γ.real univ = 0 := by
      rw [eq_empty_of_isEmpty (univ : Set (sphere (0 : E) 1)), measureReal_empty]
    simp [hzero]
  · let d : ℝ := Fintype.card ι
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    simp_rw [Real.sqrt_eq_rpow]
    have hcs := sum_rpow_le_card_rpow_mul_rpow_sum (ι := ι) (q := 1 / 2) (by norm_num)
      (by norm_num) (fun r ↦ spectralScalePow_nonneg α Γ (b r))
    have hsum := sum_spectralScalePow_le b hα Γ
    rw [hdim] at hsum ⊢
    refine hcs.trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Finset.sum_nonneg fun r _ ↦ spectralScalePow_nonneg α Γ (b r)) hsum (by positivity))
      (Real.rpow_nonneg hd_pos.le _)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hd_pos.le _) measureReal_nonneg,
      ← Real.rpow_mul hd_pos.le, ← mul_assoc, ← Real.rpow_add hd_pos]
    congr 2
    ring

end SpherePowerSum

/-! ### Section 3: Byczkowski–Nolan–Rajput Euclidean Norm Tail Bound -/

private lemma measureReal_norm_gt_le_sum_abs_inner_gt {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ E) (μ : Measure E) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    μ.real {x : E | R < ‖x‖} ≤
      ∑ r : ι, μ.real {x : E | R / Real.sqrt (Fintype.card ι) < |⟪x, b r⟫_ℝ|} := by
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {x : E | R < ‖x‖} ⊆
      ⋃ r : ι, {x : E | R / Real.sqrt (Fintype.card ι) < |⟪x, b r⟫_ℝ|} := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    rw [mem_iUnion]
    by_contra hall
    push Not at hall
    simp only [mem_ofPred_eq, not_lt] at hall
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
      calc ‖x‖ ^ 2 = ∑ r : ι, ⟪x, b r⟫_ℝ ^ 2 := (b.sum_sq_inner_left x).symm
        _ = ∑ r : ι, |⟪x, b r⟫_ℝ| ^ 2 := by simp_rw [sq_abs]
        _ ≤ ∑ _r : ι, (R / Real.sqrt (Fintype.card ι)) ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hall r) 2
        _ = R ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow,
              Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
    exact (pow_lt_pow_left₀ hx hR.le two_ne_zero).not_ge hsq
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

section ByczkowskiTailBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact half-`α` directional moment of `multivariateSymmStable α Γ` (`α ∈ (0, 2]`):
`∫ x, |⟪x, u⟫_ℝ| ^ (α / 2) ∂multivariateSymmStable α Γ =
symmStableTailConst α * Real.sqrt (spectralScalePow α Γ u)`. -/
theorem integral_abs_inner_rpow_half_multivariateSymmStable {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (u : E) :
    ∫ x : E, |⟪x, u⟫_ℝ| ^ (α / 2) ∂multivariateSymmStable α Γ =
      symmStableTailConst α * Real.sqrt (spectralScalePow α Γ u) := by
  rw [integral_abs_inner_rpow_multivariateSymmStable hα Γ (half_pos hα.1) (half_lt_self hα.1) u,
    integral_abs_rpow_half_stableMeasure hα 1, NNReal.coe_one, Real.one_rpow, mul_one,
    coe_spectralScale, ← Real.rpow_mul (spectralScalePow_nonneg α Γ u),
    show 1 / α * (α / 2) = 1 / 2 by field_simp [hα.1.ne'], ← Real.sqrt_eq_rpow, mul_comm]

/-- Byczkowski–Nolan–Rajput Euclidean norm tail bound for `multivariateSymmStable α Γ`
(`α ∈ (0, 2]`): for every `R > 0`,
`(multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤
symmStableTailConst α * (Module.finrank ℝ E : ℝ) * Real.sqrt (Γ.real Set.univ) / R ^ (α / 2)`. -/
theorem measureReal_norm_gt_multivariateSymmStable_le {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] {R : ℝ} (hR : 0 < R) :
    (multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤
      symmStableTailConst α * (Module.finrank ℝ E : ℝ) *
        Real.sqrt (Γ.real univ) / R ^ (α / 2) := by
  let d := Module.finrank ℝ E
  rcases eq_or_ne d 0 with hd0 | hd
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hempty : {x : E | R < ‖x‖} = ∅ := by
      ext x; simp [Subsingleton.elim x 0, hR.not_gt]
    simp [hempty, show Module.finrank ℝ E = 0 from hd0]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let μ := multivariateSymmStable α Γ
  let r := R / Real.sqrt d
  have hr_pos : 0 < r := div_pos hR (Real.sqrt_pos.mpr hd_pos)
  have hc_pos : 0 < r ^ (α / 2) := Real.rpow_pos_of_pos hr_pos _
  have hcoord (j : Fin d) :
      μ.real {x : E | r < |⟪x, b j⟫_ℝ|} ≤
        symmStableTailConst α * Real.sqrt (spectralScalePow α Γ (b j)) / r ^ (α / 2) := by
    let S : Set E := {x : E | r < |⟪x, b j⟫_ℝ|}
    have hS_meas : MeasurableSet S :=
      isOpen_lt continuous_const ((continuous_id.inner continuous_const).abs) |>.measurableSet
    have hg_int : Integrable (fun x : E ↦ |⟪x, b j⟫_ℝ| ^ (α / 2)) μ :=
      integrable_abs_inner_rpow_multivariateSymmStable hα Γ (half_pos hα.1).le
        (half_lt_self hα.1) (b j)
    rw [le_div_iff₀ hc_pos, ← smul_eq_mul, ← setIntegral_const,
      ← integral_abs_inner_rpow_half_multivariateSymmStable hα Γ (b j)]
    exact (setIntegral_mono_on (integrable_const _).integrableOn hg_int.integrableOn hS_meas
      fun x hx ↦ Real.rpow_le_rpow hr_pos.le (le_of_lt hx) (half_pos hα.1).le).trans
      (setIntegral_le_integral hg_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have hunion₀ := measureReal_norm_gt_le_sum_abs_inner_gt b μ hR
  simp only [Fintype.card_fin] at hunion₀
  have hunion := hunion₀.trans (Finset.sum_le_sum fun j _ ↦ hcoord j)
  rw [← Finset.sum_div, ← Finset.mul_sum] at hunion
  refine hunion.trans ?_
  have hsum := sum_sqrt_spectralScalePow_le b hα Γ
  have hle := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (symmStableTailConst_pos hα).le) hc_pos.le
  refine hle.trans_eq ?_
  have hr_pow : r ^ (α / 2) = R ^ (α / 2) / (d : ℝ) ^ (α / 4) := by
    rw [show r = R / Real.sqrt d from rfl,
      Real.div_rpow hR.le (Real.sqrt_nonneg d), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hd_pos.le, show (1 : ℝ) / 2 * (α / 2) = α / 4 by ring]
  have hd_comb : (d : ℝ) ^ (1 - α / 4) * (d : ℝ) ^ (α / 4) = d := by
    rw [← Real.rpow_add hd_pos, show 1 - α / 4 + α / 4 = 1 by ring, Real.rpow_one]
  rw [hr_pow, div_div_eq_mul_div]
  change symmStableTailConst α * ((d : ℝ) ^ (1 - α / 4) * Real.sqrt (Γ.real univ)) *
      (d : ℝ) ^ (α / 4) / R ^ (α / 2) =
    symmStableTailConst α * (d : ℝ) * Real.sqrt (Γ.real univ) / R ^ (α / 2)
  rw [show symmStableTailConst α * ((d : ℝ) ^ (1 - α / 4) * Real.sqrt (Γ.real univ)) *
      (d : ℝ) ^ (α / 4) =
      symmStableTailConst α * ((d : ℝ) ^ (1 - α / 4) * (d : ℝ) ^ (α / 4)) *
        Real.sqrt (Γ.real univ) by ring, hd_comb]

/-- `ε`-threshold form of the Byczkowski–Nolan–Rajput Euclidean norm tail bound (`α ∈ (0, 2]`):
if `0 < ε`, `0 < R`, and
`symmStableTailConst α * (Module.finrank ℝ E : ℝ) * Real.sqrt (Γ.real Set.univ) / ε ≤ R ^ (α / 2)`,
then `(multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤ ε`. -/
theorem measureReal_norm_gt_multivariateSymmStable_le_of_rpow_ge {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hR_ge : symmStableTailConst α * (Module.finrank ℝ E : ℝ) *
      Real.sqrt (Γ.real univ) / ε ≤ R ^ (α / 2)) :
    (multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤ ε := by
  refine (measureReal_norm_gt_multivariateSymmStable_le hα Γ hR).trans ?_
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hR _)]
  linarith [(div_le_iff₀ hε).mp hR_ge]

/-- Random-vector `HasLaw` companion to `measureReal_norm_gt_multivariateSymmStable_le`. -/
theorem HasLaw.measureReal_norm_gt_le_of_multivariateSymmStable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → E} {α : ℝ} {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ]
    (hS : HasLaw S (multivariateSymmStable α Γ) P) (hα : α ∈ Ioc 0 2) {R : ℝ} (hR : 0 < R) :
    P.real {ω : Ω | R < ‖S ω‖} ≤
      symmStableTailConst α * (Module.finrank ℝ E : ℝ) *
        Real.sqrt (Γ.real univ) / R ^ (α / 2) := by
  have hmeas : MeasurableSet {x : E | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmap : P.real {ω : Ω | R < ‖S ω‖} =
      (multivariateSymmStable α Γ).real {x : E | R < ‖x‖} := by
    symm
    rw [← hS.map_eq, measureReal_def, Measure.map_apply_of_aemeasurable hS.aemeasurable hmeas]
    rfl
  rw [hmap]
  exact measureReal_norm_gt_multivariateSymmStable_le hα Γ hR

/-- Random-vector `HasLaw` companion to `measureReal_norm_gt_multivariateSymmStable_le_of_rpow_ge`.
-/
theorem HasLaw.measureReal_norm_gt_le_of_rpow_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → E} {α : ℝ} {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ]
    (hS : HasLaw S (multivariateSymmStable α Γ) P) (hα : α ∈ Ioc 0 2)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hR_ge : symmStableTailConst α * (Module.finrank ℝ E : ℝ) *
      Real.sqrt (Γ.real univ) / ε ≤ R ^ (α / 2)) :
    P.real {ω : Ω | R < ‖S ω‖} ≤ ε := by
  refine (hS.measureReal_norm_gt_le_of_multivariateSymmStable hα hR).trans ?_
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hR _)]
  linarith [(div_le_iff₀ hε).mp hR_ge]

end ByczkowskiTailBound

/-! ### Section 4: Sharp Power-Law Euclidean Tail Bound via Characteristic-Function Truncation -/

section FourierTailBound

/-- Univariate characteristic-function truncation tail inequality for any probability measure `μ`
on `ℝ` and `r > 0`:
`μ.real {x : ℝ | r < |x|} ≤ 2⁻¹ * r * ∫ t in (-2 * r⁻¹)..(2 * r⁻¹), (1 - (charFun μ t).re)`. -/
theorem measureReal_abs_gt_le_integral_re_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    μ.real {x : ℝ | r < |x|} ≤
      2⁻¹ * r * ∫ t in (-2 * r⁻¹)..(2 * r⁻¹), (1 - (charFun μ t).re) := by
  refine (measureReal_abs_gt_le_integral_charFun (μ := μ) hr).trans_eq ?_
  congr 1
  have hu : 0 < 2 * r⁻¹ := by positivity
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) - charFun μ t) volume
      (-2 * r⁻¹) (2 * r⁻¹) := intervalIntegrable_const.sub intervalIntegrable_charFun
  have hre : (∫ t in (-2 * r⁻¹)..(2 * r⁻¹), ((1 : ℂ) - charFun μ t)).re =
      ∫ t in (-2 * r⁻¹)..(2 * r⁻¹), (1 - (charFun μ t).re) := by
    have hcomm := RCLike.reCLM (K := ℂ).intervalIntegral_comp_comm hint
    simpa only [Function.comp_def, RCLike.reCLM_apply, map_sub, map_one, RCLike.re_eq_complex_re,
      Complex.one_re] using hcomm.symm
  have him : (∫ t in (-2 * r⁻¹)..(2 * r⁻¹), ((1 : ℂ) - charFun μ t)).im = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_charFun,
      show -2 * r⁻¹ = -(2 * r⁻¹) by ring, integral_charFun_Icc hu]
    simp [Complex.sub_im, Complex.mul_im]
  have hnonneg : 0 ≤ ∫ t in (-2 * r⁻¹)..(2 * r⁻¹), (1 - (charFun μ t).re) := by
    refine intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ sub_nonneg.mpr ?_
    exact (Complex.re_le_norm _).trans (norm_charFun_le_one t)
  have h_ofReal : ∫ t in (-2 * r⁻¹)..(2 * r⁻¹), ((1 : ℂ) - charFun μ t) =
      ((∫ t in (-2 * r⁻¹)..(2 * r⁻¹), (1 - (charFun μ t).re) : ℝ) : ℂ) :=
    Complex.ext hre him
  rw [h_ofReal, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Non-asymptotic power-law tail bound for centered symmetric scalar `α`-stable measures
(`α ∈ (0, 2]`): for every `s : ℝ≥0` and `r > 0`,
`(stableMeasure α 0 s 0).real {x : ℝ | r < |x|} ≤ (2 ^ (α + 1) / (α + 1)) * (s : ℝ) ^ α / r ^ α`.
-/
theorem measureReal_abs_gt_stableMeasure_le {α : ℝ} (hα : α ∈ Ioc 0 2) (s : ℝ≥0)
    {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.stableMeasure α 0 s 0).real {x : ℝ | r < |x|} ≤
      (2 ^ (α + 1) / (α + 1)) * (s : ℝ) ^ α / r ^ α := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα (by norm_num) s 0
  let u : ℝ := 2 * r⁻¹
  have hu : 0 < u := by positivity
  have htrunc := measureReal_abs_gt_le_integral_re_charFun
    (μ := TauCeti.Probability.stableMeasure α 0 s 0) hr
  rw [show -2 * r⁻¹ = -u by ring, show 2 * r⁻¹ = u from rfl] at htrunc
  have hint_le : ∫ t in (-u)..u,
      (1 - (charFun (TauCeti.Probability.stableMeasure α 0 s 0) t).re) ≤
      ∫ t in (-u)..u, (s : ℝ) ^ α * |t| ^ α := by
    have hcont₁ : Continuous (fun t : ℝ ↦
        1 - (charFun (TauCeti.Probability.stableMeasure α 0 s 0) t).re) := by
      simp_rw [TauCeti.Probability.charFun_stableMeasure_zero_skew_zero_location_re hα s]
      exact continuous_const.sub (Real.continuous_exp.comp
        (((continuous_const.mul continuous_id).abs.rpow_const fun _ ↦ Or.inr hα.1.le).neg))
    have hcont₂ : Continuous (fun t : ℝ ↦ (s : ℝ) ^ α * |t| ^ α) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα.1.le)
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _) fun t _ ↦ ?_
    rw [TauCeti.Probability.charFun_stableMeasure_zero_skew_zero_location_re hα s t, abs_mul,
      NNReal.abs_eq, Real.mul_rpow (NNReal.coe_nonneg s) (abs_nonneg t)]
    linarith [Real.add_one_le_exp (-((s : ℝ) ^ α * |t| ^ α))]
  have hα1 : α + 1 ≠ 0 := by linarith [hα.1]
  have heven : ∫ t in (-u)..u, |t| ^ α = 2 * (u ^ (α + 1) / (α + 1)) := by
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ α) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hα.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ t in (-u)..0, |t| ^ α = ∫ t in 0..u, |t| ^ α := by
      simpa only [neg_zero, neg_neg, abs_neg] using
        (intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t| ^ α) (a := -u) (b := 0))
    have hpos_int : ∫ t in 0..u, |t| ^ α = ∫ t in 0..u, t ^ α := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hu.le] at ht
      rw [abs_of_pos ht.1]
    rw [hneg, ← two_mul, hpos_int, integral_rpow (Or.inl (by linarith [hα.1])),
      Real.zero_rpow hα1, sub_zero]
  refine htrunc.trans ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_)
  rw [intervalIntegral.integral_const_mul, heven]
  have hu_pow : u ^ (α + 1) = 2 ^ (α + 1) / (r ^ α * r) := by
    rw [show u = 2 / r from div_eq_mul_inv 2 r ▸ rfl, Real.div_rpow zero_le_two hr.le,
      Real.rpow_add_one hr.ne' α]
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  rw [hu_pow]
  field_simp [hr.ne', hrα, hα1]

/-- Sharp `R ^ (-α)` Euclidean norm tail bound for `multivariateSymmStable α Γ` (`α ∈ (0, 2]`):
for every `R > 0`,
`(multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤
(2 ^ (α + 1) / (α + 1)) * (Module.finrank ℝ E : ℝ) * Γ.real Set.univ / R ^ α`. -/
theorem measureReal_norm_gt_multivariateSymmStable_le_rpow_neg_alpha
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] {R : ℝ} (hR : 0 < R) :
    (multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤
      (2 ^ (α + 1) / (α + 1)) * (Module.finrank ℝ E : ℝ) * Γ.real univ / R ^ α := by
  let d := Module.finrank ℝ E
  rcases eq_or_ne d 0 with hd0 | hd
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hempty : {x : E | R < ‖x‖} = ∅ := by
      ext x; simp [Subsingleton.elim x 0, hR.not_gt]
    simp [hempty, show Module.finrank ℝ E = 0 from hd0]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let μ := multivariateSymmStable α Γ
  let r := R / Real.sqrt d
  have hr_pos : 0 < r := div_pos hR (Real.sqrt_pos.mpr hd_pos)
  have hcoord (j : Fin d) :
      μ.real {x : E | r < |⟪x, b j⟫_ℝ|} ≤
        (2 ^ (α + 1) / (α + 1)) * spectralScalePow α Γ (b j) / r ^ α := by
    have hmeas : MeasurableSet {y : ℝ | r < |y|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hmap : μ.real {x : E | r < |⟪x, b j⟫_ℝ|} =
        (TauCeti.Probability.stableMeasure α 0 (spectralScale α Γ (b j)) 0).real
          {y : ℝ | r < |y|} := by
      rw [← map_inner_multivariateSymmStable hα Γ (b j),
        map_measureReal_apply (by fun_prop) hmeas]
      rfl
    rw [hmap, ← spectralScale_rpow hα.1 Γ (b j)]
    exact measureReal_abs_gt_stableMeasure_le hα (spectralScale α Γ (b j)) hr_pos
  have hunion₀ := measureReal_norm_gt_le_sum_abs_inner_gt b μ hR
  simp only [Fintype.card_fin] at hunion₀
  have hunion := hunion₀.trans (Finset.sum_le_sum fun j _ ↦ hcoord j)
  rw [← Finset.sum_div, ← Finset.mul_sum] at hunion
  refine hunion.trans ?_
  have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos α
  have hc_nn : 0 ≤ 2 ^ (α + 1) / (α + 1) :=
    div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith [hα.1])
  have hsum := sum_spectralScalePow_le b hα Γ
  have hle := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum hc_nn) hrα_pos.le
  refine hle.trans_eq ?_
  have hr_pow : r ^ α = R ^ α / (d : ℝ) ^ (α / 2) := by
    rw [show r = R / Real.sqrt d from rfl,
      Real.div_rpow hR.le (Real.sqrt_nonneg d), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hd_pos.le, show (1 : ℝ) / 2 * α = α / 2 by ring]
  have hd_comb : (d : ℝ) ^ (1 - α / 2) * (d : ℝ) ^ (α / 2) = d := by
    rw [← Real.rpow_add hd_pos, show 1 - α / 2 + α / 2 = 1 by ring, Real.rpow_one]
  rw [hr_pow, div_div_eq_mul_div]
  change 2 ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (1 - α / 2) * Γ.real univ) * (d : ℝ) ^ (α / 2) /
      R ^ α =
    2 ^ (α + 1) / (α + 1) * (d : ℝ) * Γ.real univ / R ^ α
  rw [show 2 ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (1 - α / 2) * Γ.real univ) * (d : ℝ) ^ (α / 2) =
      2 ^ (α + 1) / (α + 1) * ((d : ℝ) ^ (1 - α / 2) * (d : ℝ) ^ (α / 2)) * Γ.real univ by ring,
    hd_comb]

/-- Random-vector `HasLaw` companion to
`measureReal_norm_gt_multivariateSymmStable_le_rpow_neg_alpha`. -/
theorem HasLaw.measureReal_norm_gt_le_rpow_neg_alpha {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {S : Ω → E} {α : ℝ}
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ]
    (hS : HasLaw S (multivariateSymmStable α Γ) P) (hα : α ∈ Ioc 0 2) {R : ℝ} (hR : 0 < R) :
    P.real {ω : Ω | R < ‖S ω‖} ≤
      (2 ^ (α + 1) / (α + 1)) * (Module.finrank ℝ E : ℝ) * Γ.real univ / R ^ α := by
  have hmeas : MeasurableSet {x : E | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmap : P.real {ω : Ω | R < ‖S ω‖} =
      (multivariateSymmStable α Γ).real {x : E | R < ‖x‖} := by
    symm
    rw [← hS.map_eq, measureReal_def, Measure.map_apply_of_aemeasurable hS.aemeasurable hmeas]
    rfl
  rw [hmap]
  exact measureReal_norm_gt_multivariateSymmStable_le_rpow_neg_alpha hα Γ hR

end FourierTailBound

/-! ### Section 5: Scale-Homogeneity Sharpness & Nontrivial Witnesses -/

private lemma measureReal_abs_gt_one_stableMeasure_pos {α : ℝ} (hα : α ∈ Ioc 0 2) :
    0 < (TauCeti.Probability.stableMeasure α 0 1 0).real {z : ℝ | 1 < |z|} := by
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα (by norm_num) 1 0
  by_contra hle
  have hzero_real : μ.real {z : ℝ | 1 < |z|} = 0 :=
    le_antisymm (not_lt.mp hle) measureReal_nonneg
  have hzero : μ {z : ℝ | 1 < |z|} = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp hzero_real
  have hae : ∀ᵐ z ∂μ, |z| ≤ 1 := by
    rw [ae_iff]
    simpa only [not_le] using hzero
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · have hint : Integrable (fun z : ℝ ↦ |z| ^ ((2 : ℝ) / 2)) μ :=
      (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα (by norm_num)
        (by norm_num)).mpr (Or.inr (Or.inl rfl))
    have hmom := integral_abs_rpow_half_stableMeasure hα 1
    simp only [symmStableTailConst_two, NNReal.coe_one, Real.one_rpow, mul_one] at hmom
    have hle1 : ∫ z : ℝ, |z| ^ ((2 : ℝ) / 2) ∂μ ≤ 1 := by
      refine (integral_mono_ae hint (integrable_const 1) ?_).trans_eq (by simp [μ])
      exact hae.mono fun z hz ↦ by simpa using hz
    rw [hmom, div_le_one (Real.sqrt_pos.mpr Real.pi_pos)] at hle1
    have h4 : (4 : ℝ) ≤ Real.pi := by
      have hsq := pow_le_pow_left₀ zero_le_two hle1 2
      rw [Real.sq_sqrt Real.pi_pos.le] at hsq
      norm_num at hsq
      exact hsq
    linarith [Real.pi_lt_four]
  · have hint : Integrable (fun z : ℝ ↦ |z| ^ α) μ := by
      refine Integrable.of_bound
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.1.le).aestronglyMeasurable) 1
        (hae.mono fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z) α)]
      exact (Real.rpow_le_rpow (abs_nonneg z) hz hα.1.le).trans_eq (Real.one_rpow α)
    rcases (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα (by norm_num) hα.1).mp
      hint with h1 | h2 | hlt
    · exact one_ne_zero h1
    · exact hα_lt.ne h2
    · exact lt_irrefl α hlt

private lemma measureReal_norm_gt_symmSpectralAtom_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Ioc 0 2) {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {e₀ : E} (he₀ : e₀ ≠ 0) :
    (multivariateSymmStable α (symmSpectralAtom α ((σ : ℝ) • e₀))).real
        {x : E | (σ : ℝ) * ‖e₀‖ < ‖x‖} =
      (TauCeti.Probability.stableMeasure α 0 1 0).real {z : ℝ | 1 < |z|} := by
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  have hmeasE : MeasurableSet {x : E | (σ : ℝ) * ‖e₀‖ < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeasR : MeasurableSet {r : ℝ | (σ : ℝ) < |r|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  rw [← map_smul_stableMeasure hα σ e₀, map_measureReal_apply (by fun_prop) hmeasE]
  have hset₁ : (fun r : ℝ ↦ r • e₀) ⁻¹' {x : E | (σ : ℝ) * ‖e₀‖ < ‖x‖} =
      {r : ℝ | (σ : ℝ) < |r|} := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      mul_lt_mul_iff_left₀ he₀_pos]
  rw [hset₁, ← TauCeti.Probability.stableMeasure_one_zero_map_affine (α := α) (β := 0) (s := σ)
    (m := 0), map_measureReal_apply (by fun_prop) hmeasR]
  congr 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, zero_add, abs_mul, abs_of_pos hσ]
  exact ⟨fun h ↦ (lt_mul_iff_one_lt_right hσ).mp h, fun h ↦ (lt_mul_iff_one_lt_right hσ).mpr h⟩

section SharpnessAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Along any nonzero direction `e₀ ≠ 0` and for any `α ∈ (0, 2)`, no constant `C : ℝ` can satisfy
`∀ (σ : ℝ≥0) (R : ℝ), 0 < R →
(multivariateSymmStable α (symmSpectralAtom α ((σ : ℝ) • e₀))).real {x | R < ‖x‖} ≤
C * ((symmSpectralAtom α ((σ : ℝ) • e₀)).real Set.univ) ^ (1 / α) / R ^ (α / 2)`,
confirming that the `1 / 2` exponent on `Γ.real Set.univ` in
`measureReal_norm_gt_multivariateSymmStable_le` is forced by scale homogeneity. -/
theorem not_forall_measureReal_norm_gt_le_rpow_inv_alpha_of_ne_zero {α : ℝ} (hα : α ∈ Ioo 0 2)
    {e₀ : E} (he₀ : e₀ ≠ 0) (C : ℝ) :
    ¬ ∀ (σ : ℝ≥0) (R : ℝ), 0 < R →
      (multivariateSymmStable α (symmSpectralAtom α ((σ : ℝ) • e₀))).real {x : E | R < ‖x‖} ≤
        C * ((symmSpectralAtom α ((σ : ℝ) • e₀)).real univ) ^ (1 / α) / R ^ (α / 2) := by
  intro hC
  have hα_ioc : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  let p₀ := (TauCeti.Probability.stableMeasure α 0 1 0).real {z : ℝ | 1 < |z|}
  have hp₀_pos : 0 < p₀ := measureReal_abs_gt_one_stableMeasure_pos hα_ioc
  have hbound (R : ℝ) (hR : 0 < R) : p₀ ≤ C * R ^ (1 - α / 2) := by
    let σ : ℝ≥0 := Real.toNNReal (R / ‖e₀‖)
    have hσ_coe : (σ : ℝ) = R / ‖e₀‖ := Real.coe_toNNReal _ (div_pos hR he₀_pos).le
    have hσ_pos : 0 < (σ : ℝ) := by rw [hσ_coe]; exact div_pos hR he₀_pos
    have hσR : (σ : ℝ) * ‖e₀‖ = R := by rw [hσ_coe, div_mul_cancel₀ _ he₀_pos.ne']
    have hstep := hC σ R hR
    rw [← hσR, measureReal_norm_gt_symmSpectralAtom_eq hα_ioc hσ_pos he₀, hσR] at hstep
    have hmass : ((symmSpectralAtom α ((σ : ℝ) • e₀)).real univ) ^ (1 / α) = R := by
      rw [symmSpectralAtom_real_univ hα.1, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, hσR,
        ← Real.rpow_mul hR.le, mul_one_div_cancel hα.1.ne', Real.rpow_one]
    rw [hmass, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hR.le,
      ← Real.rpow_one_add' hR.le (by linarith [hα.2]), ← sub_eq_add_neg] at hstep
    exact hstep
  have hC_pos : 0 < C := by
    have h1 := hbound 1 zero_lt_one
    rw [Real.one_rpow, mul_one] at h1
    exact hp₀_pos.trans_le h1
  let β : ℝ := 1 - α / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith [hα.2]
  let R₀ : ℝ := (p₀ / (2 * C)) ^ (1 / β)
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (by positivity) _
  have hR₀_eval : C * R₀ ^ β = p₀ / 2 := by
    dsimp [R₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    field_simp [hC_pos.ne']
  linarith [hbound R₀ hR₀_pos]

/-- On any `[Nontrivial E]` and for any `α ∈ (0, 2)`, no constant `C : ℝ` can bound
`(multivariateSymmStable α Γ).real {x : E | R < ‖x‖}` by
`C * (Γ.real Set.univ) ^ (1 / α) / R ^ (α / 2)` across all finite spectral measures `Γ` and
thresholds `R > 0`. -/
theorem not_forall_measureReal_norm_gt_le_rpow_inv_alpha [Nontrivial E] {α : ℝ}
    (hα : α ∈ Ioo 0 2) (C : ℝ) :
    ¬ ∀ (Γ : Measure (sphere (0 : E) 1)) (_ : IsFiniteMeasure Γ) (R : ℝ), 0 < R →
      (multivariateSymmStable α Γ).real {x : E | R < ‖x‖} ≤
        C * (Γ.real univ) ^ (1 / α) / R ^ (α / 2) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  intro hall
  exact not_forall_measureReal_norm_gt_le_rpow_inv_alpha_of_ne_zero hα he₀ C
    fun σ R hR ↦ hall (symmSpectralAtom α ((σ : ℝ) • e₀)) inferInstance R hR

end SharpnessAndWitnesses

section EuclideanWitnesses

/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: for every `α ∈ (0, 2]` and
`R > 0`, exhibits a finite spectral measure `Γ` with positive mass such that
`multivariateSymmStable α Γ` assigns strictly positive probability to `{x | R < ‖x‖}` while
satisfying both the Byczkowski–Nolan–Rajput and Fourier truncation upper bounds. -/
theorem exists_pos_tail_and_le_byczkowski_euclidean2 {α : ℝ} (hα : α ∈ Ioc 0 2)
    {R : ℝ} (hR : 0 < R) :
    ∃ (Γ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      IsFiniteMeasure Γ ∧ 0 < Γ.real univ ∧
        0 < (multivariateSymmStable α Γ).real {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖} ∧
        (multivariateSymmStable α Γ).real {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖} ≤
          symmStableTailConst α * 2 * Real.sqrt (Γ.real univ) / R ^ (α / 2) ∧
        (multivariateSymmStable α Γ).real {x : EuclideanSpace ℝ (Fin 2) | R < ‖x‖} ≤
          (2 ^ (α + 1) / (α + 1)) * 2 * Γ.real univ / R ^ α := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero)
  let σ : ℝ≥0 := ⟨R, hR.le⟩
  have hσ_coe : (σ : ℝ) = R := rfl
  have hσ_pos : 0 < (σ : ℝ) := hR
  let Γ := symmSpectralAtom α ((σ : ℝ) • e₀)
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  refine ⟨Γ, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [symmSpectralAtom_real_univ hα.1, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, hσ_coe,
      he₀_norm, mul_one]
    exact Real.rpow_pos_of_pos hR α
  · have hR_eq : R = (σ : ℝ) * ‖e₀‖ := by rw [hσ_coe, he₀_norm, mul_one]
    rw [hR_eq, measureReal_norm_gt_symmSpectralAtom_eq hα hσ_pos he₀_ne]
    exact measureReal_abs_gt_one_stableMeasure_pos hα
  · simpa only [hfinrank] using measureReal_norm_gt_multivariateSymmStable_le hα Γ hR
  · simpa only [hfinrank] using
      measureReal_norm_gt_multivariateSymmStable_le_rpow_neg_alpha hα Γ hR

end EuclideanWitnesses

end ProbabilityTheory
