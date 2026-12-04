/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.PietschSummingGrothendieck.PietschFactorization
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.Grothendieck
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Grothendieck
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Topology.ContinuousMap.WeakLpNorm

/-!
# Krivine's Constant, Gaussian `arcsin` Identity, and the Little Grothendieck Inequality

Formalization of Grothendieck's Gaussian `arcsin` identity, Krivine's sharp matrix Grothendieck
inequality, the Gaussian `L¹` isometric embedding, and the Little Grothendieck inequality for
operators `C(K, 𝕜) → H`, `C(K, 𝕜) → L¹(μ)`, and `L¹(μ) → H`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.OperatorIdeal.krivineConstant`: Krivine's constant `π / (2 log (1 + √2))`.
* `PaperLib.Analysis.OperatorIdeal.gaussianL1Isometry`: the linear isometric embedding
  `E →ₗᵢ[ℝ] Lp ℝ 1 (ProbabilityTheory.stdGaussian E)` sending `x` to `√(π / 2) • ⟪x, ·⟫`.

## Main results

* `PaperLib.Analysis.OperatorIdeal.krivineConstant_pos`,
  `PaperLib.Analysis.OperatorIdeal.one_lt_krivineConstant`: positivity and strict lower bound
  `1 < krivineConstant`.
* `PaperLib.Analysis.OperatorIdeal.integral_sign_inner_stdGaussian`,
  `PaperLib.Analysis.OperatorIdeal.krivine_gaussian_sign_arcsin`: zero mean and Grothendieck's
  `arcsin` identity for Gaussian sign observables.
* `PaperLib.Analysis.OperatorIdeal.krivine_grothendieck_matrix_ineq`,
  `PaperLib.Analysis.OperatorIdeal.krivine_grothendieck_matrix_ineq_rclike`: Krivine's matrix
  Grothendieck inequality over `ℝ` (constant `krivineConstant`) and over any `RCLike` field
  (constant `2 * krivineConstant`).
* `PaperLib.Analysis.OperatorIdeal.gaussianL1Isometry_ae_eq`: almost-everywhere representative
  of `gaussianL1Isometry`.
* `PaperLib.Analysis.OperatorIdeal.littleGrothendieck_cKToHilbert_real_twoSumming`,
  `PaperLib.Analysis.OperatorIdeal.littleGrothendieck_cKToHilbert_twoSumming`: the Little
  Grothendieck inequality showing every bounded operator `C(K, 𝕜) →L[𝕜] H` is absolutely
  `2`-summing with `π₂(T) ≤ krivineConstant * ‖T‖` over `ℝ` and
  `π₂(T) ≤ 2 * krivineConstant * ‖T‖` over any `RCLike` field.
* `PaperLib.Analysis.OperatorIdeal.isAbsolutelyPSumming_cKToLpOne_two`,
  `PaperLib.Analysis.OperatorIdeal.isAbsolutelyPSumming_lpOneToHilbert_one`: Grothendieck's
  `2`-summing theorem for `C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ` and `1`-summing theorem for
  `Lp 𝕜 1 μ →L[𝕜] H`.

## References

* A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques* (1953),
  Boletim da Sociedade de Matemática de São Paulo 8, 1--79.
* J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères* (1979),
  Advances in Mathematics 31, 16--30.
* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators* (1995), Cambridge Studies in
  Advanced Mathematics 43, Chapters 1--3, doi:10.1017/CBO9780511526138, ISBN 0-521-43168-9.
* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016),
  2nd ed., Graduate Texts in Mathematics 233, Chapter 8 (§8.1), ISBN 3-319-31557-9.

## Tags

Grothendieck inequality, Krivine constant, little Grothendieck inequality, Gaussian measure,
absolutely summing operator
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace RealInnerProductSpace NNReal lp

namespace PaperLib.Analysis.OperatorIdeal

open Analysis.SchauderPietschType
  (IsAbsolutelyPSumming isAbsolutelyPSumming_iff_summingENorm_lt_top)

/-! ### Krivine's Constant -/

section KrivineConstant

/-- Krivine's constant `π / (2 log (1 + √2))`. -/
def krivineConstant : ℝ := Real.pi / (2 * Real.log (1 + √2))

/-- Definitional formula for `krivineConstant`. -/
theorem krivineConstant_def : krivineConstant = Real.pi / (2 * Real.log (1 + √2)) := by
  rw [krivineConstant]

private lemma log_one_add_sqrt_two_pos : 0 < Real.log (1 + √2) :=
  Real.log_pos (by linarith [Real.sqrt_pos.2 two_pos])

private lemma log_one_add_sqrt_two_lt_pi_div_two : Real.log (1 + √2) < Real.pi / 2 := by
  have hsqrt : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hlt : Real.log (1 + √2) < 1 :=
    (Real.log_lt_iff_lt_exp (by positivity)).2 (by linarith [Real.exp_one_gt_d9])
  exact hlt.trans (by linarith [Real.pi_gt_three])

/-- Krivine's constant is strictly positive. -/
theorem krivineConstant_pos : 0 < krivineConstant := by
  rw [krivineConstant_def]
  exact div_pos Real.pi_pos (mul_pos two_pos log_one_add_sqrt_two_pos)

/-- Krivine's constant is strictly greater than `1`. -/
theorem one_lt_krivineConstant : 1 < krivineConstant := by
  rw [krivineConstant_def, one_lt_div (mul_pos two_pos log_one_add_sqrt_two_pos)]
  linarith [log_one_add_sqrt_two_lt_pi_div_two]

private lemma sinh_log_one_add_sqrt_two : Real.sinh (Real.log (1 + √2)) = 1 := by
  have hpos : (0 : ℝ) < 1 + √2 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hpos.ne']
  nlinarith

end KrivineConstant

/-! ### Grothendieck's Gaussian `arcsin` Identity -/

section GaussianArcsinIdentity

private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show (Real.sign : ℝ → ℝ) = fun r ↦ if r < 0 then -1 else if 0 < r then 1 else 0 from
    funext fun _ ↦ rfl]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma real_sign_mul_pos {r x : ℝ} (hr : 0 < r) : Real.sign (r * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hr hx), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hr hx), Real.sign_of_pos hx]

private lemma map_innerSL_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    (ProbabilityTheory.stdGaussian E).map (innerSL ℝ u) = ProbabilityTheory.gaussianReal 0 1 := by
  have hg : ProbabilityTheory.HasGaussianLaw (innerSL ℝ u) (ProbabilityTheory.stdGaussian E) :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id.map_fun (innerSL ℝ u)
  rw [hg.map_eq_gaussianReal, ProbabilityTheory.integral_strongDual_stdGaussian,
    ProbabilityTheory.variance_dual_stdGaussian]
  simp [hu]

private lemma ae_inner_ne_zero_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    ∀ᵐ x ∂(ProbabilityTheory.stdGaussian E), ⟪u, x⟫_ℝ ≠ 0 := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have hnull : (ProbabilityTheory.stdGaussian E) {x | ⟪u, x⟫_ℝ = 0} = 0 := by
    rw [show {x : E | ⟪u, x⟫_ℝ = 0} = L ⁻¹' {0} by ext x; simp [L],
      ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0),
      map_innerSL_stdGaussian hu, ProbabilityTheory.gaussianReal_apply 0 one_ne_zero {0}]
    exact setLIntegral_measure_zero _ _ (by simp)
  exact ae_iff.2 (by simpa [ne_eq, not_not] using hnull)

/-- Symmetry of the Gaussian sign observable: `∫ x, Real.sign ⟪u, x⟫_ℝ ∂stdGaussian E = 0`. -/
theorem integral_sign_inner_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u : E) :
    ∫ x : E, Real.sign ⟪u, x⟫_ℝ ∂(ProbabilityTheory.stdGaussian E) = 0 := by
  have hodd : Function.Odd fun x : E ↦ Real.sign ⟪u, x⟫_ℝ := fun x ↦ by
    simp [inner_neg_right, Real.sign_neg]
  simpa using ProbabilityTheory.IsGaussian.integral_comp_sub_eq_zero_of_odd
    (ProbabilityTheory.stdGaussian E) hodd

private lemma integral_Ioi_mul_exp_neg_sq_div_two :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2 / 2) = 1 := by
  let g : ℝ → ℝ := fun r ↦ -Real.exp (-r ^ 2 / 2)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-r ^ 2 / 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r := by
      simpa [div_eq_mul_inv, mul_comm] using
        (((hasDerivAt_pow 2 r).neg.div_const 2)).congr_deriv (by ring)
    exact (HasDerivAt.neg (HasDerivAt.exp h1)).congr_deriv (by ring)
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 / 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    simpa [g, neg_div, neg_zero] using
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)).neg
  simpa [g] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg (Set.mem_Ioi.1 hr).le (Real.exp_pos _).le) htend

private lemma intervalIntegrable_sign_cos_mul {φ : ℝ} (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ)))
      volume a b := by
  have hbound (c d : ℝ) :
      IntegrableOn (fun θ ↦ Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ)))
        (Set.Ioc c d) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) := ⟨by simp⟩
    refine MeasureTheory.Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 ?_
    · exact (measurable_real_sign.comp Real.measurable_cos).mul
        (measurable_real_sign.comp (Real.measurable_cos.comp (measurable_id.sub measurable_const)))
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_real_sign_le_one _)).trans (abs_real_sign_le_one _)
  exact ⟨hbound a b, hbound b a⟩

private lemma setIntegral_const_sign_cos {φ a b c : ℝ} (hab : a ≤ b)
    (hc : ∀ θ ∈ Set.Ioo a b, Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ)) = c) :
    ∫ θ in a..b, Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ)) = c * (b - a) := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hc, MeasureTheory.setIntegral_const,
    Real.volume_real_Ioo, smul_eq_mul, max_eq_left (sub_nonneg.2 hab), mul_comm]

private lemma cos_neg_of_mem_Ioo_pi_div_two {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) : Real.cos x < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2])

private lemma cos_neg_of_mem_Ioo_neg_pi_div_two {x : ℝ}
    (hx : x ∈ Set.Ioo (-(3 * Real.pi / 2)) (-(Real.pi / 2))) : Real.cos x < 0 := by
  rw [← Real.cos_neg]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hx.2]) (by linarith [hx.1])

private lemma integral_sign_cos_Ioo {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ)) = 2 * Real.pi - 4 * φ := by
  let f : ℝ → ℝ := fun θ ↦ Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ))
  have hper : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f]
    rw [Real.cos_add_two_pi, show θ + 2 * Real.pi - φ = (θ - φ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hsplit : ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f θ =
      ((∫ θ in (-(Real.pi / 2))..(φ - Real.pi / 2), f θ) +
        (∫ θ in (φ - Real.pi / 2)..(Real.pi / 2), f θ)) +
      ((∫ θ in (Real.pi / 2)..(φ + Real.pi / 2), f θ) +
        (∫ θ in (φ + Real.pi / 2)..(3 * Real.pi / 2), f θ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sign_cos_mul _ _) (intervalIntegrable_sign_cos_mul _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sign_cos_mul _ _) (intervalIntegrable_sign_cos_mul _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sign_cos_mul _ _) (intervalIntegrable_sign_cos_mul _ _)]
  have hI1 := setIntegral_const_sign_cos (φ := φ) (a := -(Real.pi / 2)) (b := φ - Real.pi / 2)
    (c := -1) (by linarith) fun θ hθ ↦ by
      rw [Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2]⟩),
        Real.sign_of_neg (cos_neg_of_mem_Ioo_neg_pi_div_two
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩), mul_neg_one]
  have hI2 := setIntegral_const_sign_cos (φ := φ) (a := φ - Real.pi / 2) (b := Real.pi / 2)
    (c := 1) (by linarith) fun θ hθ ↦ by
      rw [Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩),
        Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩),
        mul_one]
  have hI3 := setIntegral_const_sign_cos (φ := φ) (a := Real.pi / 2) (b := φ + Real.pi / 2)
    (c := -1) (by linarith) fun θ hθ ↦ by
      rw [Real.sign_of_neg (cos_neg_of_mem_Ioo_pi_div_two ⟨hθ.1, by linarith [hθ.2]⟩),
        Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩),
        neg_one_mul]
  have hI4 := setIntegral_const_sign_cos (φ := φ) (a := φ + Real.pi / 2) (b := 3 * Real.pi / 2)
    (c := 1) (by linarith) fun θ hθ ↦ by
      rw [Real.sign_of_neg (cos_neg_of_mem_Ioo_pi_div_two ⟨by linarith [hθ.1], hθ.2⟩),
        Real.sign_of_neg (cos_neg_of_mem_Ioo_pi_div_two ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)]
      norm_num
  change ∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ = 2 * Real.pi - 4 * φ
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    show ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f θ by
      simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring,
        show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] using
        hper.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2)),
    hsplit, hI1, hI2, hI3, hI4]
  ring

private lemma gaussian_sign_two_dim_pi (φ : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.sign (x 0) * Real.sign (Real.cos φ * x 0 + Real.sin φ * x 1)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      ∫ p : ℝ × ℝ, ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) *
        (Real.sign p.1 * Real.sign (Real.cos φ * p.1 + Real.sin φ * p.2)) ∂volume := by
  -- Step 1: Rewrite standard Gaussian via its isotropic Lebesgue density on `ℝ^2`.
  let d : EuclideanSpace ℝ (Fin 2) → ℝ≥0 := fun x ↦
    Real.toNNReal ((2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2))
  have hd_meas : Measurable d := (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
    (2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2)).real_toNNReal
  have hdens : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) =
      volume.withDensity fun x ↦ (d x : ℝ≥0∞) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpow : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [Fintype.card_fin, Nat.cast_ofNat, show -(2 : ℝ) / 2 = (-1 : ℤ) by norm_num,
        Real.rpow_intCast, zpow_neg_one]
    rw [hpow]
    rfl
  -- Step 2: Push the density integral forward along `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`.
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
      (PiLp.volume_preserving_toLp (Fin 2)).symm
  rw [hdens, _root_.integral_withDensity_eq_integral_smul hd_meas,
    ← he_mp.integral_comp e.measurableEmbedding]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)]
  have hx_norm : ‖x‖ ^ 2 = (e x).1 ^ 2 + (e x).2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  change ((2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2)) *
      (Real.sign (x 0) * Real.sign (Real.cos φ * x 0 + Real.sin φ * x 1)) =
    (2 * Real.pi)⁻¹ * Real.exp (-((e x).1 ^ 2 + (e x).2 ^ 2) / 2) *
      (Real.sign (e x).1 * Real.sign (Real.cos φ * (e x).1 + Real.sin φ * (e x).2))
  rw [hx_norm]
  rfl

private lemma gaussian_sign_two_dim {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.sign (x 0) * Real.sign (Real.cos φ * x 0 + Real.sin φ * x 1)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) = 1 - 2 * φ / Real.pi := by
  let g : ℝ × ℝ → ℝ := fun p ↦ ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) *
    (Real.sign p.1 * Real.sign (Real.cos φ * p.1 + Real.sin φ * p.2))
  let f₁ : ℝ → ℝ := fun r ↦ (2 * Real.pi)⁻¹ * (r * Real.exp (-r ^ 2 / 2))
  let f₂ : ℝ → ℝ := fun θ ↦ Real.sign (Real.cos θ) * Real.sign (Real.cos (θ - φ))
  have hstep4 : ∫ p : ℝ × ℝ, g p = ∫ q in polarCoord.target, f₁ q.1 * f₂ q.2 := by
    rw [← integral_comp_polarCoord_symm]
    refine MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
    simp only [g, f₁, f₂, polarCoord_symm_apply, smul_eq_mul]
    have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq q.2]
    have hcos_sub : Real.cos φ * (q.1 * Real.cos q.2) + Real.sin φ * (q.1 * Real.sin q.2) =
        q.1 * Real.cos (q.2 - φ) := by
      rw [Real.cos_sub]
      ring
    rw [hsq, hcos_sub, real_sign_mul_pos hq.1, real_sign_mul_pos hq.1]
    ring
  have hstep5 : ∫ q in polarCoord.target, f₁ q.1 * f₂ q.2 =
      (2 * Real.pi)⁻¹ * (2 * Real.pi - 4 * φ) := by
    rw [polarCoord_target, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul]
    have h1 : ∫ r in Set.Ioi (0 : ℝ), f₁ r = (2 * Real.pi)⁻¹ := by
      change ∫ r in Set.Ioi (0 : ℝ), (2 * Real.pi)⁻¹ * (r * Real.exp (-r ^ 2 / 2)) = _
      rw [MeasureTheory.integral_const_mul, integral_Ioi_mul_exp_neg_sq_div_two, mul_one]
    rw [h1, integral_sign_cos_Ioo hφ0 hφπ]
  rw [gaussian_sign_two_dim_pi φ]
  change ∫ p : ℝ × ℝ, g p = 1 - 2 * φ / Real.pi
  rw [hstep4, hstep5]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Grothendieck's `arcsin` identity**. -/
theorem krivine_gaussian_sign_arcsin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ x : E, Real.sign ⟪u, x⟫_ℝ * Real.sign ⟪v, x⟫_ℝ ∂(ProbabilityTheory.stdGaussian E) =
      (2 / Real.pi) * Real.arcsin ⟪u, v⟫_ℝ := by
  set a : ℝ := ⟪u, v⟫_ℝ
  have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 (by simpa [a, hu, hv] using abs_real_inner_le_norm u v)
  -- Step 1: Handle the collinear cases `⟪u, v⟫ = 1` and `⟪u, v⟫ = -1`.
  rcases eq_or_lt_of_le ha_mem.2 with ha1 | ha_lt1
  · have huv : u = v := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      rw [norm_sub_sq_real, hu, hv]
      linarith [show ⟪u, v⟫_ℝ = 1 from ha1])))
    subst huv
    have hae : ∀ᵐ x ∂(ProbabilityTheory.stdGaussian E),
        Real.sign ⟪u, x⟫_ℝ * Real.sign ⟪u, x⟫_ℝ = 1 := by
      filter_upwards [ae_inner_ne_zero_stdGaussian hu] with x hx
      rcases Real.sign_apply_eq_of_ne_zero ⟪u, x⟫_ℝ hx with h | h <;> simp [h]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul, show a = 1 from ha1, Real.arcsin_one]
    field_simp [Real.pi_ne_zero]
  rcases eq_or_lt_of_le ha_mem.1 with ha_neg1 | ha_gt_neg1
  · have huv : v = -u := eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      rw [norm_add_sq_real, hu, hv]
      linarith [show ⟪u, v⟫_ℝ = -1 from ha_neg1.symm])))
    subst huv
    have hae : ∀ᵐ x ∂(ProbabilityTheory.stdGaussian E),
        Real.sign ⟪u, x⟫_ℝ * Real.sign ⟪-u, x⟫_ℝ = -1 := by
      filter_upwards [ae_inner_ne_zero_stdGaussian hu] with x hx
      rw [inner_neg_left, Real.sign_neg]
      rcases Real.sign_apply_eq_of_ne_zero ⟪u, x⟫_ℝ hx with h | h <;> simp [h]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, show a = -1 from ha_neg1.symm,
      Real.arcsin_neg_one]
    field_simp [Real.pi_ne_zero]
  -- Step 2: Orthonormalize `{u, v}` into an isometric copy of `ℝ^2` inside `E`.
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  set s : ℝ := √(1 - a ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 h1a2
  let e₁ : E := u
  let e₂ : E := s⁻¹ • (v - a • u)
  let e : Fin 2 → E := ![e₁, e₂]
  have he12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp only [e₁, e₂, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one]
    simp [a]
  have he2_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      simp only [e₂, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), mul_pow,
        norm_sub_sq_real, real_inner_smul_right, hu, hv, one_pow]
      have hsq_s : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a2.le
      have hvu : ⟪v, u⟫_ℝ = a := (real_inner_comm v u).symm
      rw [hvu, sq_abs]
      field_simp [hs_pos.ne']
      rw [hsq_s]
      ring
    nlinarith [norm_nonneg e₂]
  have he : Orthonormal ℝ e := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [e, e₁, hu, he12, he2_norm, real_inner_comm]
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range e)
  have huK : u ∈ K := Submodule.subset_span ⟨0, rfl⟩
  have hvK : v ∈ K := by
    rw [show v = a • e 0 + s • e 1 by simp [e, e₁, e₂, smul_smul, mul_inv_cancel₀ hs_pos.ne']]
    exact K.add_mem (K.smul_mem a (Submodule.subset_span ⟨0, rfl⟩))
      (K.smul_mem s (Submodule.subset_span ⟨1, rfl⟩))
  let Ψ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] K :=
    { toLinearMap := he.synthesisMapIsometry.toLinearMap.codRestrict K fun y ↦ by
        change he.synthesisMapIsometry.toLinearMap y ∈ Submodule.span ℝ (Set.range e)
        rw [← he.range_synthesisMapIsometry]
        exact LinearMap.mem_range_self _ y
      norm_map' := fun y ↦ he.synthesisMapIsometry.norm_map y }
  have hΨ_surj : Function.Surjective Ψ := fun ⟨y, hy⟩ ↦ by
    have hy' : y ∈ LinearMap.range he.synthesisMapIsometry.toLinearMap := by
      rwa [he.range_synthesisMapIsometry]
    obtain ⟨z, rfl⟩ := hy'
    exact ⟨z, rfl⟩
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.ofSurjective Ψ hΨ_surj
  set φ : ℝ := Real.arccos a
  have hcosφ : Real.cos φ = a := Real.cos_arccos ha_mem.1 ha_mem.2
  have hsinφ : Real.sin φ = s := Real.sin_arccos a
  have hΦ_apply (z : EuclideanSpace ℝ (Fin 2)) : (Φ z : E) = z 0 • e 0 + z 1 • e 1 := by
    change he.synthesisMapIsometry z = _
    rw [Orthonormal.synthesisMapIsometry_apply, Fin.sum_univ_two]
  have hΦ_u : Φ (WithLp.toLp 2 ![1, 0]) = ⟨u, huK⟩ :=
    Subtype.ext (by rw [hΦ_apply]; simp [e, e₁])
  have hΦ_v : Φ (WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) = ⟨v, hvK⟩ := Subtype.ext (by
    rw [hΦ_apply]
    simp [hcosφ, hsinφ, e, e₁, e₂, smul_smul, mul_inv_cancel₀ hs_pos.ne'])
  -- Step 3: Project `stdGaussian E` onto `K` and pull back along `Φ` to `ℝ^2`.
  have hmeasK : Measurable fun y : K ↦
      Real.sign ⟪(⟨u, huK⟩ : K), y⟫_ℝ * Real.sign ⟪(⟨v, hvK⟩ : K), y⟫_ℝ :=
    (measurable_real_sign.comp (innerSL ℝ (⟨u, huK⟩ : K)).continuous.measurable).mul
      (measurable_real_sign.comp (innerSL ℝ (⟨v, hvK⟩ : K)).continuous.measurable)
  have hproj : ∫ x : E, Real.sign ⟪u, x⟫_ℝ * Real.sign ⟪v, x⟫_ℝ ∂(ProbabilityTheory.stdGaussian E) =
      ∫ y : K, Real.sign ⟪(⟨u, huK⟩ : K), y⟫_ℝ * Real.sign ⟪(⟨v, hvK⟩ : K), y⟫_ℝ
        ∂(ProbabilityTheory.stdGaussian K) := by
    rw [← K.map_orthogonalProjectionOnto_stdGaussian,
      MeasureTheory.integral_map K.orthogonalProjectionOnto.continuous.measurable.aemeasurable
        hmeasK.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, huK⟩ x,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v, hvK⟩ x]
  have hpull : ∫ y : K, Real.sign ⟪(⟨u, huK⟩ : K), y⟫_ℝ * Real.sign ⟪(⟨v, hvK⟩ : K), y⟫_ℝ
        ∂(ProbabilityTheory.stdGaussian K) =
      ∫ z : EuclideanSpace ℝ (Fin 2),
        Real.sign (z 0) * Real.sign (Real.cos φ * z 0 + Real.sin φ * z 1)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    rw [← ProbabilityTheory.stdGaussian_map Φ,
      MeasureTheory.integral_map Φ.continuous.measurable.aemeasurable hmeasK.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have h1 : ⟪(⟨u, huK⟩ : K), Φ z⟫_ℝ = z 0 := by
      rw [← hΦ_u, Φ.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    have h2 : ⟪(⟨v, hvK⟩ : K), Φ z⟫_ℝ = Real.cos φ * z 0 + Real.sin φ * z 1 := by
      rw [← hΦ_v, Φ.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, mul_comm]
    rw [h1, h2]
  rw [hproj, hpull, gaussian_sign_two_dim (Real.arccos_nonneg a) (Real.arccos_le_pi a),
    Real.arccos_eq_pi_div_two_sub_arcsin a]
  field_simp [Real.pi_ne_zero]
  ring

end GaussianArcsinIdentity

/-! ### Krivine's Matrix Grothendieck Inequality -/

section KrivineMatrixGrothendieck

private def signedOddTensor (d : ℕ) (σ : ℝ) (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (2 * k + 1) → Fin d) :=
  let c := Real.log (1 + √2)
  WithLp.toLp 2 fun α : Fin (2 * k + 1) → Fin d ↦
    σ ^ k * √(c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * ∏ r : Fin (2 * k + 1), u (α r)

private lemma inner_signedOddTensor {d k : ℕ} (σ τ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪signedOddTensor d σ k u, signedOddTensor d τ k v⟫_ℝ =
      (σ * τ) ^ k * (Real.log (1 + √2) * ⟪u, v⟫_ℝ) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) := by
  set c := Real.log (1 + √2)
  have hfac_nn : 0 ≤ c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    have := log_one_add_sqrt_two_pos.le
    positivity
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [signedOddTensor, star_trivial, dotProduct, PiLp.toLp_apply]
  calc ∑ α : Fin (2 * k + 1) → Fin d,
        (τ ^ k * √(c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * ∏ r, v (α r)) *
          (σ ^ k * √(c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * ∏ r, u (α r))
      = (σ * τ) ^ k * (√(c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          √(c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) *
          ∑ α : Fin (2 * k + 1) → Fin d, ∏ r, u (α r) * v (α r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [show ∏ r, u (α r) * v (α r) = (∏ r, v (α r)) * ∏ r, u (α r) by
          rw [Finset.prod_mul_distrib, mul_comm], mul_pow]
        ring
    _ = (σ * τ) ^ k * (c ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          (∑ m : Fin d, u m * v m) ^ (2 * k + 1) := by
        rw [Real.mul_self_sqrt hfac_nn, Fintype.sum_pow]
    _ = (σ * τ) ^ k * (c * ⟪u, v⟫_ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
        rw [show ⟪u, v⟫_ℝ = ∑ m : Fin d, u m * v m by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, mul_comm], mul_pow]
        ring

private lemma norm_sq_signedOddTensor {d k : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖signedOddTensor d σ k u‖ ^ 2 =
      Real.log (1 + √2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_signedOddTensor, real_inner_self_eq_norm_sq, hu,
    one_pow, mul_one, show σ * σ = 1 by linarith [sq σ], one_pow, one_mul]

private lemma memℓp_signedOddTensor {d : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    Memℓp (fun k : ℕ ↦ signedOddTensor d σ k u) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hnorm_sq (k : ℕ) : ‖signedOddTensor d σ k u‖ ^ (2 : ℝ≥0∞).toReal =
      Real.log (1 + √2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by simp, Real.rpow_natCast,
      norm_sq_signedOddTensor hσ hu]
  simp_rw [hnorm_sq]
  exact (Real.hasSum_sinh (Real.log (1 + √2))).summable

private lemma norm_signedOddTensor_lp {d : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖(⟨fun k : ℕ ↦ signedOddTensor d σ k u, memℓp_signedOddTensor hσ hu⟩ :
      lp (fun k : ℕ ↦ EuclideanSpace ℝ (Fin (2 * k + 1) → Fin d)) 2)‖ = 1 := by
  set U : lp (fun k : ℕ ↦ EuclideanSpace ℝ (Fin (2 * k + 1) → Fin d)) 2 :=
    ⟨fun k ↦ signedOddTensor d σ k u, memℓp_signedOddTensor hσ hu⟩
  have hsq : ‖U‖ ^ 2 = 1 := by
    have hr := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) U
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by simp] at hr
    have hterm (k : ℕ) : ‖U k‖ ^ (2 : ℝ) =
        Real.log (1 + √2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      change ‖signedOddTensor d σ k u‖ ^ (2 : ℝ) = _
      rw [Real.rpow_two, norm_sq_signedOddTensor hσ hu]
    rw [show ‖U‖ ^ 2 = ‖U‖ ^ (2 : ℝ) by norm_cast, hr, tsum_congr hterm,
      (Real.hasSum_sinh (Real.log (1 + √2))).tsum_eq, sinh_log_one_add_sqrt_two]
  nlinarith [norm_nonneg U]

private lemma inner_signedOddTensor_lp {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪(⟨fun k : ℕ ↦ signedOddTensor d 1 k u, memℓp_signedOddTensor (one_pow 2) hu⟩ :
        lp (fun k : ℕ ↦ EuclideanSpace ℝ (Fin (2 * k + 1) → Fin d)) 2),
      (⟨fun k : ℕ ↦ signedOddTensor d (-1) k v, memℓp_signedOddTensor (by norm_num) hv⟩ :
        lp (fun k : ℕ ↦ EuclideanSpace ℝ (Fin (2 * k + 1) → Fin d)) 2)⟫_ℝ =
      Real.sin (Real.log (1 + √2) * ⟪u, v⟫_ℝ) := by
  rw [lp.inner_eq_tsum]
  have hterm (k : ℕ) : ⟪signedOddTensor d 1 k u, signedOddTensor d (-1) k v⟫_ℝ =
      (-1 : ℝ) ^ k * (Real.log (1 + √2) * ⟪u, v⟫_ℝ) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) := by
    rw [inner_signedOddTensor]
    simp
  rw [tsum_congr hterm]
  exact (Real.hasSum_sin (Real.log (1 + √2) * ⟪u, v⟫_ℝ)).tsum_eq

private lemma krivine_grothendieck_matrix_ineq_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Matrix ι κ ℝ) {C : ℝ}
    (h : ∀ (s : ι → ℝ) (t : κ → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, a i j * s i * t j| ≤ C)
    {d : ℕ} {u : ι → EuclideanSpace ℝ (Fin d)} {v : κ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ krivineConstant * C := by
  -- Step 1: Embed the odd tensor direct sums into a finite-dimensional Euclidean space.
  let H := lp (fun k : ℕ ↦ EuclideanSpace ℝ (Fin (2 * k + 1) → Fin d)) 2
  let U : ι → H :=
    fun i ↦ ⟨fun k ↦ signedOddTensor d 1 k (u i), memℓp_signedOddTensor (one_pow 2) (hu i)⟩
  let V : κ → H :=
    fun j ↦ ⟨fun k ↦ signedOddTensor d (-1) k (v j), memℓp_signedOddTensor (by norm_num) (hv j)⟩
  obtain ⟨W, hW_norm, hW_inner⟩ :=
    EuclideanSpace.exists_norm_eq_and_inner_eq (𝕜 := ℝ) (Sum.elim U V)
  let U' : ι → EuclideanSpace ℝ (ι ⊕ κ) := fun i ↦ W (.inl i)
  let V' : κ → EuclideanSpace ℝ (ι ⊕ κ) := fun j ↦ W (.inr j)
  have hU'_norm (i : ι) : ‖U' i‖ = 1 := by
    rw [hW_norm (.inl i), Sum.elim_inl]
    exact norm_signedOddTensor_lp (one_pow 2) (hu i)
  have hV'_norm (j : κ) : ‖V' j‖ = 1 := by
    rw [hW_norm (.inr j), Sum.elim_inr]
    exact norm_signedOddTensor_lp (by norm_num) (hv j)
  -- Step 2: Recover `⟪u i, v j⟫` as `krivineConstant` times a Gaussian sign correlation.
  have hid (i : ι) (j : κ) : ⟪u i, v j⟫_ℝ = krivineConstant * ∫ x : EuclideanSpace ℝ (ι ⊕ κ),
      Real.sign ⟪U' i, x⟫_ℝ * Real.sign ⟪V' j, x⟫_ℝ
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (ι ⊕ κ))) := by
    rw [krivine_gaussian_sign_arcsin (hU'_norm i) (hV'_norm j),
      show ⟪U' i, V' j⟫_ℝ = Real.sin (Real.log (1 + √2) * ⟪u i, v j⟫_ℝ) by
        rw [hW_inner (.inl i) (.inr j), Sum.elim_inl, Sum.elim_inr]
        exact inner_signedOddTensor_lp (hu i) (hv j)]
    have hbd := abs_le.1 (by simpa [hu i, hv j] using abs_real_inner_le_norm (u i) (v j))
    have hlt := log_one_add_sqrt_two_lt_pi_div_two
    have hpos := log_one_add_sqrt_two_pos
    rw [Real.arcsin_sin (by nlinarith) (by nlinarith), krivineConstant_def]
    field_simp [Real.pi_ne_zero, hpos.ne']
  -- Step 3: Average the scalar bound over the standard Gaussian measure.
  have hint (i : ι) (j : κ) : Integrable (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦
        a i j * Real.sign ⟪U' i, x⟫_ℝ * Real.sign ⟪V' j, x⟫_ℝ)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (ι ⊕ κ))) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) |a i j| ?_
    · exact (measurable_const.mul (measurable_real_sign.comp
        (innerSL ℝ (U' i)).continuous.measurable)).mul
        (measurable_real_sign.comp (innerSL ℝ (V' j)).continuous.measurable)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (abs_real_sign_le_one _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (abs_real_sign_le_one _))
  have hsum_int : ∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ = krivineConstant * ∫ x : EuclideanSpace ℝ (ι ⊕ κ),
      (∑ i, ∑ j, a i j * Real.sign ⟪U' i, x⟫_ℝ * Real.sign ⟪V' j, x⟫_ℝ)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (ι ⊕ κ))) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
    rw [hid i j]
    ring
  rw [hsum_int, abs_mul, abs_of_pos krivineConstant_pos, ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_of_norm_le_const (C := C)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact h (fun i ↦ Real.sign ⟪U' i, x⟫_ℝ) (fun j ↦ Real.sign ⟪V' j, x⟫_ℝ)
        (fun _ ↦ abs_real_sign_le_one _) (fun _ ↦ abs_real_sign_le_one _))).trans (by simp))
    krivineConstant_pos.le

private def padUnit (d : ℕ) (b : Bool) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 fun k : Fin (d + 2) ↦
    if hk : k.val < d then x ⟨k.val, hk⟩
    else if k.val = (if b then d else d + 1) then √(1 - ‖x‖ ^ 2) else 0

private lemma norm_padUnit {d : ℕ} (b : Bool) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    ‖padUnit d b x‖ = 1 := by
  have hsum : ∑ k : Fin (d + 2), (padUnit d b x k) ^ 2 = 1 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hhead : ∑ m : Fin d, (padUnit d b x ⟨m.val, by omega⟩) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [padUnit, m.isLt]
    change (∑ m : Fin d, (padUnit d b x ⟨m.val, by omega⟩) ^ 2) +
        (padUnit d b x ⟨d, by omega⟩) ^ 2 + (padUnit d b x ⟨d + 1, by omega⟩) ^ 2 = 1
    rw [hhead]
    cases b <;> simp [padUnit, Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) hx))]
  have hsq : ‖padUnit d b x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hsum
  nlinarith [norm_nonneg (padUnit d b x)]

private lemma inner_padUnit {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪padUnit d true x, padUnit d false y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hhead : ∑ m : Fin d, padUnit d false y ⟨m.val, by omega⟩ *
      padUnit d true x ⟨m.val, by omega⟩ = ∑ m : Fin d, y m * x m :=
    Finset.sum_congr rfl fun m _ ↦ by simp [padUnit, m.isLt]
  change (∑ m : Fin d,
        padUnit d false y ⟨m.val, by omega⟩ * padUnit d true x ⟨m.val, by omega⟩) +
      padUnit d false y ⟨d, by omega⟩ * padUnit d true x ⟨d, by omega⟩ +
      padUnit d false y ⟨d + 1, by omega⟩ * padUnit d true x ⟨d + 1, by omega⟩ =
      ∑ m : Fin d, y m * x m
  rw [hhead]
  simp [padUnit]

/-- **Krivine's sharp matrix Grothendieck inequality** over `ℝ`. -/
theorem krivine_grothendieck_matrix_ineq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Matrix ι κ ℝ) {C : ℝ}
    (h : ∀ (s : ι → ℝ) (t : κ → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, a i j * s i * t j| ≤ C)
    {u : ι → E} {v : κ → E} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ krivineConstant * C := by
  obtain ⟨w, hw_norm, hw_inner⟩ :=
    EuclideanSpace.exists_norm_eq_and_inner_eq (𝕜 := ℝ) (Sum.elim u v)
  let d := Fintype.card (ι ⊕ κ)
  let iso : EuclideanSpace ℝ (ι ⊕ κ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (ι ⊕ κ))
  let u₀ : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ iso (w (.inl i))
  let v₀ : κ → EuclideanSpace ℝ (Fin d) := fun j ↦ iso (w (.inr j))
  have huv₁ (i : ι) (j : κ) : ⟪padUnit d true (u₀ i), padUnit d false (v₀ j)⟫_ℝ = ⟪u i, v j⟫_ℝ := by
    rw [inner_padUnit, iso.inner_map_map, hw_inner (.inl i) (.inr j)]
    rfl
  simp_rw [← huv₁]
  exact krivine_grothendieck_matrix_ineq_unit a h
    (fun i ↦ norm_padUnit true (by rw [iso.norm_map, hw_norm (.inl i)]; exact hu i))
    (fun j ↦ norm_padUnit false (by rw [iso.norm_map, hw_norm (.inr j)]; exact hv j))

/-- **Krivine–Grothendieck matrix inequality** over any `RCLike` field. -/
theorem krivine_grothendieck_matrix_ineq_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Matrix ι κ 𝕜) {C : ℝ}
    (h : ∀ (s : ι → 𝕜) (t : κ → 𝕜), (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖t j‖ ≤ 1) →
      ‖∑ i, ∑ j, a i j * s i * t j‖ ≤ C)
    {u : ι → E} {v : κ → E} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i, ∑ j, a i j * ⟪u i, v j⟫_𝕜‖ ≤ 2 * krivineConstant * C := by
  set z := ∑ i, ∑ j, a i j * ⟪u i, v j⟫_𝕜
  obtain ⟨ω, hω₁, hz⟩ := RCLike.exists_norm_eq_mul_self z
  have hω : ‖ω‖ ≤ 1 := hω₁.le
  have hωz : ‖z‖ = RCLike.re (ω * z) := by rw [← hz, RCLike.ofReal_re]
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  have hre (x y : E) : ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜 := real_inner_eq_re_inner 𝕜 x y
  have hsplit : RCLike.re (ω * z) =
      ∑ i, ∑ j, RCLike.re (ω * a i j) * ⟪u i, v j⟫_ℝ +
        ∑ i, ∑ j, RCLike.im (ω * a i j) * ⟪u i, (RCLike.I : 𝕜) • v j⟫_ℝ := by
    simp only [z, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib, hre, inner_smul_right,
      RCLike.I_mul_re]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, RCLike.mul_re]
      ring
  have hIv (j : κ) : ‖(RCLike.I : 𝕜) • v j‖ ≤ 1 := by
    rw [norm_smul]
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      rw [RCLike.norm_I]
      split_ifs <;> norm_num
    exact (mul_le_mul hI (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h₁ := krivine_grothendieck_matrix_ineq (fun i j ↦ RCLike.re (ω * a i j))
    (fun s t hs ht ↦ by
      simpa using a.abs_sum_sum_map_mul_mul_mul_le h hω RCLike.reCLM RCLike.abs_re_le_norm hs ht)
    hu hv
  have h₂ := krivine_grothendieck_matrix_ineq (fun i j ↦ RCLike.im (ω * a i j))
    (fun s t hs ht ↦ by
      simpa using a.abs_sum_sum_map_mul_mul_mul_le h hω RCLike.imCLM RCLike.abs_im_le_norm hs ht)
    hu hIv
  rw [hωz, hsplit]
  linarith [le_abs_self (∑ i, ∑ j, RCLike.re (ω * a i j) * ⟪u i, v j⟫_ℝ),
    le_abs_self (∑ i, ∑ j, RCLike.im (ω * a i j) * ⟪u i, (RCLike.I : 𝕜) • v j⟫_ℝ)]

end KrivineMatrixGrothendieck

/-! ### Gaussian `L¹` Isometry and the Little Grothendieck Inequality -/

section GaussianL1AndLittleGrothendieck

/-- **Gaussian `L¹` isometric embedding**: `E →ₗᵢ[ℝ] Lp ℝ 1 (stdGaussian E)`. -/
def gaussianL1Isometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    E →ₗᵢ[ℝ] Lp ℝ 1 (ProbabilityTheory.stdGaussian E) where
  toFun x := √(Real.pi / 2) •
    (TauCeti.Probability.memLp_inner_stdGaussian x 1 ENNReal.one_ne_top).toLp (fun y ↦ ⟪x, y⟫_ℝ)
  map_add' x z := by
    rw [← smul_add]
    congr 1
    apply Lp.ext
    let m (v : E) := TauCeti.Probability.memLp_inner_stdGaussian v 1 ENNReal.one_ne_top
    let fx := (m x).toLp (fun y ↦ ⟪x, y⟫_ℝ)
    let fz := (m z).toLp (fun y ↦ ⟪z, y⟫_ℝ)
    filter_upwards [(m (x + z)).coeFn_toLp, Lp.coeFn_add fx fz,
      (m x).coeFn_toLp, (m z).coeFn_toLp] with y h₁ h₂ h₃ h₄
    change _ = (fx + fz) y
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, inner_add_left]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_comm]
    congr 1
    apply Lp.ext
    let m (v : E) := TauCeti.Probability.memLp_inner_stdGaussian v 1 ENNReal.one_ne_top
    let fx := (m x).toLp (fun y ↦ ⟪x, y⟫_ℝ)
    filter_upwards [(m (c • x)).coeFn_toLp, Lp.coeFn_smul c fx, (m x).coeFn_toLp] with y h₁ h₂ h₃
    change _ = (c • fx) y
    rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, real_inner_smul_left]
  norm_map' x := by
    let m := TauCeti.Probability.memLp_inner_stdGaussian x 1 ENNReal.one_ne_top
    change ‖√(Real.pi / 2) • m.toLp (fun y ↦ ⟪x, y⟫_ℝ)‖ = ‖x‖
    have hnorm_lp : ‖m.toLp (fun y ↦ ⟪x, y⟫_ℝ)‖ = √(2 / Real.pi) * ‖x‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      have hint_eq : ∫ y, ‖(m.toLp (fun y ↦ ⟪x, y⟫_ℝ)) y‖ ∂(ProbabilityTheory.stdGaussian E) =
          ∫ y, |⟪x, y⟫_ℝ| ∂(ProbabilityTheory.stdGaussian E) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [m.coeFn_toLp] with y hy
        simp [hy, Real.norm_eq_abs]
      rw [hint_eq]
      by_cases hx : x = 0
      · simp [hx]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
        let u : E := ‖x‖⁻¹ • x
        have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
        let L : StrongDual ℝ E := innerSL ℝ u
        have hlaw := map_innerSL_stdGaussian hu
        have hscale (y : E) : |⟪x, y⟫_ℝ| = ‖x‖ * |L y| := by
          rw [show ⟪x, y⟫_ℝ = ‖x‖ * L y by
            simp only [L, innerSL_apply_apply, u, real_inner_smul_left]
            field_simp [hx_pos.ne'], abs_mul, abs_of_pos hx_pos]
        simp_rw [hscale, MeasureTheory.integral_const_mul]
        rw [show ∫ y, |L y| ∂(ProbabilityTheory.stdGaussian E) =
            ∫ t : ℝ, |t| ∂(ProbabilityTheory.gaussianReal 0 1) by
          rw [← hlaw, MeasureTheory.integral_map L.continuous.measurable.aemeasurable
            continuous_abs.measurable.aestronglyMeasurable],
          TauCeti.Probability.integral_abs_gaussianReal 1, NNReal.coe_one, mul_one, mul_comm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hnorm_lp, ← mul_assoc,
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
      Real.sqrt_one, one_mul]

/-- Almost-everywhere representative of `gaussianL1Isometry`. -/
theorem gaussianL1Isometry_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) :
    gaussianL1Isometry E x =ᵐ[ProbabilityTheory.stdGaussian E]
      fun y ↦ √(Real.pi / 2) * ⟪x, y⟫_ℝ := by
  let m := TauCeti.Probability.memLp_inner_stdGaussian x 1 ENNReal.one_ne_top
  filter_upwards [Lp.coeFn_smul (√(Real.pi / 2)) (m.toLp (fun y ↦ ⟪x, y⟫_ℝ)),
    m.coeFn_toLp] with y hy₁ hy₂
  change (√(Real.pi / 2) • m.toLp (fun y ↦ ⟪x, y⟫_ℝ)) y = _
  rw [hy₁, Pi.smul_apply, smul_eq_mul, hy₂]

private lemma norm_sq_sub_le_three_mul {H : Type*} [NormedAddCommGroup H]
    {a b : H} {M δ : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hdiff : ‖a - b‖ ≤ M * δ) : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ 3 * M ^ 2 * δ := by
  rcases le_total ‖a‖ ‖b‖ with hle | hge
  · have h1 : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have h2 : 0 ≤ 3 * M ^ 2 * δ := by positivity
    linarith
  · have hb : ‖b‖ ≤ M + M * δ := by
      have h := norm_le_norm_sub_add b a
      rw [norm_sub_rev] at h
      linarith
    have hmul_sum : ‖a‖ + ‖b‖ ≤ 3 * M := by nlinarith
    have hsub_le : ‖a‖ - ‖b‖ ≤ M * δ := (norm_sub_norm_le a b).trans hdiff
    have hmul := mul_le_mul hsub_le hmul_sum (add_nonneg (norm_nonneg a) (norm_nonneg b))
      (by positivity)
    linarith [show (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) = ‖a‖ ^ 2 - ‖b‖ ^ 2 by ring]

private lemma littleGrothendieck_cKToHilbert_aux {𝕜 K H : Type*} [RCLike 𝕜]
    [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (T : C(K, 𝕜) →L[𝕜] H) {M : ℝ} (hM : 1 ≤ M)
    (hgram : ∀ (n : ℕ) (s : Finset K) (φ : s → C(K, 𝕜)) (g : Fin n → C(K, 𝕜)),
      (∀ c : s → 𝕜, (∀ k, ‖c k‖ ≤ 1) → ‖∑ k : s, c k • φ k‖ ≤ 1) →
      (∀ x : K, ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ 1) →
      RCLike.re (∑ k : s, ∑ l : s, ⟪T (φ k), T (φ l)⟫_𝕜 *
        (∑ i : Fin n, starRingEnd 𝕜 (g i k) * g i l)) ≤ M * ‖T‖ ^ 2) :
    IsAbsolutelyPSumming 2 T ∧ T.summingENorm 2 ≤ ENNReal.ofReal (M * ‖T‖) := by
  have hM0 : 0 ≤ M := by linarith
  have hle : T.summingENorm 2 ≤ ENNReal.ofReal (M * ‖T‖) := by
    rw [ContinuousLinearMap.summingENorm_le_ofReal_iff (mul_nonneg hM0 (norm_nonneg T))]
    intro n f
    set w := TauCeti.weakLpNorm (𝕜 := 𝕜) 2 f
    have hw_nn : 0 ≤ w := apply_nonneg _ f
    rcases hw_nn.eq_or_lt with hw0 | hw_pos
    · have hTf : WithLp.toLp 2 (fun i ↦ T (f i)) = 0 := by
        ext i
        simp [norm_le_zero_iff.1 ((TauCeti.norm_le_weakLpNorm 2 f i).trans hw0.symm.le)]
      simp [hTf, ← hw0]
    · -- Step 1: Normalize the family `f` to `g` with weak `ℓ²` norm at most `1`.
      set g : Fin n → C(K, 𝕜) := ((w⁻¹ : ℝ) : 𝕜) • f
      have hwg : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 g ≤ 1 := by
        rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hw_pos.le)]
        exact (inv_mul_cancel₀ hw_pos.ne').le
      have hf_eq : WithLp.toLp 2 (fun i ↦ T (f i)) =
          ((w : ℝ) : 𝕜) • WithLp.toLp 2 (fun i ↦ T (g i)) := by
        rw [← WithLp.toLp_smul]
        congr 1
        funext i
        simp only [g, Pi.smul_apply, map_smul, smul_smul, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hw_pos.ne', RCLike.ofReal_one, one_smul]
      suffices hunit : ‖WithLp.toLp 2 (fun i ↦ T (g i))‖ ≤ M * ‖T‖ by
        rw [hf_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hw_pos.le]
        exact (mul_le_mul_of_nonneg_left hunit hw_pos.le).trans_eq (by ring)
      -- Step 2: Approximate `g` by a continuous partition of unity and bound the Gram sum.
      have hsq : ‖WithLp.toLp 2 (fun i ↦ T (g i))‖ ^ 2 ≤ M * ‖T‖ ^ 2 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hg_pt (x : K) := ContinuousMap.sum_norm_apply_sq_le_one_of_weakLpNorm_two_le_one hwg x
        have hden : 0 < 3 * (n : ℝ) * ‖T‖ ^ 2 + 1 := by positivity
        set δ : ℝ := min 1 (ε / (3 * (n : ℝ) * ‖T‖ ^ 2 + 1))
        obtain ⟨s, ρ, hρ⟩ := ContinuousMap.exists_partitionOfUnity_norm_sum_smul_sub_le g
          (lt_min one_pos (div_pos hε hden))
        let φ : s → C(K, 𝕜) := fun k ↦ ⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩
        let g' : Fin n → C(K, 𝕜) := fun i ↦ ∑ k : s, g i k • φ k
        have hmat_bound := hgram n s φ g
          (fun c hc ↦ by simpa [φ] using ρ.norm_sum_smul_le_one (𝕜 := 𝕜) (c := c) hc) hg_pt
        have hsum_g' : ∑ i : Fin n, ‖T (g' i)‖ ^ 2 = RCLike.re (∑ k : s, ∑ l : s,
            ⟪T (φ k), T (φ l)⟫_𝕜 * (∑ i : Fin n, starRingEnd 𝕜 (g i k) * g i l)) := by
          have hterm (i : Fin n) : ((‖T (g' i)‖ ^ 2 : ℝ) : 𝕜) =
              ∑ k : s, ∑ l : s, ⟪T (φ k), T (φ l)⟫_𝕜 * (starRingEnd 𝕜 (g i k) * g i l) := by
            rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
            simp only [g', map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
              inner_smul_right]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
          have hK_eq : ((∑ i : Fin n, ‖T (g' i)‖ ^ 2 : ℝ) : 𝕜) = ∑ k : s, ∑ l : s,
              ⟪T (φ k), T (φ l)⟫_𝕜 * (∑ i : Fin n, starRingEnd 𝕜 (g i k) * g i l) := by
            rw [RCLike.ofReal_sum]
            simp_rw [hterm, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          rw [← hK_eq, RCLike.ofReal_re]
        -- Step 3: Control the approximation error in `∑ ‖T (g i)‖² - ∑ ‖T (g' i)‖²`.
        have hdiff_i (i : Fin n) : ‖T (g i)‖ ^ 2 - ‖T (g' i)‖ ^ 2 ≤ 3 * ‖T‖ ^ 2 * δ :=
          norm_sq_sub_le_three_mul (norm_nonneg T)
            ((T.le_opNorm (g i)).trans (mul_le_of_le_one_right (norm_nonneg T)
              ((TauCeti.norm_le_weakLpNorm 2 g i).trans hwg)))
            (lt_min one_pos (div_pos hε hden)).le (min_le_left _ _)
            (by
              rw [← map_sub]
              exact (T.le_opNorm _).trans <|
                mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le (hρ i)) (norm_nonneg T))
        have hδ_err : 3 * (n : ℝ) * ‖T‖ ^ 2 * δ ≤ ε :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans <| by
            rw [mul_div_assoc', div_le_iff₀ hden]
            nlinarith [hε]
        calc ‖WithLp.toLp 2 (fun i ↦ T (g i))‖ ^ 2 = ∑ i : Fin n, ‖T (g i)‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
          _ = ∑ i : Fin n, ‖T (g' i)‖ ^ 2 + ∑ i : Fin n, (‖T (g i)‖ ^ 2 - ‖T (g' i)‖ ^ 2) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ M * ‖T‖ ^ 2 + ∑ _i : Fin n, (3 * ‖T‖ ^ 2 * δ) :=
              add_le_add (hsum_g' ▸ hmat_bound) (Finset.sum_le_sum fun i _ ↦ hdiff_i i)
          _ = M * ‖T‖ ^ 2 + 3 * (n : ℝ) * ‖T‖ ^ 2 * δ := by
              simp [Finset.sum_const, nsmul_eq_mul]
              ring
          _ ≤ M * ‖T‖ ^ 2 + ε := by linarith
      have hsq2 : ‖WithLp.toLp 2 (fun i ↦ T (g i))‖ ^ 2 ≤ (M * ‖T‖) ^ 2 := by
        rw [mul_pow]
        exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg hM0 (norm_nonneg T)) two_ne_zero).1 hsq2
  exact ⟨(isAbsolutelyPSumming_iff_summingENorm_lt_top 2 T).2 (hle.trans_lt ENNReal.ofReal_lt_top),
    hle⟩

private lemma opNorm_gram_bound {𝕜 K H : Type*} [RCLike 𝕜] [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : C(K, 𝕜) →L[𝕜] H)
    {s : Finset K} {φ : s → C(K, 𝕜)}
    (hφ : ∀ c : s → 𝕜, (∀ k, ‖c k‖ ≤ 1) → ‖∑ k : s, c k • φ k‖ ≤ 1)
    {c d : s → 𝕜} (hc : ∀ k, ‖c k‖ ≤ 1) (hd : ∀ l, ‖d l‖ ≤ 1) :
    ‖∑ k : s, ∑ l : s, ⟪T (φ k), T (φ l)⟫_𝕜 * c k * d l‖ ≤ ‖T‖ ^ 2 := by
  have heq : ∑ k : s, ∑ l : s, ⟪T (φ k), T (φ l)⟫_𝕜 * c k * d l =
      ⟪T (∑ k : s, starRingEnd 𝕜 (c k) • φ k), T (∑ l : s, d l • φ l)⟫_𝕜 := by
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  calc ‖⟪T (∑ k : s, starRingEnd 𝕜 (c k) • φ k), T (∑ l : s, d l • φ l)⟫_𝕜‖
      ≤ ‖T (∑ k : s, starRingEnd 𝕜 (c k) • φ k)‖ * ‖T (∑ l : s, d l • φ l)‖ :=
        norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖∑ k : s, starRingEnd 𝕜 (c k) • φ k‖) * (‖T‖ * ‖∑ l : s, d l • φ l‖) :=
        mul_le_mul (T.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity)
    _ ≤ (‖T‖ * 1) * (‖T‖ * 1) := by
        gcongr
        · exact hφ (fun k ↦ starRingEnd 𝕜 (c k)) fun k ↦ by simpa [RCLike.norm_conj] using hc k
        · exact hφ d hd
    _ = ‖T‖ ^ 2 := by ring

/-- **Little Grothendieck inequality** over `ℝ`. -/
theorem littleGrothendieck_cKToHilbert_real_twoSumming {K H : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : C(K, ℝ) →L[ℝ] H) :
    IsAbsolutelyPSumming 2 T ∧ T.summingENorm 2 ≤ ENNReal.ofReal (krivineConstant * ‖T‖) := by
  refine littleGrothendieck_cKToHilbert_aux T one_lt_krivineConstant.le fun n s φ g hφ hg_pt ↦ ?_
  let u : s → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 fun i ↦ g i k
  have hu_norm (k : s) : ‖u k‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa [u] using hg_pt k.1
  have hu_inner (k l : s) : ⟪u k, u l⟫_ℝ = ∑ i : Fin n, g i k * g i l := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, dotProduct, mul_comm]
  have hbound := krivine_grothendieck_matrix_ineq (fun k l : s ↦ ⟪T (φ k), T (φ l)⟫_ℝ)
    (fun c d hc hd ↦ opNorm_gram_bound T hφ hc hd) hu_norm hu_norm
  simp only [RCLike.re_to_real, starRingEnd_apply, star_trivial, hu_inner] at hbound ⊢
  exact (le_abs_self _).trans hbound

/-- **Little Grothendieck inequality** over any `RCLike` field. -/
theorem littleGrothendieck_cKToHilbert_twoSumming {𝕜 K H : Type*} [RCLike 𝕜] [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : C(K, 𝕜) →L[𝕜] H) :
    IsAbsolutelyPSumming 2 T ∧ T.summingENorm 2 ≤ ENNReal.ofReal (2 * krivineConstant * ‖T‖) := by
  refine littleGrothendieck_cKToHilbert_aux T (by linarith [one_lt_krivineConstant])
    fun n s φ g hφ hg_pt ↦ ?_
  let u : s → EuclideanSpace 𝕜 (Fin n) := fun k ↦ WithLp.toLp 2 fun i ↦ g i k
  have hu_norm (k : s) : ‖u k‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa [u] using hg_pt k.1
  have hu_inner (k l : s) : ⟪u k, u l⟫_𝕜 = ∑ i : Fin n, starRingEnd 𝕜 (g i k) * g i l := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [u, RCLike.inner_apply]
      ring
  have hbound := krivine_grothendieck_matrix_ineq_rclike (fun k l : s ↦ ⟪T (φ k), T (φ l)⟫_𝕜)
    (fun c d hc hd ↦ opNorm_gram_bound T hφ hc hd) hu_norm hu_norm
  simp only [hu_inner] at hbound
  exact (RCLike.re_le_norm _).trans hbound

/-- Grothendieck's theorem for `C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ`. -/
theorem isAbsolutelyPSumming_cKToLpOne_two {𝕜 K α : Type*} [RCLike 𝕜] [TopologicalSpace K]
    [CompactSpace K] {m : MeasurableSpace α} {μ : Measure α} (T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ) :
    IsAbsolutelyPSumming 2 T ∧ T.summingENorm 2 ≤ ENNReal.ofReal (16 * ‖T‖) :=
  ⟨(isAbsolutelyPSumming_iff_summingENorm_lt_top 2 T).2
    (T.summingENorm_two_le_ofReal_sixteen_mul_norm.trans_lt ENNReal.ofReal_lt_top),
    T.summingENorm_two_le_ofReal_sixteen_mul_norm⟩

/-- Grothendieck's theorem for `Lp 𝕜 1 μ →L[𝕜] H`. -/
theorem isAbsolutelyPSumming_lpOneToHilbert_one {𝕜 α H : Type*} [RCLike 𝕜]
    {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (T : Lp 𝕜 1 μ →L[𝕜] H) :
    IsAbsolutelyPSumming 1 T ∧ T.summingENorm 1 ≤ ENNReal.ofReal (16 * ‖T‖) :=
  ⟨(isAbsolutelyPSumming_iff_summingENorm_lt_top 1 T).2
    (T.summingENorm_one_le_ofReal_sixteen_mul_norm.trans_lt ENNReal.ofReal_lt_top),
    T.summingENorm_one_le_ofReal_sixteen_mul_norm⟩

end GaussianL1AndLittleGrothendieck

/-! ### Non-Vacuity Witness -/

section LittleGrothendieckWitness

-- Non-vacuity witness: evaluation at `true` on `C(Bool, ℝ)` is nonzero and `2`-summing.
example :
    let T : C(Bool, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (true : Bool)
    T ≠ 0 ∧ IsAbsolutelyPSumming 2 T ∧
      T.summingENorm 2 ≤ ENNReal.ofReal (krivineConstant * ‖T‖) := by
  intro T
  refine ⟨fun h0 ↦ ?_, littleGrothendieck_cKToHilbert_real_twoSumming T⟩
  have h1 : T (ContinuousMap.const Bool (1 : ℝ)) = 1 := rfl
  rw [h0, zero_apply] at h1
  norm_num at h1

end LittleGrothendieckWitness

end PaperLib.Analysis.OperatorIdeal

end
