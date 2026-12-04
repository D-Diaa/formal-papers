/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsProductNorm
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Petersson, Bergman, and Arakelov Hodge Metric Comparison on Unitary Shimura Bundles

Develops the textbook comparison between the Petersson Hermitian metric, the Bergman curvature
metric, and the Arakelov Hodge degree functional on rank-`2` unitary Shimura vector bundles over
number fields, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Petersson–Bergman Metric Ratio and Pointwise Curvature Comparison on the Unitary Ball**:
   defines `peterssonBallWeight`, `bergmanBallPotential`, and `peterssonBergmanLogRatio` on the
   complex unit `d`-ball `𝔹^d`, proves exact identification on `𝔹¹` with `BergmanCauchyPair`
   (`bergmanDiscWeight`, `bergmanLogPotential`, `bergmanLogWeight`), links directly to
   `BorcherdsProductNorm` (`borcherdsPeterssonNorm`, `borcherdsLogPeterssonNorm`), proves
   two-point metric-ratio comparison, radial monotonicity, `U(d, 1)`-invariance, and tensor-weight
   additivity.
2. **Rank-`2` Adelic Hodge Degree, Metric-Ratio Slope Shifts, and Anisotropic Destabilization**:
   defines `rankTwistDegree`, `hodgeMetricDegree`, and `anisotropicHodgeDegree` on
   `Submodule K (Fin 2 → K)` using `AdelicBundle.adelicTwistDegree`, proves
   `Submodule.IsArakelovDegree`, exact slope semistability and maximal-slope formulas, exact
   Petersson-vs-Bergman slope duality and gap inequalities on `𝔹¹`, and an exact destabilization
   threshold for anisotropic curvature boosts along a Hodge line `L₀ < K²`.
3. **Polydisc Bergman–Cauchy Metric Envelopes**:
   connects `BergmanCauchyPair` (`polydiscRegularizedRate`, `polydiscShiftedRate`,
   `polydisc_bergman_cauchy_pair_le`) to radial Petersson-weight averages and logarithmic order
   rates.
4. **Concrete `0`-Binder Non-Vacuity Witnesses**:
   instantiates explicit Petersson–Bergman metric ratios at `z = ![1 / 2]` (`k = 4`), exact
   Petersson-vs-Bergman Arakelov slope gaps on `ℚ²`, anisotropic curvature destabilization along
   `ℚ ∙ ![1, 0]`, and explicit polydisc Bergman–Cauchy rate evaluation.

## Main definitions

* `peterssonBallWeight`: Petersson Hermitian metric factor `(1 - ‖z‖²)^{k / 2}` on `𝔹^d`.
* `bergmanBallPotential`: hyperbolic Bergman logarithmic potential `1 - log(1 - ‖z‖²)` on `𝔹^d`.
* `peterssonBergmanLogRatio`: logarithmic Petersson-to-Euclidean metric ratio
  `-(k / 2) log(1 - ‖z‖²)` on `𝔹^d`.
* `hodgeMetricDegree`: rank-`2` adelic Arakelov Hodge degree functional twisted by a Hermitian
  metric shift `c_met`.
* `anisotropicHodgeDegree`: rank-`2` adelic Hodge degree boosted anisotropically along a Hodge
  line `L₀ < K²` by a curvature weight `t_curv`.

## References

* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. **82**
  (1996), no. 1, 21–70.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–231.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Semin. Mat.
  Univ. Padova **119** (2008), 21–95.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Petersson metric, Bergman curvature, Arakelov degree, Hodge bundle, slope stability,
Harder-Narasimhan filtration, adelic vector bundle, unitary Shimura variety
-/

public noncomputable section

open Complex Finset Matrix Module NumberField Submodule
open PaperLib.SpecialDivisorGreen
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsProductNorm
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison

/-! ### 1. Petersson–Bergman Metric Ratio and Pointwise Curvature Comparison on `𝔹^d` -/

section PeterssonBergmanBallMetrics

/-- Petersson Hermitian metric weight `(1 - ∑_i ‖z_i‖²)^{k / 2}` for weight-`k` automorphic
sections on the complex unit `d`-ball `𝔹^d`. -/
@[expose]
def peterssonBallWeight {d : ℕ} (k : ℝ) (z : Fin d → ℂ) : ℝ :=
  ballBoundaryGap z ^ (k / 2)

/-- Hyperbolic Bergman logarithmic potential `1 - log(1 - ∑_i ‖z_i‖²)` on the complex unit `d`-ball
`𝔹^d`. -/
@[expose]
def bergmanBallPotential {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  1 - Real.log (ballBoundaryGap z)

/-- Logarithmic Petersson-to-Euclidean metric ratio `-(k / 2) log(1 - ∑_i ‖z_i‖²)` at weight `k`
on the complex unit `d`-ball `𝔹^d`. -/
@[expose]
def peterssonBergmanLogRatio {d : ℕ} (k : ℝ) (z : Fin d → ℂ) : ℝ :=
  -(k / 2) * Real.log (ballBoundaryGap z)

/-- Normalization at the ball origin `z = 0`: `peterssonBallWeight k 0 = 1`. -/
@[simp]
theorem peterssonBallWeight_zero {d : ℕ} (k : ℝ) :
    peterssonBallWeight k (0 : Fin d → ℂ) = 1 := by
  have hgap : ballBoundaryGap (0 : Fin d → ℂ) = 1 := by
    change 1 - ∑ i : Fin d, ‖(0 : Fin d → ℂ) i‖ ^ 2 = 1
    simp
  rw [peterssonBallWeight, hgap, Real.one_rpow]

/-- Normalization at the ball origin `z = 0`: `bergmanBallPotential 0 = 1`. -/
@[simp]
theorem bergmanBallPotential_zero {d : ℕ} :
    bergmanBallPotential (0 : Fin d → ℂ) = 1 := by
  have hgap : ballBoundaryGap (0 : Fin d → ℂ) = 1 := by
    change 1 - ∑ i : Fin d, ‖(0 : Fin d → ℂ) i‖ ^ 2 = 1
    simp
  rw [bergmanBallPotential, hgap, Real.log_one, sub_zero]

/-- Normalization at the ball origin `z = 0`: `peterssonBergmanLogRatio k 0 = 0`. -/
@[simp]
theorem peterssonBergmanLogRatio_zero {d : ℕ} (k : ℝ) :
    peterssonBergmanLogRatio k (0 : Fin d → ℂ) = 0 := by
  have hgap : ballBoundaryGap (0 : Fin d → ℂ) = 1 := by
    change 1 - ∑ i : Fin d, ‖(0 : Fin d → ℂ) i‖ ^ 2 = 1
    simp
  rw [peterssonBergmanLogRatio, hgap, Real.log_one, mul_zero]

/-- Weight-`0` vanishing of `peterssonBergmanLogRatio` and unit evaluation of
`peterssonBallWeight`. -/
@[simp]
theorem peterssonBallWeight_weight_zero {d : ℕ} (z : Fin d → ℂ) :
    peterssonBallWeight 0 z = 1 := by
  rw [peterssonBallWeight, zero_div, Real.rpow_zero]

/-- Weight-`0` vanishing of `peterssonBergmanLogRatio`. -/
@[simp]
theorem peterssonBergmanLogRatio_weight_zero {d : ℕ} (z : Fin d → ℂ) :
    peterssonBergmanLogRatio 0 z = 0 := by
  rw [peterssonBergmanLogRatio, zero_div, neg_zero, zero_mul]

/-- Exact linear identity linking the Petersson logarithmic ratio to the Bergman potential excess
`bergmanBallPotential z - 1`. -/
theorem peterssonBergmanLogRatio_eq_half_mul_potential_sub_one {d : ℕ} (k : ℝ)
    (z : Fin d → ℂ) :
    peterssonBergmanLogRatio k z = (k / 2) * (bergmanBallPotential z - 1) := by
  rw [peterssonBergmanLogRatio, bergmanBallPotential]
  ring

/-- **Positivity and Nonnegativity on the Open Unit `d`-Ball**: whenever `0 < ballBoundaryGap z`,
one has `ballBoundaryGap z ≤ 1`, `0 < peterssonBallWeight k z`, `1 ≤ bergmanBallPotential z`, and
for `0 ≤ k`, `peterssonBallWeight k z ≤ 1` and `0 ≤ peterssonBergmanLogRatio k z`. -/
theorem ball_petersson_bergman_pos_and_bounds {d : ℕ} (k : ℝ) {z : Fin d → ℂ}
    (hz : 0 < ballBoundaryGap z) :
    ballBoundaryGap z ≤ 1 ∧
      0 < peterssonBallWeight k z ∧
      1 ≤ bergmanBallPotential z ∧
      (0 ≤ k → peterssonBallWeight k z ≤ 1 ∧ 0 ≤ peterssonBergmanLogRatio k z) := by
  have hle1 : ballBoundaryGap z ≤ 1 := by
    have hsum_nn : 0 ≤ ∑ i : Fin d, ‖z i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖z i‖
    change 1 - ∑ i : Fin d, ‖z i‖ ^ 2 ≤ 1
    linarith
  have hlog_np : Real.log (ballBoundaryGap z) ≤ 0 := Real.log_nonpos hz.le hle1
  refine ⟨hle1, Real.rpow_pos_of_pos hz _, ?_, fun hk ↦ ⟨?_, ?_⟩⟩
  · rw [bergmanBallPotential]
    linarith
  · rw [peterssonBallWeight]
    exact Real.rpow_le_one hz.le hle1 (by positivity)
  · rw [peterssonBergmanLogRatio]
    nlinarith

/-- **Dimension-`1` Identification with `BergmanCauchyPair`**: on the unit disc `𝔹¹`
(`z : Fin 1 → ℂ`), `ballBoundaryGap`, `peterssonBallWeight`, and `bergmanBallPotential` coincide
identically with `bergmanDiscWeight ‖z 0‖`, `bergmanDiscWeight ‖z 0‖ ^ (k / 2)`, and
`bergmanLogPotential ‖z 0‖ = bergmanLogWeight ‖z 0‖`. -/
theorem unitaryOneBall_metric_identities (k : ℝ) (z : Fin 1 → ℂ) :
    ballBoundaryGap z = bergmanDiscWeight ‖z 0‖ ∧
      peterssonBallWeight k z = bergmanDiscWeight ‖z 0‖ ^ (k / 2) ∧
      bergmanBallPotential z = bergmanLogPotential ‖z 0‖ ∧
      bergmanBallPotential z = bergmanLogWeight ‖z 0‖ := by
  have hgap : ballBoundaryGap z = bergmanDiscWeight ‖z 0‖ := by
    change 1 - ∑ i : Fin 1, ‖z i‖ ^ 2 = 1 - ‖z 0‖ ^ 2
    simp
  refine ⟨hgap, ?_, ?_, ?_⟩
  · rw [peterssonBallWeight, hgap]
  · rw [bergmanBallPotential, hgap]
    rfl
  · rw [bergmanBallPotential, hgap, bergmanLogWeight_def]
    rfl

/-- **Exact Petersson–Bergman Logarithmic Comparison for Automorphic Sections**: on `𝔹^d`
(`0 < ballBoundaryGap z`), for any weight-`k` section `Ψ` nonvanishing at `ballLift z`:
1. `borcherdsPeterssonNorm k Ψ (ballLift z) = ‖Ψ (ballLift z)‖ * peterssonBallWeight k z`;
2. `borcherdsLogPeterssonNorm k Ψ (ballLift z) = -2 log ‖Ψ (ballLift z)‖ + 2 * logRatio`;
3. `log (‖Ψ (ballLift z)‖_Pet / ‖Ψ (ballLift z)‖) = -peterssonBergmanLogRatio k z
   = -(k / 2) * (bergmanBallPotential z - 1)`. -/
theorem borcherdsPeterssonNorm_bergman_log_comparison {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin d → ℂ} (hz : 0 < ballBoundaryGap z) (hΨ : Ψ (ballLift z) ≠ 0) :
    borcherdsPeterssonNorm k Ψ (ballLift z) = ‖Ψ (ballLift z)‖ * peterssonBallWeight k z ∧
      borcherdsLogPeterssonNorm k Ψ (ballLift z) =
        -2 * Real.log ‖Ψ (ballLift z)‖ + 2 * peterssonBergmanLogRatio k z ∧
      Real.log (borcherdsPeterssonNorm k Ψ (ballLift z) / ‖Ψ (ballLift z)‖) =
        -peterssonBergmanLogRatio k z := by
  have hneg : hermNormSq (ballLift z) < 0 := by
    have h := neg_hermNormSq_ballLift_eq_boundaryGap z
    linarith
  have hpet : borcherdsPeterssonNorm k Ψ (ballLift z) =
      ‖Ψ (ballLift z)‖ * peterssonBallWeight k z := by
    rw [borcherdsPeterssonNorm_ballLift, peterssonBallWeight]
  have hlog : borcherdsLogPeterssonNorm k Ψ (ballLift z) =
      -2 * Real.log ‖Ψ (ballLift z)‖ + 2 * peterssonBergmanLogRatio k z := by
    rw [borcherdsLogPeterssonNorm_eq_sub k Ψ hneg hΨ, neg_hermNormSq_ballLift_eq_boundaryGap,
      peterssonBergmanLogRatio]
    ring
  have hratio : Real.log (borcherdsPeterssonNorm k Ψ (ballLift z) / ‖Ψ (ballLift z)‖) =
      -peterssonBergmanLogRatio k z := by
    have hnorm_pos : 0 < ‖Ψ (ballLift z)‖ := norm_pos_iff.mpr hΨ
    rw [hpet, mul_div_cancel_left₀ _ hnorm_pos.ne', peterssonBallWeight, Real.log_rpow hz,
      peterssonBergmanLogRatio]
    ring
  exact ⟨hpet, hlog, hratio⟩

/-- **Two-Point Petersson–Bergman Metric-Ratio Comparison**: for any two points `z₁, z₂ ∈ 𝔹^d`
where `Ψ (ballLift zᵢ) ≠ 0`, the logarithmic Petersson norm ratio separates cleanly into the
Euclidean ratio plus `(k / 2) * (bergmanBallPotential z₂ - bergmanBallPotential z₁)`. -/
theorem borcherdsPeterssonNorm_two_point_ratio {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z₁ z₂ : Fin d → ℂ} (hz₁ : 0 < ballBoundaryGap z₁) (hz₂ : 0 < ballBoundaryGap z₂)
    (hΨ₁ : Ψ (ballLift z₁) ≠ 0) (hΨ₂ : Ψ (ballLift z₂) ≠ 0) :
    Real.log (borcherdsPeterssonNorm k Ψ (ballLift z₁) /
        borcherdsPeterssonNorm k Ψ (ballLift z₂)) =
      Real.log (‖Ψ (ballLift z₁)‖ / ‖Ψ (ballLift z₂)‖) +
        (k / 2) * (bergmanBallPotential z₂ - bergmanBallPotential z₁) := by
  have h1 := borcherdsPeterssonNorm_bergman_log_comparison k Ψ hz₁ hΨ₁
  have h2 := borcherdsPeterssonNorm_bergman_log_comparison k Ψ hz₂ hΨ₂
  have hw1 : 0 < peterssonBallWeight k z₁ := (ball_petersson_bergman_pos_and_bounds k hz₁).2.1
  have hw2 : 0 < peterssonBallWeight k z₂ := (ball_petersson_bergman_pos_and_bounds k hz₂).2.1
  have hn1 : 0 < ‖Ψ (ballLift z₁)‖ := norm_pos_iff.mpr hΨ₁
  have hn2 : 0 < ‖Ψ (ballLift z₂)‖ := norm_pos_iff.mpr hΨ₂
  have hpet1_pos : 0 < borcherdsPeterssonNorm k Ψ (ballLift z₁) := by
    rw [h1.1]; exact mul_pos hn1 hw1
  have hpet2_pos : 0 < borcherdsPeterssonNorm k Ψ (ballLift z₂) := by
    rw [h2.1]; exact mul_pos hn2 hw2
  have hlog_pet1 : Real.log (borcherdsPeterssonNorm k Ψ (ballLift z₁)) =
      Real.log ‖Ψ (ballLift z₁)‖ - peterssonBergmanLogRatio k z₁ := by
    have h := h1.2.2
    rw [Real.log_div hpet1_pos.ne' hn1.ne'] at h
    linarith
  have hlog_pet2 : Real.log (borcherdsPeterssonNorm k Ψ (ballLift z₂)) =
      Real.log ‖Ψ (ballLift z₂)‖ - peterssonBergmanLogRatio k z₂ := by
    have h := h2.2.2
    rw [Real.log_div hpet2_pos.ne' hn2.ne'] at h
    linarith
  rw [Real.log_div hpet1_pos.ne' hpet2_pos.ne', Real.log_div hn1.ne' hn2.ne',
    hlog_pet1, hlog_pet2, peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
    peterssonBergmanLogRatio_eq_half_mul_potential_sub_one]
  ring

/-- **Radial Monotonicity of Petersson Weight and Bergman Potential on `𝔹¹`**: as `‖z₁ 0‖ ≤ ‖z₂ 0‖`
moves toward the boundary of the unit disc (`‖z₂ 0‖ < 1`), the weight-`k` (`k ≥ 0`) Petersson
metric factor decreases monotonically while the Bergman potential and Petersson–Bergman log-ratio
increase monotonically. -/
theorem unitaryOneBall_radial_metric_mono {k : ℝ} (hk : 0 ≤ k) {z₁ z₂ : Fin 1 → ℂ}
    (h12 : ‖z₁ 0‖ ≤ ‖z₂ 0‖) (hz₂ : ‖z₂ 0‖ < 1) :
    peterssonBallWeight k z₂ ≤ peterssonBallWeight k z₁ ∧
      bergmanBallPotential z₁ ≤ bergmanBallPotential z₂ ∧
      peterssonBergmanLogRatio k z₁ ≤ peterssonBergmanLogRatio k z₂ := by
  have h1 := unitaryOneBall_metric_identities k z₁
  have h2 := unitaryOneBall_metric_identities k z₂
  have hg2_pos : 0 < ballBoundaryGap z₂ := by
    rw [h2.1]
    exact (bergmanDiscWeight_pos_and_potential_ge_one ‖z₂ 0‖ (norm_nonneg _) hz₂).1
  have hg_le : ballBoundaryGap z₂ ≤ ballBoundaryGap z₁ := by
    rw [h1.1, h2.1]
    change 1 - ‖z₂ 0‖ ^ 2 ≤ 1 - ‖z₁ 0‖ ^ 2
    nlinarith [norm_nonneg (z₁ 0), norm_nonneg (z₂ 0)]
  have hw_le : peterssonBallWeight k z₂ ≤ peterssonBallWeight k z₁ := by
    rw [peterssonBallWeight, peterssonBallWeight]
    exact Real.rpow_le_rpow hg2_pos.le hg_le (by positivity)
  have hlog_le : Real.log (ballBoundaryGap z₂) ≤ Real.log (ballBoundaryGap z₁) :=
    Real.log_le_log hg2_pos hg_le
  have hpot_le : bergmanBallPotential z₁ ≤ bergmanBallPotential z₂ := by
    rw [bergmanBallPotential, bergmanBallPotential]
    linarith
  have hrat_le : peterssonBergmanLogRatio k z₁ ≤ peterssonBergmanLogRatio k z₂ := by
    rw [peterssonBergmanLogRatio_eq_half_mul_potential_sub_one,
      peterssonBergmanLogRatio_eq_half_mul_potential_sub_one]
    nlinarith
  exact ⟨hw_le, hpot_le, hrat_le⟩

/-- **Tensor-Weight Additivity and `U(d, 1)`-Invariance of Petersson–Bergman Metric Ratios**:
weights add linearly in `peterssonBergmanLogRatio` and multiplicatively in `peterssonBallWeight`,
while `borcherdsPeterssonNorm` is strictly `U(d, 1)`-invariant under unitary transformations. -/
theorem petersson_weight_add_and_unitary_invariance {d : ℕ} (k₁ k₂ : ℝ)
    {z : Fin d → ℂ} (hz : 0 < ballBoundaryGap z)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (hinv : ‖Ψ (g *ᵥ ballLift z)‖ = ‖Ψ (ballLift z)‖) :
    peterssonBallWeight (k₁ + k₂) z = peterssonBallWeight k₁ z * peterssonBallWeight k₂ z ∧
      peterssonBergmanLogRatio (k₁ + k₂) z =
        peterssonBergmanLogRatio k₁ z + peterssonBergmanLogRatio k₂ z ∧
      borcherdsPeterssonNorm k₁ Ψ (g *ᵥ ballLift z) =
        ‖Ψ (ballLift z)‖ * peterssonBallWeight k₁ z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [peterssonBallWeight, peterssonBallWeight, peterssonBallWeight, add_div, Real.rpow_add hz]
  · rw [peterssonBergmanLogRatio, peterssonBergmanLogRatio, peterssonBergmanLogRatio]
    ring
  · rw [borcherdsPeterssonNorm_mulVec k₁ hg hinv, borcherdsPeterssonNorm_ballLift,
      peterssonBallWeight]

end PeterssonBergmanBallMetrics

/-! ### 2. Rank-`2` Adelic Hodge Degree, Metric-Ratio Slope Shifts, and Destabilization -/

section RankTwistDegreeHelpers

/-- Rank-twisted degree functional `d⟨c⟩(U) = d(U) + c * finrank K U`. -/
@[expose] def rankTwistDegree {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (d : Submodule K V → ℝ) (c : ℝ) (U : Submodule K V) : ℝ :=
  d U + c * (Module.finrank K U : ℝ)

/-- Definitional unfolding of `rankTwistDegree`. -/
@[scoped simp]
theorem rankTwistDegree_apply {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (d : Submodule K V → ℝ) (c : ℝ) (U : Submodule K V) :
    rankTwistDegree d c U = d U + c * (Module.finrank K U : ℝ) :=
  rfl

/-- Rank twisting shifts the Arakelov slope of every nonzero finite-dimensional submodule by `+ c`.
-/
theorem arakelovSlope_rankTwistDegree {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (d : Submodule K V → ℝ) (c : ℝ) {U : Submodule K V} (hU : U ≠ ⊥) :
    Submodule.arakelovSlope (rankTwistDegree d c) U = Submodule.arakelovSlope d U + c := by
  have hpos : (0 : ℝ) < (Module.finrank K U : ℝ) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
  rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, rankTwistDegree_apply, add_div,
    mul_div_cancel_right₀ c hpos.ne']

/-- On any finite-dimensional `K`-vector space, `rankTwistDegree d c` preserves
`Submodule.IsArakelovDegree`. -/
theorem isArakelovDegree_rankTwistDegree {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d] (c : ℝ) :
    Submodule.IsArakelovDegree (rankTwistDegree d c) where
  map_bot := by simp [rankTwistDegree, Submodule.IsArakelovDegree.map_bot (d := d)]
  supermodular U W := by
    have hsm := Submodule.IsArakelovDegree.supermodular (d := d) U W
    have hrk : (Module.finrank K (U ⊔ W : Submodule K V) : ℝ) +
        (Module.finrank K (U ⊓ W : Submodule K V) : ℝ) =
        (Module.finrank K U : ℝ) + (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
    have hcrk := congrArg (c * ·) hrk
    rw [mul_add, mul_add] at hcrk
    simp only [rankTwistDegree_apply]
    linarith
  finite_ge b := by
    refine (Submodule.IsArakelovDegree.finite_ge (d := d)
      (b - |c| * (Module.finrank K V : ℝ))).subset fun U hU ↦ ?_
    simp only [Set.mem_ofPred_eq, rankTwistDegree_apply] at hU ⊢
    have hrk_le : (Module.finrank K U : ℝ) ≤ (Module.finrank K V : ℝ) := by
      exact_mod_cast U.finrank_le
    linarith [(mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hrk_le (abs_nonneg c))]

/-- **Rank-Twisted Adelic Hodge Bundle Slope Evaluation**: for every `K`-linear frame
`g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)` and metric shift `c : ℝ`, the rank-twisted degree functional
`rankTwistDegree (Submodule.adelicTwistDegree g) c` satisfies `Submodule.IsArakelovDegree` with top
Arakelov slope equal to `c`. -/
theorem arakelovSlope_rankTwist_adelicTwistDegree_top {K : Type*} [Field K] [NumberField K]
    (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c : ℝ) :
    Submodule.IsArakelovDegree (rankTwistDegree (Submodule.adelicTwistDegree g) c) ∧
      Submodule.arakelovSlope (rankTwistDegree (Submodule.adelicTwistDegree g) c) ⊤ = c := by
  refine ⟨isArakelovDegree_rankTwistDegree c, ?_⟩
  rw [arakelovSlope_rankTwistDegree _ c (top_ne_bot : (⊤ : Submodule K (Fin 2 → K)) ≠ ⊥),
    Submodule.arakelovSlope_adelicTwistDegree_top, zero_add]

end RankTwistDegreeHelpers

section RankTwoHodgeSlopeComparison

variable {K : Type*} [Field K] [NumberField K]

/-- Rank-`2` adelic Arakelov Hodge degree functional on `Submodule K (Fin 2 → K)` associated to a
frame `g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)` and uniform Hermitian metric shift `c_met : ℝ`. -/
@[expose]
def hodgeMetricDegree (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c_met : ℝ)
    (U : Submodule K (Fin 2 → K)) : ℝ :=
  rankTwistDegree (Submodule.adelicTwistDegree g) c_met U

/-- Anisotropic rank-`2` adelic Hodge degree functional boosting a distinguished Hodge line
`L₀ : Submodule K (Fin 2 → K)` by curvature weight `t_curv : ℝ` relative to base metric shift
`c_met : ℝ`. -/
@[expose]
def anisotropicHodgeDegree (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (L₀ : Submodule K (Fin 2 → K)) (c_met t_curv : ℝ)
    (U : Submodule K (Fin 2 → K)) : ℝ :=
  Submodule.subspaceBoostDegree (hodgeMetricDegree g c_met) L₀ t_curv U

/-- Vanishing of `hodgeMetricDegree` on the zero subspace `⊥`. -/
@[simp]
theorem hodgeMetricDegree_bot (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c_met : ℝ) :
    hodgeMetricDegree g c_met ⊥ = 0 := by
  rw [hodgeMetricDegree, rankTwistDegree_apply, Submodule.adelicTwistDegree_bot]
  simp

/-- Top Arakelov degree of the rank-`2` Hodge bundle equals `2 * c_met`. -/
@[simp]
theorem hodgeMetricDegree_top (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c_met : ℝ) :
    hodgeMetricDegree g c_met ⊤ = 2 * c_met := by
  have hrk : Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [hodgeMetricDegree, rankTwistDegree_apply, Submodule.adelicTwistDegree_top, hrk]
  push_cast
  ring

/-- Every `hodgeMetricDegree g c_met` is a valid supermodular Northcott Arakelov degree functional
on `Fin 2 → K`. -/
theorem isArakelovDegree_hodgeMetricDegree (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c_met : ℝ) :
    Submodule.IsArakelovDegree (hodgeMetricDegree g c_met) :=
  (arakelovSlope_rankTwist_adelicTwistDegree_top g c_met).1

/-- Top Arakelov slope of `hodgeMetricDegree g c_met` equals `c_met`. -/
@[simp]
theorem arakelovSlope_hodgeMetricDegree_top (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c_met : ℝ) :
    Submodule.arakelovSlope (hodgeMetricDegree g c_met) ⊤ = c_met :=
  (arakelovSlope_rankTwist_adelicTwistDegree_top g c_met).2

/-- **Semistability and Maximal Slope of Uniformly Metrized Rank-`2` Hodge Bundles**:
for every `K`-frame `g` and uniform metric shift `c_met`, the ambient rank-`2` bundle `⊤` is
slope-semistable with `μ(⊤) = μ_max(⊤) = c_met`. -/
theorem isSlopeSemistable_hodgeMetricDegree_top (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c_met : ℝ) :
    Submodule.IsSlopeSemistable (hodgeMetricDegree g c_met) ⊤ ∧
      Submodule.maximalArakelovSlope (hodgeMetricDegree g c_met) ⊤ = c_met := by
  have : Submodule.IsArakelovDegree (hodgeMetricDegree g c_met) :=
    isArakelovDegree_hodgeMetricDegree g c_met
  have hss : Submodule.IsSlopeSemistable (hodgeMetricDegree g c_met) ⊤ := by
    rw [Submodule.isSlopeSemistable_iff]
    refine ⟨top_ne_bot, fun U hU _ ↦ ?_⟩
    rw [arakelovSlope_hodgeMetricDegree_top]
    have htw : Submodule.arakelovSlope (hodgeMetricDegree g c_met) U =
        Submodule.arakelovSlope (Submodule.adelicTwistDegree g) U + c_met :=
      arakelovSlope_rankTwistDegree (Submodule.adelicTwistDegree g) c_met hU
    rw [htw]
    have hnp : Submodule.arakelovSlope (Submodule.adelicTwistDegree g) U ≤ 0 := by
      rw [Submodule.arakelovSlope_def]
      exact div_nonpos_of_nonpos_of_nonneg (Submodule.adelicTwistDegree_nonpos g U)
        (Nat.cast_nonneg _)
    linarith
  have hmax : Submodule.maximalArakelovSlope (hodgeMetricDegree g c_met) ⊤ = c_met := by
    have h := (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
      (d := hodgeMetricDegree g c_met) (top_ne_bot : (⊤ : Submodule K (Fin 2 → K)) ≠ ⊥)).mp hss
    rwa [arakelovSlope_hodgeMetricDegree_top] at h
  exact ⟨hss, hmax⟩

/-- **Exact Metric-Ratio Slope Comparison Theorem on Rank-`2` Hodge Bundles**:
comparing two Hermitian metrics with uniform metric-twist parameters `c₁, c₂ : ℝ` on the same
rank-`2` frame `g`:
1. On every submodule `U`, degrees differ by `(c₂ - c₁) * finrank K U`;
2. On every nonzero submodule `U ≠ ⊥`, Arakelov slopes shift rigidly by `c₂ - c₁`;
3. Maximal slopes on `⊤` satisfy `μ_max(c₂) - μ_max(c₁) = c₂ - c₁`;
4. Whenever `c₁ ≤ c₂`, both degree and slope are monotone across all submodules `U`. -/
theorem hodgeMetricDegree_slope_comparison (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (c₁ c₂ : ℝ) :
    (∀ U : Submodule K (Fin 2 → K),
      hodgeMetricDegree g c₂ U - hodgeMetricDegree g c₁ U =
        (c₂ - c₁) * (Module.finrank K U : ℝ)) ∧
    (∀ U : Submodule K (Fin 2 → K), U ≠ ⊥ →
      Submodule.arakelovSlope (hodgeMetricDegree g c₂) U -
        Submodule.arakelovSlope (hodgeMetricDegree g c₁) U = c₂ - c₁) ∧
    (Submodule.maximalArakelovSlope (hodgeMetricDegree g c₂) ⊤ -
        Submodule.maximalArakelovSlope (hodgeMetricDegree g c₁) ⊤ = c₂ - c₁) ∧
    (c₁ ≤ c₂ → ∀ U : Submodule K (Fin 2 → K),
      hodgeMetricDegree g c₁ U ≤ hodgeMetricDegree g c₂ U ∧
        Submodule.arakelovSlope (hodgeMetricDegree g c₁) U ≤
          Submodule.arakelovSlope (hodgeMetricDegree g c₂) U) := by
  have hdeg : ∀ U : Submodule K (Fin 2 → K),
      hodgeMetricDegree g c₂ U - hodgeMetricDegree g c₁ U =
        (c₂ - c₁) * (Module.finrank K U : ℝ) := fun U ↦ by
    rw [hodgeMetricDegree, hodgeMetricDegree, rankTwistDegree_apply, rankTwistDegree_apply]
    ring
  have hslope : ∀ U : Submodule K (Fin 2 → K), U ≠ ⊥ →
      Submodule.arakelovSlope (hodgeMetricDegree g c₂) U -
        Submodule.arakelovSlope (hodgeMetricDegree g c₁) U = c₂ - c₁ := fun U hU ↦ by
    have h1 := arakelovSlope_rankTwistDegree (Submodule.adelicTwistDegree g) c₁ hU
    have h2 := arakelovSlope_rankTwistDegree (Submodule.adelicTwistDegree g) c₂ hU
    change Submodule.arakelovSlope (rankTwistDegree (Submodule.adelicTwistDegree g) c₂) U -
      Submodule.arakelovSlope (rankTwistDegree (Submodule.adelicTwistDegree g) c₁) U = c₂ - c₁
    rw [h1, h2]
    ring
  have hmax : Submodule.maximalArakelovSlope (hodgeMetricDegree g c₂) ⊤ -
      Submodule.maximalArakelovSlope (hodgeMetricDegree g c₁) ⊤ = c₂ - c₁ := by
    rw [(isSlopeSemistable_hodgeMetricDegree_top g c₂).2,
      (isSlopeSemistable_hodgeMetricDegree_top g c₁).2]
  refine ⟨hdeg, hslope, hmax, fun h12 U ↦ ⟨?_, ?_⟩⟩
  · have := hdeg U
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank K U)]
  · by_cases hU : U = ⊥
    · subst hU
      simp [Submodule.arakelovSlope_bot]
    · have := hslope U hU
      linarith

/-- **Petersson vs. Bergman Arakelov Hodge Slope Inequality on `𝔹¹`**:
for a point `z : Fin 1 → ℂ` in the open unit disc (`‖z 0‖ < 1`), weight `k ≥ 0`, and base slope
`c₀ : ℝ`, set the Petersson-weighted slope `c_Pet = c₀ + (k / 2) log(bergmanDiscWeight ‖z 0‖)` and
the Bergman-potential-weighted slope `c_Berg = c₀ + (k / 2) (bergmanLogPotential ‖z 0‖ - 1)`. Then:
1. Exact duality `c_Pet + c_Berg = 2 * c₀`;
2. Slope ordering `μ(c_Pet, U) ≤ μ(c₀, U) ≤ μ(c_Berg, U)` for every submodule `U ≤ K²`;
3. Exact slope gap `μ(c_Berg, U) - μ(c_Pet, U) = 2 * peterssonBergmanLogRatio k z =
   k * (bergmanLogPotential ‖z 0‖ - 1) ≥ 0` on every nonzero submodule `U ≠ ⊥`. -/
theorem petersson_vs_bergman_hodge_slope_ineq (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    {k : ℝ} (hk : 0 ≤ k) (c₀ : ℝ) {z : Fin 1 → ℂ} (hz : ‖z 0‖ < 1) :
    let c_Pet : ℝ := c₀ + (k / 2) * Real.log (bergmanDiscWeight ‖z 0‖)
    let c_Berg : ℝ := c₀ + (k / 2) * (bergmanLogPotential ‖z 0‖ - 1)
    c_Pet + c_Berg = 2 * c₀ ∧
      (∀ U : Submodule K (Fin 2 → K),
        Submodule.arakelovSlope (hodgeMetricDegree g c_Pet) U ≤
          Submodule.arakelovSlope (hodgeMetricDegree g c₀) U ∧
        Submodule.arakelovSlope (hodgeMetricDegree g c₀) U ≤
          Submodule.arakelovSlope (hodgeMetricDegree g c_Berg) U) ∧
      (∀ U : Submodule K (Fin 2 → K), U ≠ ⊥ →
        Submodule.arakelovSlope (hodgeMetricDegree g c_Berg) U -
          Submodule.arakelovSlope (hodgeMetricDegree g c_Pet) U =
            2 * peterssonBergmanLogRatio k z) ∧
      0 ≤ 2 * peterssonBergmanLogRatio k z := by
  dsimp only
  set c_Pet : ℝ := c₀ + (k / 2) * Real.log (bergmanDiscWeight ‖z 0‖)
  set c_Berg : ℝ := c₀ + (k / 2) * (bergmanLogPotential ‖z 0‖ - 1)
  have hid := unitaryOneBall_metric_identities k z
  have hpot_sub : bergmanLogPotential ‖z 0‖ - 1 = -Real.log (bergmanDiscWeight ‖z 0‖) := by
    rw [← hid.2.2.1, bergmanBallPotential, hid.1]
    ring
  have hdual : c_Pet + c_Berg = 2 * c₀ := by
    dsimp only [c_Pet, c_Berg]
    rw [hpot_sub]
    ring
  have hgap_pos : 0 < ballBoundaryGap z := by
    rw [hid.1]
    exact (bergmanDiscWeight_pos_and_potential_ge_one ‖z 0‖ (norm_nonneg _) hz).1
  have hrat_nn : 0 ≤ peterssonBergmanLogRatio k z :=
    ((ball_petersson_bergman_pos_and_bounds k hgap_pos).2.2.2 hk).2
  have hdiff_eq : c_Berg - c_Pet = 2 * peterssonBergmanLogRatio k z := by
    dsimp only [c_Pet, c_Berg]
    rw [hpot_sub, ← hid.1, peterssonBergmanLogRatio]
    ring
  have hle1 : c_Pet ≤ c₀ := by linarith
  have hle2 : c₀ ≤ c_Berg := by linarith
  have hcmp1 := (hodgeMetricDegree_slope_comparison g c_Pet c₀).2.2.2 hle1
  have hcmp2 := (hodgeMetricDegree_slope_comparison g c₀ c_Berg).2.2.2 hle2
  have hcmp_gap := (hodgeMetricDegree_slope_comparison g c_Pet c_Berg).2.1
  refine ⟨hdual, fun U ↦ ⟨(hcmp1 U).2, (hcmp2 U).2⟩, fun U hU ↦ ?_, by linarith⟩
  rw [hcmp_gap U hU, hdiff_eq]

/-- **Anisotropic Curvature-Boost Arakelov Degree, Slope Formula, and Destabilization Threshold**:
boosting `hodgeMetricDegree g c_met` along a `1`-dimensional Hodge subline `L₀ < K²` by a
nonnegative curvature excess `0 ≤ t_curv`:
1. Preserves `Submodule.IsArakelovDegree`;
2. Evaluates `μ(⊤) = c_met + t_curv / 2` and `μ(L₀) = μ_adelic(L₀) + c_met + t_curv`;
3. Strictly destabilizes the ambient rank-`2` bundle (`¬ IsSlopeSemistable ... ⊤`) whenever the
   curvature excess satisfies `t_curv > -2 * μ_adelic(L₀)`. -/
theorem anisotropicHodgeDegree_slope_and_destabilization
    (g : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) {L₀ : Submodule K (Fin 2 → K)}
    (hL₀ : Module.finrank K L₀ = 1) (c_met : ℝ) {t_curv : ℝ} (ht : 0 ≤ t_curv) :
    Submodule.IsArakelovDegree (anisotropicHodgeDegree g L₀ c_met t_curv) ∧
      Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ c_met t_curv) ⊤ =
        c_met + t_curv / 2 ∧
      Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ c_met t_curv) L₀ =
        Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv ∧
      (-2 * Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ < t_curv →
        ¬ Submodule.IsSlopeSemistable (anisotropicHodgeDegree g L₀ c_met t_curv) ⊤) := by
  have : Submodule.IsArakelovDegree (hodgeMetricDegree g c_met) :=
    isArakelovDegree_hodgeMetricDegree g c_met
  have hdeg_inst : Submodule.IsArakelovDegree (anisotropicHodgeDegree g L₀ c_met t_curv) :=
    Submodule.isArakelovDegree_subspaceBoostDegree (d := hodgeMetricDegree g c_met) L₀ ht
  have hL₀_ne : L₀ ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have hrk_top : Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hslope_top : Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ c_met t_curv) ⊤ =
      c_met + t_curv / 2 := by
    rw [Submodule.arakelovSlope_def, anisotropicHodgeDegree, Submodule.subspaceBoostDegree_def,
      top_inf_eq, hodgeMetricDegree_top, hL₀, hrk_top]
    push_cast
    ring
  have hslope_L0 : Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ c_met t_curv) L₀ =
      Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ + c_met + t_curv := by
    rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, anisotropicHodgeDegree,
      Submodule.subspaceBoostDegree_def, inf_idem, hodgeMetricDegree, rankTwistDegree_apply, hL₀]
    push_cast
    ring
  refine ⟨hdeg_inst, hslope_top, hslope_L0, fun hthresh hss ↦ ?_⟩
  have hle := (Submodule.isSlopeSemistable_iff.mp hss).2 L₀ hL₀_ne le_top
  rw [hslope_L0, hslope_top] at hle
  linarith

end RankTwoHodgeSlopeComparison

/-! ### 3. Polydisc Bergman–Cauchy Metric Envelopes -/

section PolydiscAndJetFiltrationComparison

/-- **Polydisc Bergman–Cauchy Curvature-Ratio Envelope**: across any nonempty finite index set
`Φ` (`R_ten ≤ K_ord`, `1 ≤ R_ten`, `1 ≤ ν σ`, `rad σ ∈ [0, 1)`), connects `BergmanCauchyPair`
(`polydiscRegularizedRate`, `polydiscShiftedRate`, `polydisc_bergman_cauchy_pair_le`) to the
average radial Petersson-weight square root `|Φ|⁻¹ ∑_σ (K_ord / R_ten) √(bergmanDiscWeight (rad σ))`
and the logarithmic order rate `(1 + log K_ord) / R_ten`. -/
theorem polydisc_bergman_curvature_metric_envelope {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    (ν : ι → ℕ) (hν : ∀ σ ∈ Φ, 1 ≤ ν σ)
    (rad : ι → ℝ) (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1) :
    let R_c := polydiscRegularizedRate Φ R_ten K_ord ν rad
    let B_s := polydiscShiftedRate Φ R_ten K_ord ν rad
    (1 : ℝ) / (R_ten : ℝ) ≤ R_c ∧
      R_c ≤ Real.sqrt (R_c * B_s) ∧
      Real.sqrt (R_c * B_s) ≤ B_s ∧
      (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) *
          Real.sqrt (bergmanDiscWeight (rad σ)) ≤ Real.sqrt (R_c * B_s) ∧
      (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤ 2 * R_c + 2 * Real.sqrt (R_c * B_s) := by
  dsimp only
  set R_c := polydiscRegularizedRate Φ R_ten K_ord ν rad
  set B_s := polydiscShiftedRate Φ R_ten K_ord ν rad
  have hrb := polydisc_bergman_cauchy_rate_bounds Φ hΦ hR hRK ν hν rad hrad
  have hpair := polydisc_bergman_cauchy_pair_le Φ hΦ hR hRK ν hν rad hrad
  have hRc_nn : 0 ≤ R_c := (by positivity : (0 : ℝ) ≤ 1 / (R_ten : ℝ)).trans hrb.1
  have hBs_nn : 0 ≤ B_s := hRc_nn.trans hrb.2.1
  have hRc_le_gm : R_c ≤ Real.sqrt (R_c * B_s) := by
    calc R_c = Real.sqrt (R_c * R_c) := (Real.sqrt_mul_self hRc_nn).symm
      _ ≤ Real.sqrt (R_c * B_s) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrb.2.1 hRc_nn)
  have hgm_le_Bs : Real.sqrt (R_c * B_s) ≤ B_s := by
    calc Real.sqrt (R_c * B_s) ≤ Real.sqrt (B_s * B_s) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrb.2.1 hBs_nn)
      _ = B_s := Real.sqrt_mul_self hBs_nn
  exact ⟨hrb.1, hRc_le_gm, hgm_le_Bs, hpair, hrb.2.2⟩

end PolydiscAndJetFiltrationComparison

/-! ### 4. Concrete `0`-Binder Non-Vacuity Witnesses -/

section NonVacuity

private lemma rat_vec_e0_ne_zero : ![(1 : ℚ), 0] ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

private lemma rat_finrank_span_e0 :
    Module.finrank ℚ (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_span_singleton rat_vec_e0_ne_zero

/-- Witness 1 (`0`-binder): on `𝔹¹` at `z = ![1 / 2]` and weight `k = 4`, verifies closed
Petersson–Bergman metric evaluations (`(3 / 4)^2`, `1 - log(3 / 4)`, `-2 log(3 / 4) > 0`), and on
`ℚ²` (`g = .refl ℚ (Fin 2 → ℚ)`) verifies the strict Petersson-vs-Bergman Hodge slope ordering
`μ(c_Pet, ⊤) < μ(0, ⊤) < μ(c_Berg, ⊤)` with exact slope gap `-4 * log(3 / 4)`. -/
private example :
    let z : Fin 1 → ℂ := ![(1 / 2 : ℂ)]
    let g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := LinearEquiv.refl ℚ (Fin 2 → ℚ)
    let c_Pet : ℝ := 2 * Real.log (bergmanDiscWeight (1 / 2 : ℝ))
    let c_Berg : ℝ := 2 * (bergmanLogPotential (1 / 2 : ℝ) - 1)
    peterssonBallWeight 4 z = (3 / 4 : ℝ) ^ (2 : ℝ) ∧
      bergmanBallPotential z = 1 - Real.log (3 / 4 : ℝ) ∧
      peterssonBergmanLogRatio 4 z = -2 * Real.log (3 / 4 : ℝ) ∧
      0 < peterssonBergmanLogRatio 4 z ∧
      Submodule.IsSlopeSemistable (hodgeMetricDegree g c_Pet) ⊤ ∧
      Submodule.arakelovSlope (hodgeMetricDegree g c_Berg) ⊤ -
        Submodule.arakelovSlope (hodgeMetricDegree g c_Pet) ⊤ =
          -4 * Real.log (3 / 4 : ℝ) := by
  dsimp only
  set z : Fin 1 → ℂ := ![(1 / 2 : ℂ)]
  set g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := LinearEquiv.refl ℚ (Fin 2 → ℚ)
  have hz_norm : ‖z 0‖ = (1 / 2 : ℝ) := by simp [z]
  have hz_lt : ‖z 0‖ < 1 := by rw [hz_norm]; norm_num
  have hid := unitaryOneBall_metric_identities 4 z
  have hdisc : bergmanDiscWeight (1 / 2 : ℝ) = 3 / 4 := by
    change (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4
    norm_num
  have hgap : ballBoundaryGap z = 3 / 4 := by rw [hid.1, hz_norm, hdisc]
  have hw : peterssonBallWeight 4 z = (3 / 4 : ℝ) ^ (2 : ℝ) := by
    rw [peterssonBallWeight, hgap]
    norm_num
  have hpot : bergmanBallPotential z = 1 - Real.log (3 / 4 : ℝ) := by
    rw [bergmanBallPotential, hgap]
  have hrat : peterssonBergmanLogRatio 4 z = -2 * Real.log (3 / 4 : ℝ) := by
    rw [peterssonBergmanLogRatio, hgap]
    norm_num
  have hlog_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hrat_pos : 0 < peterssonBergmanLogRatio 4 z := by linarith
  have hineq := petersson_vs_bergman_hodge_slope_ineq g (k := 4) (by norm_num) 0 hz_lt
  have hss := (isSlopeSemistable_hodgeMetricDegree_top g
    (2 * Real.log (bergmanDiscWeight (1 / 2 : ℝ)))).1
  have hgap_slope := hineq.2.2.1 ⊤ top_ne_bot
  simp only [hz_norm, zero_add, show (4 : ℝ) / 2 = 2 by norm_num] at hgap_slope
  rw [hrat] at hgap_slope
  exact ⟨hw, hpot, hrat, hrat_pos, hss, by linarith⟩

/-- Witness 2 (`0`-binder): on `ℚ²` with `L₀ = ℚ ∙ ![1, 0]`, `c_met = 2`, and curvature boost
`t_curv = 1`, proves `anisotropicHodgeDegree` satisfies `IsArakelovDegree`, has top slope `5 / 2`,
subline slope `3 > 5 / 2`, and is strictly slope-unstable, while evaluating the `Fin 2` polydisc
Bergman–Cauchy rate `11 / 4`. -/
private example :
    let g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := LinearEquiv.refl ℚ (Fin 2 → ℚ)
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let R_c := polydiscRegularizedRate (Finset.univ : Finset (Fin 2)) 2 4
      (fun i ↦ i.val + 1) (Function.const (Fin 2) 0)
    Submodule.IsArakelovDegree (anisotropicHodgeDegree g L₀ 2 1) ∧
      Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ 2 1) ⊤ = 5 / 2 ∧
      Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ 2 1) L₀ = 3 ∧
      ¬ Submodule.IsSlopeSemistable (anisotropicHodgeDegree g L₀ 2 1) ⊤ ∧
      R_c = 11 / 4 := by
  dsimp only
  set g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := LinearEquiv.refl ℚ (Fin 2 → ℚ)
  set L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  have hdeg_L0 : Submodule.adelicTwistDegree g L₀ = 0 := by
    have heq : ![(1 : ℚ), 0] =
        (fun o : Option (Fin 1) ↦ o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) ∘ finSuccEquiv 1 := by
      ext i
      fin_cases i <;> rfl
    have hmul : TauCeti.arakelovMulHeight
        (fun o : Option (Fin 1) ↦ o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) = 1 := by
      rw [← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero]
    rw [Submodule.adelicTwistDegree_def,
      show L₀.map g.toLinearMap = L₀ from Submodule.map_id _,
      Submodule.relativeSubspaceArakelovLogHeight_span_singleton, heq,
      TauCeti.arakelovLogHeight_comp_equiv, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
      hmul, Real.log_one, neg_zero]
  have hslope_L0_zero : Submodule.arakelovSlope (Submodule.adelicTwistDegree g) L₀ = 0 := by
    rw [Submodule.arakelovSlope_def, hdeg_L0, zero_div]
  have haniso := anisotropicHodgeDegree_slope_and_destabilization g rat_finrank_span_e0 2
    (t_curv := 1) zero_le_one
  have htop_val : Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ 2 1) ⊤ = 5 / 2 := by
    linarith [haniso.2.1]
  have hL0_val : Submodule.arakelovSlope (anisotropicHodgeDegree g L₀ 2 1) L₀ = 3 := by
    have h := haniso.2.2.1
    rw [hslope_L0_zero] at h
    linarith
  have hunstab : ¬ Submodule.IsSlopeSemistable (anisotropicHodgeDegree g L₀ 2 1) ⊤ :=
    haniso.2.2.2 (by rw [hslope_L0_zero]; norm_num)
  have hRc : polydiscRegularizedRate (Finset.univ : Finset (Fin 2)) 2 4
      (fun i ↦ i.val + 1) (Function.const (Fin 2) 0) = 11 / 4 :=
    polydisc_rates_ground_fin2_zero_and_fin3_half.1
  exact ⟨haniso.1, htop_val, hL0_val, hunstab, hRc⟩

end NonVacuity

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison
