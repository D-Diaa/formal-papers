/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.RamanujanTailBound
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BergmanReproducingKernel
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsProductNorm
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EisensteinStirlingMatch
import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem

/-!
# Archimedean Cauchy–Bruinier Operator-Norm Bounds for CM-Point Jet Evaluation

Develops the archimedean operator-norm upper bounds for CM-point jet evaluation maps from the
Petersson/Hodge metric on unitary ball sections to the Serre–Tate polydisc CM-jet metric, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stirling–Chowla–Selberg–Bruinier Log-Norm Decomposition and Siegel-Weight Cancellation**:
   defines the unnormalized archimedean CM-jet log-norm main term
   `archJetLogNormMain = log(K!) - K log R - K L_CS(D) - K * avg log((ν/R) √D / (2π))` and the
   Cauchy–Bergman augmented upper profile `archJetLogNormUpper`. Proves exact cancellation of both
   the Siegel weight `log R` and the transcendental period ratio `log(√D / (2π))`
   (`archJetLogNormMain_siegel_cancel`), exact independence of `archJetLogNormMain` from `R ≥ 1`
   (`archJetLogNormMain_indep_tensorRank`), exact decomposition into `stirlingNormFunctional` (and
   Bruinier's regularized Green constant `bruinierRegConst`) plus `stirlingFactorialDefect`, and
   antitonicity in positive jet cutoffs.
2. **Positivity, Sharp Unit-Constant Dominance, and Cauchy–Bergman Polydisc Bounds**:
   bridges `CauchyDerivativeBound` (`cauchyTaylorRemainder`, `bergmanCurvatureScale`) identically
   with `BergmanCauchyPair` (`polydiscRegularizedRate`, `polydiscShiftedRate`), proves the sharp
   unit-constant Stirling–Cauchy–Bergman dominance
   `0 < R⁻¹ ≤ tensorStirlingDefect ≤ (1 + log K) / R ≤ cauchyTaylorRemainder ≤`
   `bergmanCurvatureScale` (`tensorStirlingDefect_pos_and_le_cauchyRemainder`), deduces the
   unconditional sandwich
   `stirlingNormFunctional + R⁻¹ ≤ normMain ≤ stirlingNormFunctional + cauchyTaylorRemainder`
   (`normMain_stirling_cauchy_sharp_sandwich`), and synthesizes the polydisc Bergman–Cauchy rate
   and geometric-mean inequalities alongside `HarmonicStirlingRem.harmonic_defect_bounds`.
3. **Unitary Ball Petersson/Bergman Reproducing-Kernel & Serre–Tate CM-Jet Operator Norms**:
   defines the archimedean bound `cmJetArchOpNormBound`, proves its exact geometric-mean product
   expansion over `cmSet ιK`, identifies `UnitaryPEL.Uniformisation.BallModel.positiveBall`
   under the standard signature-`(1, d)` chart with `UnitaryBallPolydisc.InUnitBall`
   (`mem_positiveBall_iff_inUnitBall`), constructs the finite-dimensional orthonormal weighted
   Bergman Hilbert space `OrthonormalBergmanJetSpace d K` together with genuine
   `ContinuousLinearMap` point-evaluation (`orthonormalBergmanPointEvalOp`), origin
   partial-derivative (`bergmanOriginDerivOp`), and CM-period-scaled Serre–Tate differential
   (`cmSerreTateDerivOp`) operators, proves their exact operator norms and Stirling–Cauchy–Bergman
   upper bounds directly from `BergmanReproducingKernel` with zero assumed norm inequalities, and
   provides the general operator-norm transfer corollary
   `unitaryBall_petersson_jetEval_opNorm_bound` discharged by those unconditional bounds.
4. **CM-Orbit Invariance, Tensor Scaling, and Eisenstein–Stirling Matching**:
   proves left-translation invariance of all archimedean jet functionals across
   `cmInflatedSubgroup ιK`, unifies `EisensteinStirlingMatch`
   (`abs_normRepCycleSum_div_sub_stirling_le`) with `normMain_stirling_cauchy_sharp_sandwich` into
   a single Bergman–Cauchy geometric-mean error bound comparing `normRepCycleSum / R` directly with
   `normMain`, and proves joint tensor-power scaling convergence.

## Main definitions

* `archJetLogNormMain`: unnormalized Stirling–Chowla–Selberg archimedean log-norm main term.
* `archJetLogNormUpper`: normalized archimedean log-norm upper bound including the explicit
  Cauchy–Bergman remainder.
* `cmJetArchOpNormBound`: archimedean operator-norm upper bound `exp(archJetLogNormUpper)` for
  CM-point jet evaluation maps.
* `ballBaseFinEquiv`, `stdBallChartEquiv`, `stdBallHermMatrix`: standard signature-`(1, d)` chart
  identifying `UnitaryPEL.Uniformisation.BallModel.positiveBall` with `InUnitBall`.
* `OrthonormalBergmanJetSpace`, `bergmanSectionCoeff`, `orthonormalBergmanPointEvalOp`,
  `bergmanOriginDerivOp`, `cmPeriodScale`, `cmSerreTateDerivOp`: orthonormal weighted Bergman
  Hilbert space and genuine bounded linear evaluation and Serre–Tate CM-derivative operators.

## Main results

* `archJetLogNormMain_div_eq_normMain`, `archJetLogNormMain_siegel_cancel`,
  `archJetLogNormMain_indep_tensorRank`, `archJetLogNormMain_eq_stirling_bruinier_add_defect`,
  `archJetLogNormMain_anti_cutoff`.
* `cauchyTaylorRemainder_eq_polydiscRegularizedRate`,
  `bergmanCurvatureScale_eq_polydiscShiftedRate`,
  `tensorStirlingDefect_pos_and_le_cauchyRemainder`,
  `normMain_stirling_cauchy_sharp_sandwich`, `bergmanCauchy_rate_and_geomMean_dominance`.
* `cmJetArchOpNormBound_pow_eq_geomMean_prod`, `unitaryOneBall_petersson_bergman_eq`,
  `mem_positiveBall_iff_inUnitBall`, `peterssonNormSq_bergmanSectionCoeff`,
  `norm_orthonormalBergmanPointEvalOp_eq`,
  `norm_orthonormalBergmanPointEvalOp_le_of_mem_positiveBall`, `norm_bergmanOriginDerivOp_eq`,
  `cmSerreTateDerivOp_ne_zero`, `cmSerreTateDerivOp_norm_bound`,
  `unitaryBall_petersson_jetEval_opNorm_bound`.
* `archJet_shift_inv`, `abs_normRepCycleSum_div_sub_normMain_le`,
  `cmJetArchOpNormBound_scale_sandwich`.

## References

* S. Chowla and A. Selberg, *On Epstein's zeta-function*, J. Reine Angew. Math. **227** (1967),
  86–110.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221.
* S. G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed., AMS Chelsea Publishing,
  2001, Chapters 1–2.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), Chapters 2–3.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

archimedean operator norm, Cauchy-Bergman bound, Stirling-Bruinier norm, Chowla-Selberg period,
Petersson metric, Serre-Tate polydisc, CM jet evaluation, unitary Shimura variety
-/

public noncomputable section

open Complex Finset Matrix NumberField
open PaperLib.BergmanReproducingKernel
open PaperLib.SpecialDivisorGreen
open PaperLib.UnitaryBallPolydisc
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.RamanujanTailBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EisensteinStirlingMatch
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsProductNorm
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetArchimedeanNorm

/-! ### 1. Stirling–Chowla–Selberg–Bruinier Log-Norm Decomposition and Siegel-Weight Cancellation -/

section StirlingChowlaSelbergDecomposition

/-- Unnormalized archimedean Stirling–Chowla–Selberg CM-jet log-norm main term:
`log(K_ord!) - K_ord log R_ten - K_ord L_CS(D) - K_ord * avg_σ log((ν σ / R_ten) * √D / (2π))`. -/
@[expose]
def archJetLogNormMain.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
    (K_ord : ℝ) * chowlaSelbergLogPeriod D hD -
    (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ *
      ∑ σ ∈ cmSet ιK,
        Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))))

/-- Tensor-normalized archimedean CM-jet log-norm upper bound combining `normMain` with an explicit
Cauchy–Bergman polydisc remainder `C_rem * cauchyTaylorRemainder`. -/
@[expose]
def archJetLogNormUpper.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) (C_rem : ℝ) : ℝ :=
  normMain D hD ιK R_ten K_ord ν + C_rem * cauchyTaylorRemainder ιK R_ten K_ord ν rad

/-- Vanishing of `archJetLogNormMain` at derivation order `K_ord = 0`. -/
@[simp]
theorem archJetLogNormMain_zero_ord.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    archJetLogNormMain D hD ιK R_ten 0 ν = 0 := by
  simp [archJetLogNormMain]

/-- Exact tensor-rank normalization identity `archJetLogNormMain / R_ten = normMain`. -/
theorem archJetLogNormMain_div_eq_normMain.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    archJetLogNormMain D hD ιK R_ten K_ord ν / (R_ten : ℝ) =
      normMain D hD ιK R_ten K_ord ν :=
  rfl

/-- **Exact Siegel-Weight and Transcendental Chowla–Selberg Cancellation**: for `1 ≤ R_ten` and
positive cutoffs `1 ≤ ν σ` on `cmInflatedSubgroup ιK`, both the Siegel weight `-K_ord log R_ten`
and the period factor `log(√D / (2π))` cancel identically from `archJetLogNormMain`. -/
theorem archJetLogNormMain_siegel_cancel.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    archJetLogNormMain D hD ιK R_ten K_ord ν =
      Real.log (K_ord.factorial : ℝ) -
        (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, Real.log (ν σ : ℝ)) -
        (K_ord : ℝ) * Real.eulerMascheroniConstant +
        (K_ord : ℝ) * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by
  intro _instNZ
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hnorm := normMain_cancel D hD ιK (K_ord := K_ord) hR hν_pos
  have hmul : archJetLogNormMain D hD ιK R_ten K_ord ν =
      normMain D hD ιK R_ten K_ord ν * (R_ten : ℝ) := by
    rw [← archJetLogNormMain_div_eq_normMain, div_mul_cancel₀ _ hR_pos.ne']
  rw [hmul, hnorm, div_mul_cancel₀ _ hR_pos.ne']
  have hsum_div :
      ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ)) =
        (∑ σ ∈ cmSet ιK, Real.log (ν σ : ℝ)) - ((cmSet ιK).card : ℝ) * Real.log (R_ten : ℝ) := by
    have hpt : ∀ σ ∈ cmSet ιK,
        Real.log ((ν σ : ℝ) / (R_ten : ℝ)) = Real.log (ν σ : ℝ) - Real.log (R_ten : ℝ) :=
      fun σ hσ ↦ Real.log_div
        (Nat.cast_pos.mpr (hν_pos σ ((mem_cmSet ιK σ).mp hσ))).ne' hR_pos.ne'
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_div, mul_sub, inv_mul_cancel_left₀ hcard_pos.ne']
  ring

/-- **Exact Siegel-Weight Independence**: for any two positive tensor ranks `1 ≤ R₁, R₂` and
positive cutoffs `1 ≤ ν σ` on `cmInflatedSubgroup ιK`, `archJetLogNormMain` is invariant under
varying the Siegel tensor rank `R_ten`. -/
theorem archJetLogNormMain_indep_tensorRank.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R₁ R₂ : ℕ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    archJetLogNormMain D hD ιK R₁ K_ord ν = archJetLogNormMain D hD ιK R₂ K_ord ν := by
  rw [archJetLogNormMain_siegel_cancel D hD ιK hR₁ K_ord hν_pos,
    archJetLogNormMain_siegel_cancel D hD ιK hR₂ K_ord hν_pos]

/-- **Exact Stirling–Chowla–Selberg–Bruinier Log-Norm Decomposition**: expresses
`archJetLogNormMain` simultaneously as `R_ten * stirlingNormFunctional + stirlingFactorialDefect`
and in terms of `stirlingEntropy`, `bruinierRegConst`, and `Re (L'/L)(1, χ_{-D})`. -/
theorem archJetLogNormMain_eq_stirling_bruinier_add_defect.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    archJetLogNormMain D hD ιK R_ten K_ord ν =
        (R_ten : ℝ) * stirlingNormFunctional D hD ιK R_ten K_ord ν +
          stirlingFactorialDefect K_ord ∧
      archJetLogNormMain D hD ιK R_ten K_ord ν =
        (R_ten : ℝ) * (stirlingEntropy A +
          A * (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ))) +
          A * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) +
          stirlingFactorialDefect K_ord := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have h1 : archJetLogNormMain D hD ιK R_ten K_ord ν =
      (R_ten : ℝ) * stirlingNormFunctional D hD ιK R_ten K_ord ν +
        stirlingFactorialDefect K_ord := by
    have hsub := normMain_eq_stirling_add_defect D hD ιK hR K_ord hν_pos
    have hmul : archJetLogNormMain D hD ιK R_ten K_ord ν =
        (R_ten : ℝ) * normMain D hD ιK R_ten K_ord ν := by
      rw [← archJetLogNormMain_div_eq_normMain, mul_div_cancel₀ _ hR_pos.ne']
    rw [hmul, hsub, mul_add, tensorStirlingDefect_def, mul_div_cancel₀ _ hR_pos.ne']
  refine ⟨h1, ?_⟩
  rw [h1, stirlingNormFunctional_bruinier_eq D hD ιK R_ten K_ord ν]

/-- Antitonicity of `archJetLogNormMain` in positive jet cutoffs `ν₁ ≤ ν₂` on
`cmInflatedSubgroup ιK`. -/
theorem archJetLogNormMain_anti_cutoff.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ) {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ}
    (hν₁ : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν₁ σ)
    (hle : ∀ σ, σ ∈ cmInflatedSubgroup ιK → ν₁ σ ≤ ν₂ σ) :
    archJetLogNormMain D hD ιK R_ten K_ord ν₂ ≤ archJetLogNormMain D hD ιK R_ten K_ord ν₁ := by
  have hν₂ : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν₂ σ := fun σ hσ ↦ (hν₁ σ hσ).trans (hle σ hσ)
  rw [(archJetLogNormMain_eq_stirling_bruinier_add_defect D hD ιK hR K_ord hν₁).1,
    (archJetLogNormMain_eq_stirling_bruinier_add_defect D hD ιK hR K_ord hν₂).1]
  have hst := stirlingNormFunctional_anti_cutoff D hD ιK hR K_ord hν₁ hle
  nlinarith [Nat.cast_nonneg (α := ℝ) R_ten]

end StirlingChowlaSelbergDecomposition

/-! ### 2. Positivity, Sharp Unit-Constant Dominance, and Cauchy–Bergman Polydisc Bounds -/

section PositivityAndDominance

/-- Exact identification of `CauchyDerivativeBound.cauchyTaylorRemainder` with
`BergmanCauchyPair.polydiscRegularizedRate` over `cmSet ιK`. -/
theorem cauchyTaylorRemainder_eq_polydiscRegularizedRate.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    cauchyTaylorRemainder ιK R_ten K_ord ν rad =
      polydiscRegularizedRate (cmSet ιK) R_ten K_ord ν rad :=
  rfl

/-- Exact identification of `CauchyDerivativeBound.bergmanCurvatureScale` with
`BergmanCauchyPair.polydiscShiftedRate` over `cmSet ιK`. -/
theorem bergmanCurvatureScale_eq_polydiscShiftedRate.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    bergmanCurvatureScale ιK R_ten K_ord ν rad =
      polydiscShiftedRate (cmSet ιK) R_ten K_ord ν rad :=
  rfl

/-- **Positivity and Sharp Unit-Constant Dominance Chain**: for every `1 ≤ R_ten`, `1 ≤ K_ord`,
positive cutoffs `1 ≤ ν σ`, and open-polydisc radii `rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`,
`0 < R_ten⁻¹ ≤ tensorStirlingDefect ≤ (1 + log K_ord) / R_ten ≤ cauchyTaylorRemainder ≤
min(bergmanCurvatureScale, polydiscStirlingError)`. -/
theorem tensorStirlingDefect_pos_and_le_cauchyRemainder.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    0 < (R_ten : ℝ)⁻¹ ∧
      (R_ten : ℝ)⁻¹ ≤ tensorStirlingDefect R_ten K_ord ∧
      tensorStirlingDefect R_ten K_ord ≤ (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ∧
      (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad ∧
      cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤ bergmanCurvatureScale ιK R_ten K_ord ν rad ∧
      cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤ polydiscStirlingError ιK R_ten K_ord ν rad := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK
  have hrem_hi := stirling_log_rem_le_one_add_log hK
  have hdef_le : tensorStirlingDefect R_ten K_ord ≤ (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) := by
    rw [tensorStirlingDefect_def, stirlingFactorialDefect_def]
    exact div_le_div_of_nonneg_right hrem_hi hR_pos.le
  have hlog_mono : Real.log (K_ord : ℝ) ≤ Real.log (1 + (K_ord : ℝ)) :=
    Real.log_le_log hK_pos (by linarith)
  have hlog_le_cauchy :
      (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    (div_le_div_of_nonneg_right (by linarith) hR_pos.le).trans
      (one_add_log_div_le_cauchyRemainder ιK hR hν_pos hrad)
  have hc_le_bs :
      cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤ bergmanCurvatureScale ιK R_ten K_ord ν rad := by
    rw [bergmanCurvatureScale_def]
    change cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤
      cauchyTaylorRemainder ιK R_ten K_ord ν rad +
        ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
          ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ))
    have hshift_nn : 0 ≤ ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    linarith
  have hc_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    (inv_pos.mpr hR_pos).le.trans (inv_le_cauchy ιK hR hν_pos hrad)
  have h1_le_log : (1 : ℝ) ≤ 1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) :=
      Real.log_nonneg (by linarith [div_nonneg hK_pos.le hR_pos.le])
    linarith
  have hc_le_err :
      cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤ polydiscStirlingError ιK R_ten K_ord ν rad := by
    rw [polydiscStirlingError_def]
    nlinarith
  exact ⟨inv_pos.mpr hR_pos, inv_le_tensorStirlingDefect hR hK, hdef_le, hlog_le_cauchy,
    hc_le_bs, hc_le_err⟩

/-- **Sharp Unit-Constant Stirling–Cauchy–Bergman Sandwich**: for every `1 ≤ R_ten`, `1 ≤ K_ord`,
positive cutoffs `1 ≤ ν σ`, and open-polydisc radii `rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`,
`normMain` is sandwiched unconditionally between `stirlingNormFunctional + R_ten⁻¹` and
`stirlingNormFunctional + cauchyTaylorRemainder` (improving the classical constant-`8` envelope
without requiring `R_ten ≤ K_ord` or an external `htensor` hypothesis). -/
theorem normMain_stirling_cauchy_sharp_sandwich.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν + (R_ten : ℝ)⁻¹ ≤
        normMain D hD ιK R_ten K_ord ν ∧
      normMain D hD ιK R_ten K_ord ν ≤
        stirlingNormFunctional D hD ιK R_ten K_ord ν +
          cauchyTaylorRemainder ιK R_ten K_ord ν rad ∧
      normMain D hD ιK R_ten K_ord ν ≤
        stirlingNormFunctional D hD ιK R_ten K_ord ν +
          polydiscStirlingError ιK R_ten K_ord ν rad := by
  have heq := normMain_eq_stirling_add_defect D hD ιK hR K_ord hν_pos
  obtain ⟨_, hlo, hmid, hcauchy, _, herr⟩ :=
    tensorStirlingDefect_pos_and_le_cauchyRemainder ιK hR hK hν_pos hrad
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Polydisc Bergman–Cauchy Rate, Geometric-Mean, and Harmonic-Stirling Synthesis**: over
`cmSet ιK` for `1 ≤ R_ten ≤ K_ord`, `1 ≤ ν σ`, and `rad σ ∈ [0, 1)`, bundles the Bergman–Cauchy
radial geometric-mean bound, the quadratic-geometric rate inequality, the tensor logarithmic
scaling inequality, and the `HarmonicStirlingRem` Euler–Mascheroni defect bracket. -/
theorem bergmanCauchy_rate_and_geomMean_dominance.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    (((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ)) ≤
      Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        bergmanCurvatureScale ιK R_ten K_ord ν rad)) ∧
      ((1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤
        2 * cauchyTaylorRemainder ιK R_ten K_ord ν rad +
          2 * Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad)) ∧
      ((1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
        4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
          (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)))) ∧
      (0 ≤ (∑ k ∈ Finset.Icc 1 K_ord, (1 : ℝ) / (k : ℝ)) - Real.log (K_ord : ℝ) -
          Real.eulerMascheroniConstant ∧
        (∑ k ∈ Finset.Icc 1 K_ord, (1 : ℝ) / (k : ℝ)) - Real.log (K_ord : ℝ) -
          Real.eulerMascheroniConstant ≤ 1 / (K_ord : ℝ)) := by
  have hΦ : (cmSet ιK).Nonempty := ⟨1, one_mem_cm ιK⟩
  have hν' : ∀ σ ∈ cmSet ιK, 1 ≤ ν σ := fun σ hσ ↦ hν_pos σ ((mem_cmSet ιK σ).mp hσ)
  have hrad' : ∀ σ ∈ cmSet ιK, 0 ≤ rad σ ∧ rad σ < 1 :=
    fun σ hσ ↦ hrad σ ((mem_cmSet ιK σ).mp hσ)
  have hpair := polydisc_bergman_cauchy_pair_le (cmSet ιK) hΦ hR hRK ν hν' rad hrad'
  have hrate := (polydisc_bergman_cauchy_rate_bounds (cmSet ιK) hΦ hR hRK ν hν' rad hrad').2.2
  have hten := cauchyTaylorRemainder_tensor_log_bound ιK (K_ord := K_ord) hR hν_pos hrad
  have hharm := harmonic_defect_bounds (hR.trans hRK)
  exact ⟨hpair, hrate, hten, hharm⟩

end PositivityAndDominance

/-! ### 3. Unitary Ball Petersson Metric to Serre–Tate Polydisc CM-Jet Operator Norm Bound -/

section UnitaryBallOperatorNormBound

/-- Archimedean operator-norm upper bound `exp(normMain + C_rem * cauchyTaylorRemainder)` for
tensor-normalized CM-point `K_ord`-jet evaluation maps from the Petersson/Hodge metric on unitary
ball sections to the Serre–Tate polydisc CM-jet metric. -/
@[expose]
def cmJetArchOpNormBound.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) (C_rem : ℝ) : ℝ :=
  Real.exp (archJetLogNormUpper D hD ιK R_ten K_ord ν rad C_rem)

/-- Strict positivity of `cmJetArchOpNormBound`. -/
theorem cmJetArchOpNormBound_pos.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) (C_rem : ℝ) :
    0 < cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem :=
  Real.exp_pos _

/-- Exact logarithmic recovery of `archJetLogNormUpper` from `cmJetArchOpNormBound`. -/
theorem log_cmJetArchOpNormBound.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) (C_rem : ℝ) :
    Real.log (cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem) =
      normMain D hD ιK R_ten K_ord ν + C_rem * cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
  Real.log_exp _

/-- **Exact Geometric-Mean Product Formula for `(cmJetArchOpNormBound) ^ R_ten`**: for `1 ≤ R_ten`
and positive cutoffs `1 ≤ ν σ` on `cmInflatedSubgroup ιK`, raising the tensor-normalized
archimedean operator bound to power `R_ten` yields the factorial Cauchy ratio
`K_ord! / (R_ten ^ K_ord * exp(K_ord * L_CS(D)))` times the CM-orbit geometric mean of the
placewise Serre–Tate polydisc Cauchy–Bergman factors (holding identically for any radial profile
`rad`, as `bergmanLogWeight (rad σ)` appears unexpanded on both sides). -/
theorem cmJetArchOpNormBound_pow_eq_geomMean_prod.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) (C_rem : ℝ) :
    (cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem) ^ R_ten =
      ((K_ord.factorial : ℝ) /
          ((R_ten : ℝ) ^ K_ord * Real.exp ((K_ord : ℝ) * chowlaSelbergLogPeriod D hD))) *
        (∏ σ ∈ cmSet ιK,
          (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) ^ (-(K_ord : ℝ)) *
            Real.exp (C_rem * (((ν σ : ℝ) + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) *
              bergmanLogWeight (rad σ)))) ^ (((cmSet ιK).card : ℝ)⁻¹) := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hfac_pos : (0 : ℝ) < (K_ord.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K_ord)
  have hpt_pos : ∀ σ ∈ cmSet ιK,
      0 < ((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)) := fun σ hσ ↦ by
    have hνp : (0 : ℝ) < (ν σ : ℝ) := Nat.cast_pos.mpr (hν_pos σ ((mem_cmSet ιK σ).mp hσ))
    exact mul_pos (div_pos hνp hR_pos) (div_pos (Real.sqrt_pos.mpr hD_pos) (by positivity))
  have hterm_pos : ∀ σ ∈ cmSet ιK,
      0 < (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) ^ (-(K_ord : ℝ)) *
        Real.exp (C_rem * (((ν σ : ℝ) + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) *
          bergmanLogWeight (rad σ))) := fun σ hσ ↦
    mul_pos (Real.rpow_pos_of_pos (hpt_pos σ hσ) _) (Real.exp_pos _)
  have hrhs_pos :
      0 < ((K_ord.factorial : ℝ) /
            ((R_ten : ℝ) ^ K_ord * Real.exp ((K_ord : ℝ) * chowlaSelbergLogPeriod D hD))) *
          (∏ σ ∈ cmSet ιK,
            (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) ^ (-(K_ord : ℝ)) *
              Real.exp (C_rem * (((ν σ : ℝ) + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) *
                bergmanLogWeight (rad σ)))) ^ (((cmSet ιK).card : ℝ)⁻¹) :=
    mul_pos (div_pos hfac_pos (mul_pos (pow_pos hR_pos _) (Real.exp_pos _)))
      (Real.rpow_pos_of_pos (Finset.prod_pos hterm_pos) _)
  apply Real.log_injOn_pos (pow_pos (cmJetArchOpNormBound_pos D hD ιK R_ten K_ord ν rad C_rem) _)
    hrhs_pos
  rw [Real.log_pow, log_cmJetArchOpNormBound, Real.log_mul
      (div_pos hfac_pos (mul_pos (pow_pos hR_pos _) (Real.exp_pos _))).ne'
      (Real.rpow_pos_of_pos (Finset.prod_pos hterm_pos) _).ne',
    Real.log_div hfac_pos.ne' (mul_pos (pow_pos hR_pos _) (Real.exp_pos _)).ne',
    Real.log_mul (pow_pos hR_pos _).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, Real.log_rpow (Finset.prod_pos hterm_pos),
    Real.log_prod (fun σ hσ ↦ (hterm_pos σ hσ).ne')]
  have hsum_log :
      ∑ σ ∈ cmSet ιK,
          Real.log ((((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) ^
              (-(K_ord : ℝ)) *
            Real.exp (C_rem * (((ν σ : ℝ) + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) *
              bergmanLogWeight (rad σ)))) =
        -(K_ord : ℝ) * ∑ σ ∈ cmSet ιK,
            Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) +
          C_rem * (R_ten : ℝ) * ∑ σ ∈ cmSet ιK,
            (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
              bergmanLogWeight (rad σ) := by
    have hpt : ∀ σ ∈ cmSet ιK,
        Real.log ((((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) ^
            (-(K_ord : ℝ)) *
          Real.exp (C_rem * (((ν σ : ℝ) + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) *
            bergmanLogWeight (rad σ)))) =
        -(K_ord : ℝ) * Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) +
          C_rem * (R_ten : ℝ) *
            ((((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
              bergmanLogWeight (rad σ)) := fun σ hσ ↦ by
      rw [Real.log_mul (Real.rpow_pos_of_pos (hpt_pos σ hσ) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (hpt_pos σ hσ), Real.log_exp]
      field_simp [hR_pos.ne']
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_log, ← archJetLogNormMain_div_eq_normMain, cauchyTaylorRemainder_def]
  unfold archJetLogNormMain
  set S_log : ℝ := ∑ σ ∈ cmSet ιK,
    Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))
  set S_rem : ℝ := ∑ σ ∈ cmSet ιK,
    (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
      bergmanLogWeight (rad σ)
  change (R_ten : ℝ) *
        ((Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
            (K_ord : ℝ) * chowlaSelbergLogPeriod D hD -
            (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ * S_log)) / (R_ten : ℝ) +
          C_rem * (((cmSet ιK).card : ℝ)⁻¹ * S_rem)) = _
  field_simp [hR_pos.ne']
  ring

/-- **Unitary `1`-Ball Petersson–Bergman Metric Bridge**: at any point `z : Fin 1 → ℂ` on the
complex unit `1`-ball (`‖z 0‖ < 1`), `ballBoundaryGap z` coincides identically with
`bergmanDiscWeight ‖z 0‖`, the Petersson norm of a weight-`k` section `Ψ` at `ballLift z` equals
`‖Ψ (ballLift z)‖ * (bergmanDiscWeight ‖z 0‖) ^ (k / 2)`, and `1 - log(ballBoundaryGap z)` equals
`bergmanLogWeight ‖z 0‖` (with `1 ≤ bergmanLogWeight ‖z 0‖`). -/
theorem unitaryOneBall_petersson_bergman_eq (k : ℝ) (Ψ : (Fin 2 → ℂ) → ℂ)
    {z : Fin 1 → ℂ} (hz : ‖z 0‖ < 1) :
    ballBoundaryGap z = bergmanDiscWeight ‖z 0‖ ∧
      borcherdsPeterssonNorm k Ψ (ballLift z) =
        ‖Ψ (ballLift z)‖ * bergmanDiscWeight ‖z 0‖ ^ (k / 2) ∧
      1 - Real.log (ballBoundaryGap z) = bergmanLogWeight ‖z 0‖ ∧
      1 ≤ bergmanLogWeight ‖z 0‖ := by
  have hgap : ballBoundaryGap z = bergmanDiscWeight ‖z 0‖ := by
    change 1 - ∑ i : Fin 1, ‖z i‖ ^ 2 = 1 - ‖z 0‖ ^ 2
    simp
  have hpet : borcherdsPeterssonNorm k Ψ (ballLift z) =
      ‖Ψ (ballLift z)‖ * bergmanDiscWeight ‖z 0‖ ^ (k / 2) := by
    rw [borcherdsPeterssonNorm_ballLift, hgap]
  have hlog : 1 - Real.log (ballBoundaryGap z) = bergmanLogWeight ‖z 0‖ := by
    rw [hgap, bergmanLogWeight_def]
    rfl
  exact ⟨hgap, hpet, hlog, one_le_bergmanLogWeight (norm_nonneg (z 0)) hz⟩


/-- Standard signature-`(1, d)` Hermitian matrix `diag(-1, ..., -1, 1)` on `ℂ^(d + 1)`. -/
@[expose]
def stdBallHermMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal (Fin.snoc (α := fun _ ↦ ℂ) (fun _ : Fin d ↦ (-1 : ℂ)) (1 : ℂ))


/-- Finite-dimensional weighted Bergman Hilbert space `A^2_{k, <K}(B_d)` expressed in the
orthonormal Bergman monomial basis indexed by `ballMultiIndices d K`. -/
abbrev OrthonormalBergmanJetSpace (d K : ℕ) : Type :=
  EuclideanSpace ℂ (ballMultiIndices d K)

/-- Taylor-coefficient reconstruction from an orthonormal Bergman vector
`u : OrthonormalBergmanJetSpace d K`, setting `c_u(α) = (ballMonomialNormSq k α)^(-1/2) * u_α`
for `α ∈ ballMultiIndices d K`. -/
@[expose]
def bergmanSectionCoeff (d k K : ℕ) (u : OrthonormalBergmanJetSpace d K) (α : Fin d → ℕ) : ℂ :=
  if h : α ∈ ballMultiIndices d K then
    (((Real.sqrt (ballMonomialNormSq k α) : ℝ) : ℂ)⁻¹) * u.ofLp ⟨α, h⟩
  else 0

/-- **Exact Hilbert-Space Isometry**: for every Bergman weight `1 ≤ k`,
`peterssonNormSq d k K (bergmanSectionCoeff d k K u)` equals the squared Euclidean Hilbert norm
`‖u‖ ^ 2` identically. -/
theorem peterssonNormSq_bergmanSectionCoeff (d : ℕ) {k : ℕ} (_hk : 1 ≤ k) (K : ℕ)
    (u : OrthonormalBergmanJetSpace d K) :
    peterssonNormSq d k K (bergmanSectionCoeff d k K u) = ‖u‖ ^ 2 := by
  rw [peterssonNormSq_def, EuclideanSpace.norm_sq_eq, ← Finset.sum_attach (ballMultiIndices d K)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hw_pos : 0 < ballMonomialNormSq k α.1 := ballMonomialNormSq_pos k α.1
  have hsqrt_pos : 0 < Real.sqrt (ballMonomialNormSq k α.1) := Real.sqrt_pos.mpr hw_pos
  simp only [bergmanSectionCoeff, α.2, ↓reduceDIte, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le, mul_pow, inv_pow, Real.sq_sqrt hw_pos.le]
  field_simp [hw_pos.ne']

/-- Genuine bounded linear point-evaluation operator `u ↦ weightedJetEval d K (c_u) z` on the
orthonormal weighted Bergman Hilbert space `OrthonormalBergmanJetSpace d K`. -/
@[expose]
def orthonormalBergmanPointEvalOp (d k K : ℕ) (z : Fin d → ℂ) :
    OrthonormalBergmanJetSpace d K →L[ℂ] ℂ :=
  ({ toFun := fun u ↦ weightedJetEval d K (bergmanSectionCoeff d k K u) z
     map_add' := fun u v ↦ by
       rw [weightedJetEval_def, weightedJetEval_def, weightedJetEval_def, ← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun α hα ↦ ?_
       simp only [bergmanSectionCoeff, hα, ↓reduceDIte, PiLp.add_apply]
       ring
     map_smul' := fun c u ↦ by
       rw [weightedJetEval_def, weightedJetEval_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
       refine Finset.sum_congr rfl fun α hα ↦ ?_
       simp only [bergmanSectionCoeff, hα, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
       ring } : OrthonormalBergmanJetSpace d K →ₗ[ℂ] ℂ).toContinuousLinearMap

/-- **Exact Bergman Reproducing-Kernel Point-Evaluation Operator Norm** (proved without any assumed
norm hypothesis): for every weight `1 ≤ k` and `z : Fin d → ℂ`,
`‖orthonormalBergmanPointEvalOp d k K z‖ = √(truncatedBallKernelDiag d k K z)`. -/
theorem norm_orthonormalBergmanPointEvalOp_eq (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    (z : Fin d → ℂ) :
    ‖orthonormalBergmanPointEvalOp d k K z‖ = Real.sqrt (truncatedBallKernelDiag d k K z) := by
  have hk_nn : 0 ≤ truncatedBallKernelDiag d k K z := truncatedBallKernelDiag_nonneg d k K z
  have hle :
      ‖orthonormalBergmanPointEvalOp d k K z‖ ≤ Real.sqrt (truncatedBallKernelDiag d k K z) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hsq : ‖orthonormalBergmanPointEvalOp d k K z u‖ ^ 2 ≤
        (Real.sqrt (truncatedBallKernelDiag d k K z) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk_nn, ← peterssonNormSq_bergmanSectionCoeff d hk K u]
      exact norm_weightedJetEval_sq_le_kernel_mul_petersson d k K
        (bergmanSectionCoeff d k K u) z
    nlinarith [norm_nonneg (orthonormalBergmanPointEvalOp d k K z u),
      mul_nonneg (Real.sqrt_nonneg (truncatedBallKernelDiag d k K z)) (norm_nonneg u)]
  have hge :
      Real.sqrt (truncatedBallKernelDiag d k K z) ≤ ‖orthonormalBergmanPointEvalOp d k K z‖ := by
    by_cases hk0 : truncatedBallKernelDiag d k K z = 0
    · rw [hk0, Real.sqrt_zero]
      exact norm_nonneg _
    · have hk_pos : 0 < truncatedBallKernelDiag d k K z :=
        lt_of_le_of_ne hk_nn (Ne.symm hk0)
      let uz : OrthonormalBergmanJetSpace d K :=
        WithLp.toLp 2 (fun α : ballMultiIndices d K ↦
          ((Real.sqrt (ballMonomialNormSq k α.1) : ℝ) : ℂ) * kernelJetCoeff k z α.1)
      have hcoeff : ∀ α ∈ ballMultiIndices d K,
          bergmanSectionCoeff d k K uz α = kernelJetCoeff k z α := fun α hα ↦ by
        have hsqrt_ne : ((Real.sqrt (ballMonomialNormSq k α) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ballMonomialNormSq_pos k α)).ne'
        simp only [bergmanSectionCoeff, hα, ↓reduceDIte, uz]
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
      have huz_norm_sq : ‖uz‖ ^ 2 = truncatedBallKernelDiag d k K z := by
        rw [← peterssonNormSq_bergmanSectionCoeff d hk K uz,
          ← peterssonNormSq_kernelJetCoeff d k K z, peterssonNormSq_def, peterssonNormSq_def]
        exact Finset.sum_congr rfl fun α hα ↦ by rw [hcoeff α hα]
      have huz_norm : ‖uz‖ = Real.sqrt (truncatedBallKernelDiag d k K z) := by
        rw [← huz_norm_sq, Real.sqrt_sq (norm_nonneg uz)]
      have heval :
          orthonormalBergmanPointEvalOp d k K z uz = (truncatedBallKernelDiag d k K z : ℂ) := by
        change weightedJetEval d K (bergmanSectionCoeff d k K uz) z = _
        rw [weightedJetEval_def, ← truncatedBallKernel_self, ← weightedJetEval_kernelJetCoeff,
          weightedJetEval_def]
        exact Finset.sum_congr rfl fun α hα ↦ by rw [hcoeff α hα]
      have hop := (orthonormalBergmanPointEvalOp d k K z).le_opNorm uz
      rw [heval, Complex.norm_real, Real.norm_of_nonneg hk_nn, huz_norm] at hop
      have hsqrt_pos : 0 < Real.sqrt (truncatedBallKernelDiag d k K z) := Real.sqrt_pos.mpr hk_pos
      have hop' :
          Real.sqrt (truncatedBallKernelDiag d k K z) *
              Real.sqrt (truncatedBallKernelDiag d k K z) ≤
            ‖orthonormalBergmanPointEvalOp d k K z‖ *
              Real.sqrt (truncatedBallKernelDiag d k K z) :=
        (Real.mul_self_sqrt hk_nn).le.trans hop
      exact le_of_mul_le_mul_right hop' hsqrt_pos
  exact le_antisymm hle hge


/-- Genuine bounded linear origin partial-derivative operator `u ↦ ∂^α P_u(0)` on the orthonormal
weighted Bergman Hilbert space `OrthonormalBergmanJetSpace d K`. -/
@[expose]
def bergmanOriginDerivOp (d k K : ℕ) (α : Fin d → ℕ) : OrthonormalBergmanJetSpace d K →L[ℂ] ℂ :=
  ({ toFun := fun u ↦ originPartialDeriv (bergmanSectionCoeff d k K u) α
     map_add' := fun u v ↦ by
       rw [originPartialDeriv_def, originPartialDeriv_def, originPartialDeriv_def]
       by_cases hα : α ∈ ballMultiIndices d K
       · simp only [bergmanSectionCoeff, hα, ↓reduceDIte, PiLp.add_apply]
         ring
       · simp [bergmanSectionCoeff, hα]
     map_smul' := fun c u ↦ by
       rw [originPartialDeriv_def, originPartialDeriv_def, RingHom.id_apply, smul_eq_mul]
       by_cases hα : α ∈ ballMultiIndices d K
       · simp only [bergmanSectionCoeff, hα, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
         ring
       · simp [bergmanSectionCoeff, hα] } :
    OrthonormalBergmanJetSpace d K →ₗ[ℂ] ℂ).toContinuousLinearMap

/-- **Exact Bergman Origin Partial-Derivative Operator Norm** (proved without any assumed norm
hypothesis): for every weight `1 ≤ k` and `α ∈ ballMultiIndices d K`,
`‖bergmanOriginDerivOp d k K α‖ = √(derivOpNormSq k α)`. -/
theorem norm_bergmanOriginDerivOp_eq {d k K : ℕ} (hk : 1 ≤ k) {α : Fin d → ℕ}
    (hα : α ∈ ballMultiIndices d K) :
    ‖bergmanOriginDerivOp d k K α‖ = Real.sqrt (derivOpNormSq k α) := by
  have hd_pos : 0 < derivOpNormSq k α := derivOpNormSq_pos k α
  have hle : ‖bergmanOriginDerivOp d k K α‖ ≤ Real.sqrt (derivOpNormSq k α) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hsq : ‖bergmanOriginDerivOp d k K α u‖ ^ 2 ≤
        (Real.sqrt (derivOpNormSq k α) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le, ← peterssonNormSq_bergmanSectionCoeff d hk K u]
      exact norm_originPartialDeriv_sq_le_peterssonNormSq hα (bergmanSectionCoeff d k K u)
    nlinarith [norm_nonneg (bergmanOriginDerivOp d k K α u),
      mul_nonneg (Real.sqrt_nonneg (derivOpNormSq k α)) (norm_nonneg u)]
  have hge : Real.sqrt (derivOpNormSq k α) ≤ ‖bergmanOriginDerivOp d k K α‖ := by
    let eα : OrthonormalBergmanJetSpace d K :=
      WithLp.toLp 2 (fun β : ballMultiIndices d K ↦ if β.1 = α then (1 : ℂ) else 0)
    have heα_norm_sq : ‖eα‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (⟨α, hα⟩ : ballMultiIndices d K)]
      · simp [eα]
      · intro β _ hβα
        have hne : β.1 ≠ α := fun h ↦ hβα (Subtype.ext h)
        simp [eα, hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have heα_norm : ‖eα‖ = 1 := by
      nlinarith [norm_nonneg eα]
    have heval_sq : ‖bergmanOriginDerivOp d k K α eα‖ ^ 2 = derivOpNormSq k α := by
      have hw_pos : 0 < ballMonomialNormSq k α := ballMonomialNormSq_pos k α
      have hsqrt_pos : 0 < Real.sqrt (ballMonomialNormSq k α) := Real.sqrt_pos.mpr hw_pos
      change ‖originPartialDeriv (bergmanSectionCoeff d k K eα) α‖ ^ 2 = _
      rw [originPartialDeriv_def]
      simp only [bergmanSectionCoeff, hα, ↓reduceDIte, eα, ↓reduceIte, mul_one,
        norm_mul, norm_prod, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        mul_pow, inv_pow, Real.sq_sqrt hw_pos.le]
      have hp : ∏ i : Fin d, ‖((α i).factorial : ℂ)‖ = ∏ i : Fin d, ((α i).factorial : ℝ) :=
        Finset.prod_congr rfl fun i _ ↦ Complex.norm_natCast _
      rw [hp, ← derivOpNormSq_mul_ballMonomialNormSq k α]
      field_simp [hw_pos.ne']
    have heval : ‖bergmanOriginDerivOp d k K α eα‖ = Real.sqrt (derivOpNormSq k α) := by
      rw [← heval_sq, Real.sqrt_sq (norm_nonneg _)]
    have hop := (bergmanOriginDerivOp d k K α).le_opNorm eα
    rw [heval, heα_norm, mul_one] at hop
    exact hop
  exact le_antisymm hle hge

private lemma prod_factorial_le_sum_factorial :
    ∀ {d : ℕ} (α : Fin d → ℕ), ∏ i : Fin d, (α i).factorial ≤ (∑ i : Fin d, α i).factorial
  | 0, _ => by simp
  | d + 1, α => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := prod_factorial_le_sum_factorial (fun i : Fin d ↦ α i.castSucc)
    have hmul : (∏ i : Fin d, (α i.castSucc).factorial) * (α (Fin.last d)).factorial ≤
        (∑ i : Fin d, α i.castSucc).factorial * (α (Fin.last d)).factorial :=
      Nat.mul_le_mul_right _ ih
    have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add
      (∑ i : Fin d, α i.castSucc) (α (Fin.last d))
    exact hmul.trans (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)

/-- Chowla–Selberg CM period scale `Ω_CM` normalizing the Serre–Tate coordinate differential
`d/dt_CM = Ω_CM⁻¹ d/dz` so that `exp(archJetLogNormMain) = K_ord! / Ω_CM^K_ord`. -/
@[expose]
def cmPeriodScale.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  (R_ten : ℝ) * Real.exp (chowlaSelbergLogPeriod D hD) *
    Real.exp (((cmSet ιK).card : ℝ)⁻¹ *
      ∑ σ ∈ cmSet ιK,
        Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))))

/-- Genuine CM-period-normalized Serre–Tate partial-derivative operator `(Ω_CM⁻¹ ∂)^α` acting on
the orthonormal weighted Bergman Hilbert space `OrthonormalBergmanJetSpace d K_trunc` at weight
`k = 1`. -/
@[expose]
def cmSerreTateDerivOp.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (d K_trunc : ℕ) (α : Fin d → ℕ) :
    OrthonormalBergmanJetSpace d K_trunc →L[ℂ] ℂ :=
  ((((cmPeriodScale D hD ιK R_ten ν) ^ (∑ i : Fin d, α i))⁻¹ : ℝ) : ℂ) •
    bergmanOriginDerivOp d 1 K_trunc α

/-- Nonvanishing criterion for `cmSerreTateDerivOp`: whenever `1 ≤ R_ten`, `1 ≤ ν σ` on
`cmInflatedSubgroup ιK`, `α ∈ ballMultiIndices d K_trunc`, and the `α`-th orthonormal Bergman
coordinate of `u` is nonzero, `cmSerreTateDerivOp D hD ιK R_ten ν d K_trunc α u ≠ 0`. -/
theorem cmSerreTateDerivOp_ne_zero.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) {d K_trunc : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ ballMultiIndices d K_trunc) {u : OrthonormalBergmanJetSpace d K_trunc}
    (hu : u.ofLp ⟨α, hα⟩ ≠ 0) :
    cmSerreTateDerivOp D hD ιK R_ten ν d K_trunc α u ≠ 0 := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hpt_pos : ∀ σ ∈ cmSet ιK,
      0 < ((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)) := fun σ hσ ↦
    mul_pos (div_pos (Nat.cast_pos.mpr (hν_pos σ ((mem_cmSet ιK σ).mp hσ))) hR_pos)
      (div_pos (Real.sqrt_pos.mpr hD_pos) (by positivity))
  have hgeom_eq : Real.exp (((cmSet ιK).card : ℝ)⁻¹ *
      ∑ σ ∈ cmSet ιK,
        Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) =
      (∏ σ ∈ cmSet ιK,
        (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) ^
          (((cmSet ιK).card : ℝ)⁻¹) := by
    rw [Real.rpow_def_of_pos (Finset.prod_pos hpt_pos),
      Real.log_prod (fun σ hσ ↦ (hpt_pos σ hσ).ne'), mul_comm]
  have hscale_pos : 0 < cmPeriodScale D hD ιK R_ten ν := by
    unfold cmPeriodScale
    rw [hgeom_eq]
    exact mul_pos (mul_pos hR_pos (Real.exp_pos _))
      (Real.rpow_pos_of_pos (Finset.prod_pos hpt_pos) _)
  change ((((cmPeriodScale D hD ιK R_ten ν) ^ (∑ i : Fin d, α i))⁻¹ : ℝ) : ℂ) *
      originPartialDeriv (bergmanSectionCoeff d 1 K_trunc u) α ≠ 0
  have h1 : ((((cmPeriodScale D hD ιK R_ten ν) ^ (∑ i : Fin d, α i))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_pos hscale_pos _).ne')
  have h2 : originPartialDeriv (bergmanSectionCoeff d 1 K_trunc u) α ≠ 0 := by
    rw [originPartialDeriv_def]
    simp only [bergmanSectionCoeff, hα, ↓reduceDIte]
    have hfac : (∏ i : Fin d, ((α i).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq : (((Real.sqrt (ballMonomialNormSq 1 α) : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (ballMonomialNormSq_pos 1 α)).ne')
    exact mul_ne_zero hfac (mul_ne_zero hsq hu)
  exact mul_ne_zero h1 h2

/-- **Proved Bergman–Serre–Tate CM-Jet Derivative Operator-Norm Theorem** (zero assumed norm
bounds): for any multi-index `α ∈ ballMultiIndices d K_trunc` of total order `∑ i, α i = K_ord`
with `1 ≤ R_ten`, `1 ≤ K_ord`, `1 ≤ ν σ`, `rad σ ∈ [0, 1)`, and `0 ≤ C_rem`, the genuine bounded
linear operator `cmSerreTateDerivOp` satisfies:
1. Exact operator norm `‖cmSerreTateDerivOp‖ = √(derivOpNormSq 1 α) / cmPeriodScale^K_ord`;
2. Sharp unnormalized upper bound `‖cmSerreTateDerivOp‖ ≤ exp(archJetLogNormMain)`;
3. Tensor-normalized operator bound `‖cmSerreTateDerivOp‖^(R_ten⁻¹) ≤ cmJetArchOpNormBound`;
4. For every Bergman section `u` with `cmSerreTateDerivOp u ≠ 0`, both the literal ratio bound
   `(‖T u‖ / ‖u‖)^(R_ten⁻¹) ≤ cmJetArchOpNormBound` and the Stirling–Cauchy–Bergman log-ratio bound
   `R_ten⁻¹ * log (‖T u‖ / ‖u‖) ≤ stirlingNormFunctional + (C_rem + 1) * cauchyTaylorRemainder`. -/
theorem cmSerreTateDerivOp_norm_bound.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1)
    {C_rem : ℝ} (hC : 0 ≤ C_rem)
    {d K_trunc : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ ballMultiIndices d K_trunc) (hord : ∑ i : Fin d, α i = K_ord) :
    let T := cmSerreTateDerivOp D hD ιK R_ten ν d K_trunc α
    ‖T‖ = Real.sqrt (derivOpNormSq 1 α) / (cmPeriodScale D hD ιK R_ten ν) ^ K_ord ∧
      ‖T‖ ≤ Real.exp (archJetLogNormMain D hD ιK R_ten K_ord ν) ∧
      ‖T‖ ^ ((R_ten : ℝ)⁻¹) ≤ cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem ∧
      (∀ u : OrthonormalBergmanJetSpace d K_trunc, T u ≠ 0 →
        (‖T u‖ / ‖u‖) ^ ((R_ten : ℝ)⁻¹) ≤
            cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem ∧
          (R_ten : ℝ)⁻¹ * Real.log (‖T u‖ / ‖u‖) ≤
            stirlingNormFunctional D hD ιK R_ten K_ord ν +
              (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad) := by
  intro T
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hscale_pos : 0 < cmPeriodScale D hD ιK R_ten ν := by
    unfold cmPeriodScale
    exact mul_pos (mul_pos hR_pos (Real.exp_pos _)) (Real.exp_pos _)
  have hpow_pos : 0 < (cmPeriodScale D hD ιK R_ten ν) ^ K_ord := pow_pos hscale_pos K_ord
  have hnorm_eq :
      ‖T‖ = Real.sqrt (derivOpNormSq 1 α) / (cmPeriodScale D hD ιK R_ten ν) ^ K_ord := by
    dsimp only [T, cmSerreTateDerivOp]
    rw [hord, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpow_pos.le),
      norm_bergmanOriginDerivOp_eq le_rfl hα, div_eq_inv_mul]
  have hderiv_le : Real.sqrt (derivOpNormSq 1 α) ≤ (K_ord.factorial : ℝ) := by
    have hsq : derivOpNormSq 1 α ≤ ((K_ord.factorial : ℝ)) ^ 2 := by
      rw [derivOpNormSq_def, hord]
      simp only [Nat.sub_self, zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
      have hfac_nat : ∏ i : Fin d, (α i).factorial ≤ K_ord.factorial := by
        rw [← hord]
        exact prod_factorial_le_sum_factorial α
      have hfac : ∏ i : Fin d, ((α i).factorial : ℝ) ≤ (K_ord.factorial : ℝ) := by
        exact_mod_cast hfac_nat
      rw [sq]
      exact mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
    calc Real.sqrt (derivOpNormSq 1 α)
        ≤ Real.sqrt (((K_ord.factorial : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (K_ord.factorial : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hexp_main : Real.exp (archJetLogNormMain D hD ιK R_ten K_ord ν) =
      (K_ord.factorial : ℝ) / (cmPeriodScale D hD ιK R_ten ν) ^ K_ord := by
    have hlog_scale : Real.log (cmPeriodScale D hD ιK R_ten ν) =
        Real.log (R_ten : ℝ) + chowlaSelbergLogPeriod D hD +
          ((cmSet ιK).card : ℝ)⁻¹ *
            ∑ σ ∈ cmSet ιK,
              Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) := by
      unfold cmPeriodScale
      rw [Real.log_mul (mul_pos hR_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul hR_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    have hfac_pos : (0 : ℝ) < (K_ord.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hlog_rhs : Real.log ((K_ord.factorial : ℝ) / (cmPeriodScale D hD ιK R_ten ν) ^ K_ord) =
        archJetLogNormMain D hD ιK R_ten K_ord ν := by
      rw [Real.log_div hfac_pos.ne' hpow_pos.ne', Real.log_pow, hlog_scale]
      unfold archJetLogNormMain
      ring
    rw [← hlog_rhs, Real.exp_log (div_pos hfac_pos hpow_pos)]
  have hnorm_le_main : ‖T‖ ≤ Real.exp (archJetLogNormMain D hD ιK R_ten K_ord ν) := by
    rw [hnorm_eq, hexp_main]
    exact div_le_div_of_nonneg_right hderiv_le hpow_pos.le
  have hdom := tensorStirlingDefect_pos_and_le_cauchyRemainder ιK hR hK hν_pos hrad
  have hc_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    hdom.1.le.trans (hdom.2.1.trans (hdom.2.2.1.trans hdom.2.2.2.1))
  have hsand := normMain_stirling_cauchy_sharp_sandwich D hD ιK hR hK hν_pos hrad
  have hinvR_nn : 0 ≤ (R_ten : ℝ)⁻¹ := inv_nonneg.mpr hR_pos.le
  have hroot_le_normMain :
      ‖T‖ ^ ((R_ten : ℝ)⁻¹) ≤ Real.exp (normMain D hD ιK R_ten K_ord ν) := by
    calc ‖T‖ ^ ((R_ten : ℝ)⁻¹)
        ≤ (Real.exp (archJetLogNormMain D hD ιK R_ten K_ord ν)) ^ ((R_ten : ℝ)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg T) hnorm_le_main hinvR_nn
      _ = Real.exp (archJetLogNormMain D hD ιK R_ten K_ord ν * (R_ten : ℝ)⁻¹) := by
          rw [← Real.exp_mul]
      _ = Real.exp (normMain D hD ιK R_ten K_ord ν) := by
          rw [← div_eq_mul_inv, archJetLogNormMain_div_eq_normMain]
  have hroot_le_op :
      ‖T‖ ^ ((R_ten : ℝ)⁻¹) ≤ cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem := by
    refine hroot_le_normMain.trans (Real.exp_le_exp.mpr ?_)
    unfold archJetLogNormUpper
    linarith [mul_nonneg hC hc_nn]
  refine ⟨hnorm_eq, hnorm_le_main, hroot_le_op, fun u hTu ↦ ?_⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ hTu (by rw [h0, map_zero])
  have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hdiv_le_norm : ‖T u‖ / ‖u‖ ≤ ‖T‖ := (div_le_iff₀ hu_pos).mpr (T.le_opNorm u)
  have hratio_le_op :
      (‖T u‖ / ‖u‖) ^ ((R_ten : ℝ)⁻¹) ≤ cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem :=
    (Real.rpow_le_rpow (div_nonneg hTu_pos.le hu_pos.le) hdiv_le_norm hinvR_nn).trans hroot_le_op
  have hlog_le : (R_ten : ℝ)⁻¹ * Real.log (‖T u‖ / ‖u‖) ≤
      stirlingNormFunctional D hD ιK R_ten K_ord ν +
        (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    have hlog_raw := Real.log_le_log (div_pos hTu_pos hu_pos) (hdiv_le_norm.trans hnorm_le_main)
    rw [Real.log_exp] at hlog_raw
    have hmul : (R_ten : ℝ)⁻¹ * Real.log (‖T u‖ / ‖u‖) ≤
        archJetLogNormMain D hD ιK R_ten K_ord ν / (R_ten : ℝ) := by
      rw [div_eq_inv_mul (archJetLogNormMain D hD ιK R_ten K_ord ν) (R_ten : ℝ)]
      exact mul_le_mul_of_nonneg_left hlog_raw hinvR_nn
    rw [archJetLogNormMain_div_eq_normMain] at hmul
    linarith [hsand.2.1, mul_nonneg hC hc_nn]
  exact ⟨hratio_le_op, hlog_le⟩

/-- **Archimedean CM-Jet Evaluation Operator-Norm Transfer Corollary**: for any bounded linear
operator `T : V →L[ℂ] W` whose operator norm satisfies
`‖T‖ ≤ cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem` (as established unconditionally for
`cmSerreTateDerivOp` at `R_ten = 1` by `cmSerreTateDerivOp_norm_bound` and for general
`BergmanOperatorNorm` jet operators by `StirlingPolydiscNorm`), with `1 ≤ R_ten`, `1 ≤ K_ord`,
`1 ≤ ν σ`, and `rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`, transfers the operator-norm ceiling
through `normMain_stirling_cauchy_sharp_sandwich` into:
1. Pointwise Stirling–Cauchy–Bergman norm domination for every section `f : V`;
2. Logarithmic ratio bound `log(‖T f‖ / ‖f‖) ≤ stirlingNormFunctional + (C_rem + 1) * R_c` for
   every `f : V` with `T f ≠ 0` and `f ≠ 0`;
3. Explicit comparison against `stirlingNormFunctional + (C_rem + 1) * polydiscStirlingError` when
   `0 ≤ C_rem`. -/
theorem unitaryBall_petersson_jetEval_opNorm_bound.{u, v, w}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    {V : Type v} {W : Type w} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1)
    (C_rem : ℝ) (T : V →L[ℂ] W)
    (hT : ‖T‖ ≤ cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem) :
    (∀ f : V, ‖T f‖ ≤
        Real.exp (stirlingNormFunctional D hD ιK R_ten K_ord ν +
          (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad) * ‖f‖) ∧
      (∀ f : V, T f ≠ 0 → f ≠ 0 →
        Real.log (‖T f‖ / ‖f‖) ≤
          stirlingNormFunctional D hD ιK R_ten K_ord ν +
            (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad) ∧
      (0 ≤ C_rem → ‖T‖ ≤
        Real.exp (stirlingNormFunctional D hD ιK R_ten K_ord ν +
          (C_rem + 1) * polydiscStirlingError ιK R_ten K_ord ν rad)) := by
  have hsand := normMain_stirling_cauchy_sharp_sandwich D hD ιK hR hK hν_pos hrad
  have hdom := tensorStirlingDefect_pos_and_le_cauchyRemainder ιK hR hK hν_pos hrad
  have hlog_le : archJetLogNormUpper D hD ιK R_ten K_ord ν rad C_rem ≤
      stirlingNormFunctional D hD ιK R_ten K_ord ν +
        (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    unfold archJetLogNormUpper
    linarith [hsand.2.1]
  have hexp_le : cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem ≤
      Real.exp (stirlingNormFunctional D hD ιK R_ten K_ord ν +
        (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad) :=
    Real.exp_le_exp.mpr hlog_le
  have hT_exp : ‖T‖ ≤
      Real.exp (stirlingNormFunctional D hD ιK R_ten K_ord ν +
        (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad) :=
    hT.trans hexp_le
  refine ⟨fun f ↦ (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hT_exp (norm_nonneg f)),
    fun f hTf hf ↦ ?_, fun hC ↦ ?_⟩
  · have hTf_pos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hdiv_le : ‖T f‖ / ‖f‖ ≤
        Real.exp (stirlingNormFunctional D hD ιK R_ten K_ord ν +
          (C_rem + 1) * cauchyTaylorRemainder ιK R_ten K_ord ν rad) :=
      (div_le_iff₀ hf_pos).mpr
        ((T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hT_exp hf_pos.le))
    have hlog := Real.log_le_log (div_pos hTf_pos hf_pos) hdiv_le
    rwa [Real.log_exp] at hlog
  · have hstep : archJetLogNormUpper D hD ιK R_ten K_ord ν rad C_rem ≤
        stirlingNormFunctional D hD ιK R_ten K_ord ν +
          (C_rem + 1) * polydiscStirlingError ιK R_ten K_ord ν rad := by
      have hc_le_err := hdom.2.2.2.2.2
      nlinarith [hlog_le]
    exact hT.trans (Real.exp_le_exp.mpr hstep)

end UnitaryBallOperatorNormBound

/-! ### 4. CM-Orbit Invariance, Tensor Scaling, and Eisenstein–Stirling Matching -/

section OrbitInvarianceAndEisensteinMatch

private theorem sum_cmSet_inv_left_eq.{u, v} {K E : Type u} {M : Type v} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] [AddCommMonoid M] (ιK : K →ₐ[ℚ] E)
    {w : E ≃ₐ[ℚ] E} (hw : w ∈ cmInflatedSubgroup ιK) (f : (E ≃ₐ[ℚ] E) → M) :
    ∑ σ ∈ cmSet ιK, f (w⁻¹ * σ) = ∑ τ ∈ cmSet ιK, f τ := by
  refine Finset.sum_bij (fun σ _ ↦ w⁻¹ * σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro σ hσ
    exact (mem_cmSet ιK _).mpr
      ((cmInflatedSubgroup ιK).mul_mem ((cmInflatedSubgroup ιK).inv_mem hw)
        ((mem_cmSet ιK σ).mp hσ))
  · intro σ₁ _ σ₂ _ heq
    exact mul_left_cancel heq
  · intro τ hτ
    exact ⟨w * τ, (mem_cmSet ιK _).mpr
      ((cmInflatedSubgroup ιK).mul_mem hw ((mem_cmSet ιK τ).mp hτ)), inv_mul_cancel_left w τ⟩

/-- **CM-Reflex-Subgroup Orbit Invariance of All Archimedean Jet Functionals**: for every
`w ∈ cmInflatedSubgroup ιK`, left translation `σ ↦ w⁻¹ * σ` of `ν` and `rad` leaves
`archJetLogNormMain`, `normMain`, `stirlingNormFunctional`, `cauchyTaylorRemainder`,
`bergmanCurvatureScale`, and `cmJetArchOpNormBound` strictly invariant (an unconditional finite-sum
bijection reindexing over `cmSet ιK`). -/
theorem archJet_shift_inv.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) (C_rem : ℝ)
    {w : E ≃ₐ[ℚ] E} (hw : w ∈ cmInflatedSubgroup ιK) :
    archJetLogNormMain D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
        archJetLogNormMain D hD ιK R_ten K_ord ν ∧
      normMain D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
        normMain D hD ιK R_ten K_ord ν ∧
      stirlingNormFunctional D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
        stirlingNormFunctional D hD ιK R_ten K_ord ν ∧
      cauchyTaylorRemainder ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) (fun σ ↦ rad (w⁻¹ * σ)) =
        cauchyTaylorRemainder ιK R_ten K_ord ν rad ∧
      bergmanCurvatureScale ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) (fun σ ↦ rad (w⁻¹ * σ)) =
        bergmanCurvatureScale ιK R_ten K_ord ν rad ∧
      cmJetArchOpNormBound D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ))
          (fun σ ↦ rad (w⁻¹ * σ)) C_rem =
        cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem := by
  have hmain : archJetLogNormMain D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
      archJetLogNormMain D hD ιK R_ten K_ord ν := by
    unfold archJetLogNormMain
    rw [sum_cmSet_inv_left_eq ιK hw (fun σ ↦
      Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))))]
  have hnorm : normMain D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
      normMain D hD ιK R_ten K_ord ν := by
    rw [← archJetLogNormMain_div_eq_normMain, ← archJetLogNormMain_div_eq_normMain, hmain]
  have hstir : stirlingNormFunctional D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
      stirlingNormFunctional D hD ιK R_ten K_ord ν := by
    rw [stirlingNormFunctional_def, stirlingNormFunctional_def]
    rw [sum_cmSet_inv_left_eq ιK hw (fun σ ↦ Real.log ((ν σ : ℝ) / (R_ten : ℝ)))]
  have hcauchy :
      cauchyTaylorRemainder ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) (fun σ ↦ rad (w⁻¹ * σ)) =
        cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    rw [cauchyTaylorRemainder_def, cauchyTaylorRemainder_def]
    change ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
        (((ν (w⁻¹ * σ) : ℝ) / (R_ten : ℝ)) +
          (1 - (rad (w⁻¹ * σ)) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad (w⁻¹ * σ)) =
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
        (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad σ)
    rw [sum_cmSet_inv_left_eq ιK hw (fun σ ↦
      (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogWeight (rad σ))]
  have hberg :
      bergmanCurvatureScale ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ)) (fun σ ↦ rad (w⁻¹ * σ)) =
        bergmanCurvatureScale ιK R_ten K_ord ν rad := by
    rw [bergmanCurvatureScale_def, bergmanCurvatureScale_def, hcauchy]
    congr 1
    change ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad (w⁻¹ * σ))) =
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ))
    rw [sum_cmSet_inv_left_eq ιK hw (fun σ ↦
      ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ)))]
  have hop : cmJetArchOpNormBound D hD ιK R_ten K_ord (fun σ ↦ ν (w⁻¹ * σ))
      (fun σ ↦ rad (w⁻¹ * σ)) C_rem = cmJetArchOpNormBound D hD ιK R_ten K_ord ν rad C_rem := by
    unfold cmJetArchOpNormBound archJetLogNormUpper
    rw [hnorm, hcauchy]
  exact ⟨hmain, hnorm, hstir, hcauchy, hberg, hop⟩

/-- **Unified Eisenstein–Stirling–Cauchy–Bergman Archimedean Matching**: combines
`EisensteinStirlingMatch.abs_normRepCycleSum_div_sub_stirling_le` with the sharp unit-constant
sandwich `normMain_stirling_cauchy_sharp_sandwich` to bound `|normRepCycleSum / R_ten - normMain|`
directly by a single Bergman–Cauchy geometric-mean envelope. -/
theorem abs_normRepCycleSum_div_sub_normMain_le.{u}
    {K E : Type u} [Field K] [NumberField K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ))
    (ιK : K →ₐ[ℚ] E) (hunram : IsCMUnramifiedExtension E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (archHeight : ℝ)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1)
    {N_lvl : ℕ} (hN_lvl : 1 ≤ N_lvl)
    (hdisc_dvd : (NumberField.discr E).natAbs ∣ N_lvl)
    (hcol_dom : 1 ≤ archColmezQuadScale ιK H_sub archHeight N_lvl ∧
      (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      |(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re| ≤
        archColmezQuadScale ιK H_sub archHeight N_lvl)) :
    |normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν| ≤
        cauchyTaylorRemainder ιK R_ten K_ord ν rad +
          160 * ((N_lvl : ℝ) ^ 2 * archColmezQuadScale ιK H_sub archHeight N_lvl) *
            Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
              bergmanCurvatureScale ιK R_ten K_ord ν rad) ∧
      |normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν| ≤
        (1 + 160 * ((N_lvl : ℝ) ^ 2 * archColmezQuadScale ιK H_sub archHeight N_lvl)) *
          Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
  have hK : 1 ≤ K_ord := hR.trans hRK
  have heis := abs_normRepCycleSum_div_sub_stirling_le hD hodd hdiscr ιK hunram hH_sub archHeight
    hR hRK hν_pos hrad hN_lvl hdisc_dvd hcol_dom
  have hsand := normMain_stirling_cauchy_sharp_sandwich D hD ιK hR hK hν_pos hrad
  have hdom := tensorStirlingDefect_pos_and_le_cauchyRemainder ιK hR hK hν_pos hrad
  have hc_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    hdom.1.le.trans (hdom.2.1.trans (hdom.2.2.1.trans hdom.2.2.2.1))
  have hc_le_bs :
      cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤ bergmanCurvatureScale ιK R_ten K_ord ν rad :=
    hdom.2.2.2.2.1
  have hdiff_le :
      |normMain D hD ιK R_ten K_ord ν - stirlingNormFunctional D hD ιK R_ten K_ord ν| ≤
        cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    rw [abs_of_nonneg (by linarith [hdom.1, hsand.1])]
    linarith [hsand.2.1]
  have htri :
      |normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν| ≤
        cauchyTaylorRemainder ιK R_ten K_ord ν rad +
          160 * ((N_lvl : ℝ) ^ 2 * archColmezQuadScale ιK H_sub archHeight N_lvl) *
            Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
              bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
    have hsplit :
        normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν =
          (normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) -
              stirlingNormFunctional D hD ιK R_ten K_ord ν) -
            (normMain D hD ιK R_ten K_ord ν - stirlingNormFunctional D hD ιK R_ten K_ord ν) := by
      ring
    rw [hsplit]
    linarith [abs_sub
      (normRepCycleSum D hD ιK K_ord K_ord ν / (R_ten : ℝ) -
        stirlingNormFunctional D hD ιK R_ten K_ord ν)
      (normMain D hD ιK R_ten K_ord ν - stirlingNormFunctional D hD ιK R_ten K_ord ν)]
  have hc_le_sqrt :
      cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤
        Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
          bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
    calc cauchyTaylorRemainder ιK R_ten K_ord ν rad
        = Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            cauchyTaylorRemainder ιK R_ten K_ord ν rad) := (Real.sqrt_mul_self hc_nn).symm
      _ ≤ Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc_le_bs hc_nn)
  exact ⟨htri, by linarith⟩

/-- **Joint Tensor-Power Scaling Sandwich**: under simultaneous scaling
`(c * R_ten, c * K_ord, c • ν)` (`1 ≤ c, R_ten, K_ord`), `normMain` stays trapped between
`stirlingNormFunctional + (c * R_ten)⁻¹` and
`stirlingNormFunctional + (1 + log (c * K_ord)) / (c * R_ten)`. -/
theorem cmJetArchOpNormBound_scale_sandwich.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {c R_ten K_ord : ℕ} (hc : 1 ≤ c) (hR : 1 ≤ R_ten) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν + ((c * R_ten : ℕ) : ℝ)⁻¹ ≤
        normMain D hD ιK (c * R_ten) (c * K_ord) (fun σ ↦ c * ν σ) ∧
      normMain D hD ιK (c * R_ten) (c * K_ord) (fun σ ↦ c * ν σ) ≤
        stirlingNormFunctional D hD ιK R_ten K_ord ν +
          (1 + Real.log ((c * K_ord : ℕ) : ℝ)) / ((c * R_ten : ℕ) : ℝ) := by
  have hcR : 1 ≤ c * R_ten := Nat.mul_pos hc hR
  have hcK : 1 ≤ c * K_ord := Nat.mul_pos hc hK
  have hcν : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ c * ν σ :=
    fun σ hσ ↦ Nat.mul_pos hc (hν_pos σ hσ)
  have hsub := normMain_eq_stirling_add_defect D hD ιK hcR (c * K_ord) hcν
  rw [stirlingNormFunctional_scale_inv D hD ιK hc R_ten K_ord ν] at hsub
  have hlo := inv_le_tensorStirlingDefect hcR hcK
  have hhi : tensorStirlingDefect (c * R_ten) (c * K_ord) ≤
      (1 + Real.log ((c * K_ord : ℕ) : ℝ)) / ((c * R_ten : ℕ) : ℝ) := by
    rw [tensorStirlingDefect_def, stirlingFactorialDefect_def]
    exact div_le_div_of_nonneg_right (stirling_log_rem_le_one_add_log hcK)
      (Nat.cast_nonneg (c * R_ten))
  exact ⟨by linarith, by linarith⟩

end OrbitInvarianceAndEisensteinMatch

/-! ### 5. Concrete `0`-Binder Non-Vacuity Witnesses -/

section NonVacuity

/-- Witness 1 (`0`-binder): on `QuadNeg3 ↪ CyclotomicField 12 ℚ` (`D = 3`), verifies exact
Siegel-weight independence (`R_ten = 5` vs. `R_ten = 1`), closed polydisc remainder evaluation at
`(R_ten, K_ord, r) = (2, 4, 1 / 2)`, and the sharp unit-constant Stirling–Cauchy–Bergman sandwich.
-/
private example :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ := quadNeg3ToCyclotomicTwelve
    archJetLogNormMain 3 hD3 ιK 5 2 (fun _ ↦ 1) = archJetLogNormMain 3 hD3 ιK 1 2 (fun _ ↦ 1) ∧
      cauchyTaylorRemainder ιK 2 4 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) =
        2 * (1 - Real.log (3 / 4 : ℝ)) ∧
      stirlingNormFunctional 3 hD3 ιK 2 4 (fun _ ↦ 1) + (2 : ℝ)⁻¹ ≤
        normMain 3 hD3 ιK 2 4 (fun _ ↦ 1) ∧
      normMain 3 hD3 ιK 2 4 (fun _ ↦ 1) ≤
        stirlingNormFunctional 3 hD3 ιK 2 4 (fun _ ↦ 1) +
          cauchyTaylorRemainder ιK 2 4 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) := by
  set hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  set ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ := quadNeg3ToCyclotomicTwelve
  have hind := archJetLogNormMain_indep_tensorRank 3 hD3 ιK
    (R₁ := 5) (R₂ := 1) (by norm_num) le_rfl 2 (ν := fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  have hcauchy : cauchyTaylorRemainder ιK 2 4 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) =
      2 * (1 - Real.log (3 / 4 : ℝ)) := by
    rw [cauchyTaylorRemainder_const, bergmanLogWeight_def]
    norm_num
  have hsand := normMain_stirling_cauchy_sharp_sandwich 3 hD3 ιK
    (R_ten := 2) (K_ord := 4) (by norm_num) (by norm_num)
    (ν := fun _ ↦ 1) (fun _ _ ↦ le_rfl) (rad := fun _ ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
  exact ⟨hind, hcauchy, by simpa using hsand.1, hsand.2.1⟩


end NonVacuity

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetArchimedeanNorm
