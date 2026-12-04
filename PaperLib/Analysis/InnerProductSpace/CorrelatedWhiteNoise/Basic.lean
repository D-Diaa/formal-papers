/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Correlated White Noise, Two-Dimensional State Vectors, and Multiplicative-Noise Riccati Operators

This module develops foundational constructions and identities for discrete-time stochastic
linear-quadratic systems driven by correlated unit-variance white noise, proved under standard Lean
axioms:

1. **Correlated white noise (`PaperLib.ProbabilityTheory.CorrelatedWhiteNoise`)**: a pair
   `(wX, wY)` of zero-mean, unit-variance `L²` random variables on a probability space
   `(Ω, volume)` with cross-correlation `E[wX * wY] = rho`, together with the Cauchy--Schwarz
   sharpness bound `rho ^ 2 ≤ 1`, the standard bivariate Gaussian product space
   `PaperLib.ProbabilityTheory.StdGaussianPair`, the explicit Cholesky construction
   `PaperLib.ProbabilityTheory.correlatedWhiteNoiseStd`, and the exact existence characterization
   `PaperLib.ProbabilityTheory.exists_correlatedWhiteNoise_iff`.
2. **Two-by-two matrices and two-dimensional Euclidean state vectors
   (`PaperLib.InnerProductSpace.mat2`, `PaperLib.InnerProductSpace.stateVec`)**: coordinate and
   symmetry APIs together with the explicit quadratic-form expansion
   `PaperLib.InnerProductSpace.inner_matrix_stateVec`.
3. **Multiplicative-noise two-state LQ control and backward Riccati operators
   (`PaperLib.ProbabilityTheory.LQControlParameters`)**: controlled and exogenous one-step linear
   dynamics (`nextX`, `nextY`) and the symmetrized backward Riccati operators (`riccatiF`,
   `riccatiH`, `riccatiG`, `riccatiStep`, `riccatiMatrix`) with full coordinate, symmetry, and
   recursion APIs.

## Main definitions

* `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise`: carrier of a zero-mean, unit-variance `L²`
  white-noise pair with cross-correlation `rho`.
* `PaperLib.ProbabilityTheory.StdGaussianPair`: sample space `ℝ × ℝ` equipped with the independent
  standard bivariate Gaussian product measure `Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)`.
* `PaperLib.ProbabilityTheory.correlatedWhiteNoiseStd`: explicit Cholesky realization on
  `PaperLib.ProbabilityTheory.StdGaussianPair` for any `rho ^ 2 ≤ 1`.
* `PaperLib.InnerProductSpace.mat2`, `PaperLib.InnerProductSpace.stateVec`: `2 × 2` matrix
  constructor and `2`-dimensional Euclidean state vector `(x, y)' ∈ EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.ProbabilityTheory.LQControlParameters`,
  `PaperLib.ProbabilityTheory.LQControlParameters.nextX`,
  `PaperLib.ProbabilityTheory.LQControlParameters.nextY`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiF`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiH`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiG`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiStep`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiMatrix`: two-state multiplicative-noise LQ
  control parameters, state transitions, and symmetric backward Riccati recursion.

## Main results

* `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.integrable_wX`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.integrable_wY`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.integrable_wX_sq`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.integrable_wY_sq`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.integrable_wX_mul_wY`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.integral_linear_comb_sq`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.sq_le_one`,
  `PaperLib.ProbabilityTheory.CorrelatedWhiteNoise.mem_Icc`: moment integrability, quadratic-form
  second moment, and Cauchy--Schwarz bound `rho ∈ [-1, 1]`.
* `PaperLib.ProbabilityTheory.volume_stdGaussianPair`,
  `PaperLib.ProbabilityTheory.correlatedWhiteNoiseStd_wX`,
  `PaperLib.ProbabilityTheory.correlatedWhiteNoiseStd_wY`,
  `PaperLib.ProbabilityTheory.nonempty_correlatedWhiteNoiseStd`,
  `PaperLib.ProbabilityTheory.exists_correlatedWhiteNoise`,
  `PaperLib.ProbabilityTheory.exists_correlatedWhiteNoise_iff`: Cholesky coordinate projections and
  exact existence characterization on `[-1, 1]`.
* `PaperLib.InnerProductSpace.mat2_00`, `PaperLib.InnerProductSpace.mat2_01`,
  `PaperLib.InnerProductSpace.mat2_10`, `PaperLib.InnerProductSpace.mat2_11`,
  `PaperLib.InnerProductSpace.mat2_isSymm`, `PaperLib.InnerProductSpace.stateVec_def`,
  `PaperLib.InnerProductSpace.stateVec_0`, `PaperLib.InnerProductSpace.stateVec_1`,
  `PaperLib.InnerProductSpace.inner_matrix_stateVec`: coordinate, symmetry, and quadratic-form
  identities.
* `PaperLib.ProbabilityTheory.LQControlParameters.nextX_def`,
  `PaperLib.ProbabilityTheory.LQControlParameters.nextY_def`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiF_00`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiF_01`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiF_10`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiF_11`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiH_0`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiH_1`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiG_eq`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiG_apply`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiStep_def`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiF_isSymm`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiG_isSymm`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiStep_isSymm`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiMatrix_of_le`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiMatrix_terminal`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiMatrix_step`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiMatrix_isSymm_of_lt`,
  `PaperLib.ProbabilityTheory.LQControlParameters.riccatiMatrix_isSymm`: coordinate, symmetry, and
  backward recursion properties of the Riccati operators.

## References

* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapter 4; Appendix A.5, ISBN 978-0-521-83378-3.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Springer Nature
  Switzerland 99, Chapters 1–5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Springer, Chapters 6–7, ISBN
  978-3-031-41025-3.

## Tags

correlated white noise, Gaussian distribution, Cholesky factorization, quadratic form,
Riccati operator, linear-quadratic control
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace PaperLib

/-! ### 1. Correlated White Noise and Standard Gaussian Product Realization -/

namespace ProbabilityTheory

/-- One-period correlated unit-variance white noise pair `(wX, wY)` on a probability space
`(Ω, volume)` with cross-correlation `E[wX * wY] = rho`. -/
@[ext]
structure CorrelatedWhiteNoise (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (rho : ℝ) where
  /-- First unit-variance noise component. -/
  wX : Ω → ℝ
  /-- Second unit-variance noise component. -/
  wY : Ω → ℝ
  /-- Square-integrability of `wX`. -/
  memLp_wX : MemLp wX 2 volume
  /-- Square-integrability of `wY`. -/
  memLp_wY : MemLp wY 2 volume
  /-- Zero mean of `wX`. -/
  mean_wX : ∫ ω, wX ω = 0
  /-- Zero mean of `wY`. -/
  mean_wY : ∫ ω, wY ω = 0
  /-- Unit variance of `wX`. -/
  secondMoment_wX : ∫ ω, (wX ω) ^ 2 = 1
  /-- Unit variance of `wY`. -/
  secondMoment_wY : ∫ ω, (wY ω) ^ 2 = 1
  /-- Cross-correlation `E[wX * wY] = rho`. -/
  corr_wX_wY : ∫ ω, wX ω * wY ω = rho

namespace CorrelatedWhiteNoise

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] {rho : ℝ}

/-- Integrability of the first component `wX`. -/
theorem integrable_wX (noise : CorrelatedWhiteNoise Ω rho) : Integrable noise.wX volume :=
  noise.memLp_wX.integrable one_le_two

/-- Integrability of the second component `wY`. -/
theorem integrable_wY (noise : CorrelatedWhiteNoise Ω rho) : Integrable noise.wY volume :=
  noise.memLp_wY.integrable one_le_two

/-- Integrability of `wX ^ 2`. -/
theorem integrable_wX_sq (noise : CorrelatedWhiteNoise Ω rho) :
    Integrable (fun ω ↦ (noise.wX ω) ^ 2) volume :=
  noise.memLp_wX.integrable_sq

/-- Integrability of `wY ^ 2`. -/
theorem integrable_wY_sq (noise : CorrelatedWhiteNoise Ω rho) :
    Integrable (fun ω ↦ (noise.wY ω) ^ 2) volume :=
  noise.memLp_wY.integrable_sq

/-- Integrability of the cross-product `wX * wY`. -/
theorem integrable_wX_mul_wY (noise : CorrelatedWhiteNoise Ω rho) :
    Integrable (fun ω ↦ noise.wX ω * noise.wY ω) volume :=
  noise.memLp_wX.integrable_mul noise.memLp_wY

/-- Second moment of any linear combination `a * wX + b * wY` of correlated white noises. -/
theorem integral_linear_comb_sq (noise : CorrelatedWhiteNoise Ω rho) (a b : ℝ) :
    (∫ ω, (a * noise.wX ω + b * noise.wY ω) ^ 2) = a ^ 2 + 2 * rho * a * b + b ^ 2 := by
  have hpt : (fun ω ↦ (a * noise.wX ω + b * noise.wY ω) ^ 2) =
      fun ω ↦ (a ^ 2 * (noise.wX ω) ^ 2 + 2 * a * b * (noise.wX ω * noise.wY ω)) +
        b ^ 2 * (noise.wY ω) ^ 2 :=
    funext fun ω ↦ by ring
  have hiAB : Integrable
      (fun ω ↦ a ^ 2 * (noise.wX ω) ^ 2 + 2 * a * b * (noise.wX ω * noise.wY ω)) volume :=
    (noise.integrable_wX_sq.const_mul (a ^ 2)).add
      (noise.integrable_wX_mul_wY.const_mul (2 * a * b))
  rw [hpt, integral_add hiAB (noise.integrable_wY_sq.const_mul (b ^ 2)),
    integral_add (noise.integrable_wX_sq.const_mul (a ^ 2))
      (noise.integrable_wX_mul_wY.const_mul (2 * a * b)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    noise.secondMoment_wX, noise.corr_wX_wY, noise.secondMoment_wY]
  ring

/-- Cauchy--Schwarz bound: any realizable cross-correlation satisfies `rho ^ 2 ≤ 1`. -/
theorem sq_le_one (noise : CorrelatedWhiteNoise Ω rho) : rho ^ 2 ≤ 1 := by
  have hnn : 0 ≤ ∫ ω, ((-rho) * noise.wX ω + 1 * noise.wY ω) ^ 2 :=
    integral_nonneg fun ω ↦ sq_nonneg _
  rw [noise.integral_linear_comb_sq (-rho) 1] at hnn
  linarith

/-- Any realizable cross-correlation lies in the closed interval `[-1, 1]`. -/
theorem mem_Icc (noise : CorrelatedWhiteNoise Ω rho) : rho ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp ((sq_le_one_iff_abs_le_one rho).mp noise.sq_le_one)

end CorrelatedWhiteNoise

/-- Sample space `ℝ × ℝ` equipped with the independent standard bivariate Gaussian product
measure `Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)`. -/
@[expose] def StdGaussianPair : Type := ℝ × ℝ

instance instMeasureSpaceStdGaussianPair : MeasureSpace StdGaussianPair where
  toMeasurableSpace := inferInstanceAs (MeasurableSpace (ℝ × ℝ))
  volume := Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

instance instIsProbabilityMeasureStdGaussianPair :
    IsProbabilityMeasure (volume : Measure StdGaussianPair) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)))

/-- Volume measure on `StdGaussianPair` is the product of two standard normal laws. -/
theorem volume_stdGaussianPair :
    (volume : Measure StdGaussianPair) = Measure.prod (gaussianReal 0 1) (gaussianReal 0 1) :=
  rfl

/-- Explicit Cholesky construction `wX(p) = p.1`, `wY(p) = rho * p.1 + √(1 - rho^2) * p.2` on
`ℝ × ℝ` with `Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)` for any `rho ^ 2 ≤ 1`. -/
def correlatedWhiteNoiseStd (rho : ℝ) (hrho : rho ^ 2 ≤ 1) :
    CorrelatedWhiteNoise StdGaussianPair rho := by
  set μ₁ : Measure ℝ := gaussianReal 0 1
  have h2_id : MemLp (id : ℝ → ℝ) 2 μ₁ := memLp_id_gaussianReal 2
  have h2_fst : MemLp (fun q : StdGaussianPair ↦ Prod.fst q) 2 volume :=
    h2_id.comp_measurePreserving
      (measurePreserving_fst : MeasurePreserving Prod.fst (μ₁.prod μ₁) μ₁)
  have h2_snd : MemLp (fun q : StdGaussianPair ↦ Prod.snd q) 2 volume :=
    h2_id.comp_measurePreserving
      (measurePreserving_snd : MeasurePreserving Prod.snd (μ₁.prod μ₁) μ₁)
  set s : ℝ := Real.sqrt (1 - rho ^ 2)
  have hfst : ∀ f : ℝ → ℝ, (∫ q : ℝ × ℝ, f q.1 ∂(μ₁.prod μ₁)) = ∫ x, f x ∂μ₁ := fun f ↦ by
    have h : (fun q : ℝ × ℝ ↦ f q.1) = fun q ↦ f q.1 * (1 : ℝ) := funext fun q ↦ (mul_one _).symm
    rw [h, integral_prod_mul f (fun _ : ℝ ↦ (1 : ℝ)), integral_const, probReal_univ, one_smul,
      mul_one]
  have hsnd : ∀ g : ℝ → ℝ, (∫ q : ℝ × ℝ, g q.2 ∂(μ₁.prod μ₁)) = ∫ y, g y ∂μ₁ := fun g ↦ by
    have h : (fun q : ℝ × ℝ ↦ g q.2) = fun q ↦ (1 : ℝ) * g q.2 := funext fun q ↦ (one_mul _).symm
    rw [h, integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) g, integral_const, probReal_univ, one_smul,
      one_mul]
  have hmean_fst : (∫ q : StdGaussianPair, Prod.fst q) = 0 := by
    change (∫ q : ℝ × ℝ, q.1 ∂(μ₁.prod μ₁)) = 0
    rw [hfst (fun x ↦ x), integral_id_gaussianReal]
  have hmean_snd : (∫ q : StdGaussianPair, Prod.snd q) = 0 := by
    change (∫ q : ℝ × ℝ, q.2 ∂(μ₁.prod μ₁)) = 0
    rw [hsnd (fun y ↦ y), integral_id_gaussianReal]
  have hsq_id : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hsq_fst : (∫ q : StdGaussianPair, (Prod.fst q) ^ 2) = 1 := by
    change (∫ q : ℝ × ℝ, q.1 ^ 2 ∂(μ₁.prod μ₁)) = 1
    rw [hfst (fun x ↦ x ^ 2), hsq_id]
  have hsq_snd : (∫ q : StdGaussianPair, (Prod.snd q) ^ 2) = 1 := by
    change (∫ q : ℝ × ℝ, q.2 ^ 2 ∂(μ₁.prod μ₁)) = 1
    rw [hsnd (fun y ↦ y ^ 2), hsq_id]
  have hprod : (∫ q : StdGaussianPair, Prod.fst q * Prod.snd q) = 0 := by
    change (∫ q : ℝ × ℝ, q.1 * q.2 ∂(μ₁.prod μ₁)) = 0
    rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_id_gaussianReal, mul_zero]
  have hmean_wY : (∫ q : StdGaussianPair, rho * Prod.fst q + s * Prod.snd q) = 0 := by
    rw [integral_add ((h2_fst.integrable one_le_two).const_mul rho)
        ((h2_snd.integrable one_le_two).const_mul s),
      integral_const_mul, integral_const_mul, hmean_fst, hmean_snd, mul_zero, mul_zero, add_zero]
  have hint_sq1 : Integrable (fun q : StdGaussianPair ↦ (Prod.fst q) ^ 2) volume :=
    h2_fst.integrable_sq
  have hint_prod : Integrable (fun q : StdGaussianPair ↦ Prod.fst q * Prod.snd q) volume :=
    h2_fst.integrable_mul h2_snd
  have hsq_wY : (∫ q : StdGaussianPair, (rho * Prod.fst q + s * Prod.snd q) ^ 2) = 1 := by
    have hpt : (fun q : StdGaussianPair ↦ (rho * Prod.fst q + s * Prod.snd q) ^ 2) =
        fun q : StdGaussianPair ↦ (rho ^ 2 * (Prod.fst q) ^ 2 +
          2 * rho * s * (Prod.fst q * Prod.snd q)) + s ^ 2 * (Prod.snd q) ^ 2 :=
      funext fun q : StdGaussianPair ↦ by ring
    have hiAB : Integrable (fun q : StdGaussianPair ↦
        rho ^ 2 * (Prod.fst q) ^ 2 + 2 * rho * s * (Prod.fst q * Prod.snd q)) volume :=
      (hint_sq1.const_mul (rho ^ 2)).add (hint_prod.const_mul (2 * rho * s))
    rw [hpt, integral_add hiAB (h2_snd.integrable_sq.const_mul (s ^ 2)),
      integral_add (hint_sq1.const_mul (rho ^ 2)) (hint_prod.const_mul (2 * rho * s)),
      integral_const_mul, integral_const_mul, integral_const_mul, hsq_fst, hprod, hsq_snd]
    have hs2 : s ^ 2 = 1 - rho ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrho)
    linarith
  have hcorr : (∫ q : StdGaussianPair, Prod.fst q * (rho * Prod.fst q + s * Prod.snd q)) =
      rho := by
    have hpt : (fun q : StdGaussianPair ↦ Prod.fst q * (rho * Prod.fst q + s * Prod.snd q)) =
        fun q : StdGaussianPair ↦ rho * (Prod.fst q) ^ 2 + s * (Prod.fst q * Prod.snd q) :=
      funext fun q : StdGaussianPair ↦ by ring
    rw [hpt, integral_add (hint_sq1.const_mul rho) (hint_prod.const_mul s),
      integral_const_mul, integral_const_mul, hsq_fst, hprod]
    ring
  exact
    { wX := fun q ↦ Prod.fst q
      wY := fun q ↦ rho * Prod.fst q + s * Prod.snd q
      memLp_wX := h2_fst
      memLp_wY := (h2_fst.const_mul rho).add (h2_snd.const_mul s)
      mean_wX := hmean_fst
      mean_wY := hmean_wY
      secondMoment_wX := hsq_fst
      secondMoment_wY := hsq_wY
      corr_wX_wY := hcorr }

/-- First coordinate projection of `correlatedWhiteNoiseStd`. -/
@[simp] theorem correlatedWhiteNoiseStd_wX (rho : ℝ) (hrho : rho ^ 2 ≤ 1)
    (q : StdGaussianPair) :
    (correlatedWhiteNoiseStd rho hrho).wX q = Prod.fst q := by rfl

/-- Second coordinate projection of `correlatedWhiteNoiseStd`. -/
@[simp] theorem correlatedWhiteNoiseStd_wY (rho : ℝ) (hrho : rho ^ 2 ≤ 1)
    (q : StdGaussianPair) :
    (correlatedWhiteNoiseStd rho hrho).wY q =
      rho * Prod.fst q + Real.sqrt (1 - rho ^ 2) * Prod.snd q := by rfl

/-- Nonemptiness of correlated white noise on `StdGaussianPair` for every `rho ∈ [-1, 1]`. -/
theorem nonempty_correlatedWhiteNoiseStd {rho : ℝ} (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    Nonempty (CorrelatedWhiteNoise StdGaussianPair rho) :=
  ⟨correlatedWhiteNoiseStd rho ((sq_le_one_iff_abs_le_one rho).mpr (abs_le.mpr hrho))⟩

/-- Existence of a probability space carrying a correlated white noise pair for every
`rho ∈ [-1, 1]`. -/
theorem exists_correlatedWhiteNoise {rho : ℝ} (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (volume : Measure Ω)),
      Nonempty (CorrelatedWhiteNoise Ω rho) :=
  ⟨StdGaussianPair, inferInstance, inferInstance, nonempty_correlatedWhiteNoiseStd hrho⟩

/-- Exact characterization: a probability space carrying a correlated white noise pair with
cross-correlation `rho` exists if and only if `rho ∈ [-1, 1]`. -/
theorem exists_correlatedWhiteNoise_iff {rho : ℝ} :
    (∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (volume : Measure Ω)),
      Nonempty (CorrelatedWhiteNoise Ω rho)) ↔ rho ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨fun ⟨_, _, _, ⟨noise⟩⟩ ↦ noise.mem_Icc, exists_correlatedWhiteNoise⟩

end ProbabilityTheory

/-! ### 2. Two-by-Two Matrices and Two-Dimensional Euclidean State Vectors -/

namespace InnerProductSpace

/-- Construct a `2 × 2` matrix from its four scalar entries `(a, b; c, d)`. -/
@[expose] def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Top-left entry of `mat2 a b c d`. -/
@[simp] theorem mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl

/-- Top-right entry of `mat2 a b c d`. -/
@[simp] theorem mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl

/-- Bottom-left entry of `mat2 a b c d`. -/
@[simp] theorem mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl

/-- Bottom-right entry of `mat2 a b c d`. -/
@[simp] theorem mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

/-- Any matrix `mat2 a b b d` with equal off-diagonal entries is symmetric. -/
theorem mat2_isSymm {R : Type*} (a b d : R) : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Two-dimensional state vector `(x, y)' ∈ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def stateVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y

/-- Definitional expansion of `PaperLib.InnerProductSpace.stateVec`. -/
theorem stateVec_def (x y : ℝ) :
    stateVec x y = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y := rfl

/-- First coordinate of `stateVec x y`. -/
@[simp] theorem stateVec_0 (x y : ℝ) : stateVec x y 0 = x := rfl

/-- Second coordinate of `stateVec x y`. -/
@[simp] theorem stateVec_1 (x y : ℝ) : stateVec x y 1 = y := rfl

/-- Coordinate expansion of `⟪stateVec x y, M.toEuclideanLin (stateVec x y)⟫` for any
`M : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem inner_matrix_stateVec (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    ⟪stateVec x y, M.toEuclideanLin (stateVec x y)⟫ =
      M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2 := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

end InnerProductSpace

/-! ### 3. Two-State Multiplicative-Noise LQ Control and Backward Riccati Operators -/

namespace ProbabilityTheory

/-- Parameters of a discrete-time two-dimensional state (controlled and exogenous scalar states)
and `m`-dimensional control exploratory linear-quadratic control problem over horizon `T` with
correlated multiplicative white noise. -/
@[ext]
structure LQControlParameters (m : ℕ) where
  /-- Number of discrete decision periods. -/
  T : ℕ
  /-- Deterministic drift coefficient on the controlled state `x_t`. -/
  A : ℝ
  /-- Control drift row vector `B ∈ ℝ^m`. -/
  B : EuclideanSpace ℝ (Fin m)
  /-- Multiplicative noise coefficient on `x_t`. -/
  C : ℝ
  /-- Control volatility row vector `D ∈ ℝ^m`. -/
  D : EuclideanSpace ℝ (Fin m)
  /-- Deterministic drift coefficient on the exogenous state `y_t`. -/
  aBar : ℝ
  /-- Multiplicative noise coefficient on `y_t`. -/
  cBar : ℝ
  /-- Cross-correlation `E[w_t^x w_t^y]` between state and exogenous noises. -/
  rho : ℝ
  /-- Entropy regularization temperature parameter `λ > 0`. -/
  lam : ℝ
  /-- Terminal quadratic cost matrix `Q_T ∈ ℝ^{2 × 2}`. -/
  QT : Matrix (Fin 2) (Fin 2) ℝ

namespace LQControlParameters

/-- One-period controlled state update for `x`:
`x_{t+1} = A x_t + ⟪B, u_t⟫ + (C x_t + ⟪D, u_t⟫) w_t^x`. -/
def nextX {m : ℕ} (p : LQControlParameters m) (x : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (wX : ℝ) : ℝ :=
  p.A * x + ⟪p.B, u⟫ + (p.C * x + ⟪p.D, u⟫) * wX

/-- Definitional expansion of `PaperLib.ProbabilityTheory.LQControlParameters.nextX`. -/
theorem nextX_def {m : ℕ} (p : LQControlParameters m) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (wX : ℝ) :
    p.nextX x u wX = p.A * x + ⟪p.B, u⟫ + (p.C * x + ⟪p.D, u⟫) * wX := by rfl

/-- One-period exogenous state update for `y`: `y_{t+1} = aBar y_t + cBar y_t w_t^y`. -/
def nextY {m : ℕ} (p : LQControlParameters m) (y : ℝ) (wY : ℝ) : ℝ :=
  p.aBar * y + p.cBar * y * wY

/-- Definitional expansion of `PaperLib.ProbabilityTheory.LQControlParameters.nextY`. -/
theorem nextY_def {m : ℕ} (p : LQControlParameters m) (y : ℝ) (wY : ℝ) :
    p.nextY y wY = p.aBar * y + p.cBar * y * wY := by rfl

/-- Symmetrized Riccati state-cost operator `F(P)` on arbitrary `2 × 2` matrices `P`, incorporating
the noise correlation factor `rho` on off-diagonals. -/
def riccatiF {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  InnerProductSpace.mat2 ((p.A ^ 2 + p.C ^ 2) * P 0 0)
    ((p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2))
    ((p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2))
    ((p.aBar ^ 2 + p.cBar ^ 2) * P 1 1)

/-- Symmetrized Riccati cross-term operator `H(P)` on arbitrary `2 × 2` matrices `P`. -/
def riccatiH {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then P 0 0 * (p.A * p.B j + p.C * p.D j)
    else ((P 0 1 + P 1 0) / 2) * (p.aBar * p.B j + p.rho * p.cBar * p.D j)

/-- Riccati control-cost operator `G(P)` on arbitrary `2 × 2` matrices `P`. -/
def riccatiG {m : ℕ} (p : LQControlParameters m) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  P 0 0 • (Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D)

/-- One-step backward Riccati map `F(P) - H(P) * G(P)⁻¹ * H(P)ᵀ`. -/
def riccatiStep {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  p.riccatiF P - p.riccatiH P * (p.riccatiG P)⁻¹ * Matrix.transpose (p.riccatiH P)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.LQControlParameters.riccatiStep`. -/
theorem riccatiStep_def {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiStep P =
      p.riccatiF P - p.riccatiH P * (p.riccatiG P)⁻¹ * Matrix.transpose (p.riccatiH P) := by rfl

/-- Backward Riccati sequence `P_t` defined by `riccatiStep` with terminal condition `P_T = p.QT`.
-/
def riccatiMatrix {m : ℕ} (p : LQControlParameters m) (t : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if p.T ≤ t then p.QT else p.riccatiStep (p.riccatiMatrix (t + 1))
termination_by p.T - t

/-- Top-left entry of `p.riccatiF P`. -/
@[simp] theorem riccatiF_00 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : p.riccatiF P 0 0 = (p.A ^ 2 + p.C ^ 2) * P 0 0 := by rfl

/-- Top-right entry of `p.riccatiF P`. -/
@[simp] theorem riccatiF_01 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiF P 0 1 =
      (p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2) := by rfl

/-- Bottom-left entry of `p.riccatiF P`. -/
@[simp] theorem riccatiF_10 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiF P 1 0 =
      (p.A * p.aBar + p.rho * p.C * p.cBar) * ((P 0 1 + P 1 0) / 2) := by rfl

/-- Bottom-right entry of `p.riccatiF P`. -/
@[simp] theorem riccatiF_11 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiF P 1 1 = (p.aBar ^ 2 + p.cBar ^ 2) * P 1 1 := by rfl

/-- First row of `p.riccatiH P`. -/
@[simp] theorem riccatiH_0 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiH P 0 = fun j ↦ P 0 0 * (p.A * p.B j + p.C * p.D j) := by rfl

/-- Second row of `p.riccatiH P`. -/
@[simp] theorem riccatiH_1 {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiH P 1 =
      fun j ↦ ((P 0 1 + P 1 0) / 2) * (p.aBar * p.B j + p.rho * p.cBar * p.D j) := by rfl

/-- Definitional expansion of `p.riccatiG P`. -/
theorem riccatiG_eq {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    p.riccatiG P = P 0 0 • (Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D) := by rfl

/-- Entrywise expansion of `p.riccatiG P`. -/
@[simp] theorem riccatiG_apply {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin m) :
    p.riccatiG P i j = P 0 0 * (p.B i * p.B j + p.D i * p.D j) := by
  simp [riccatiG, Matrix.vecMulVec_apply]

/-- `p.riccatiF P` is symmetric for every `2 × 2` matrix `P`. -/
theorem riccatiF_isSymm {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : (p.riccatiF P).IsSymm :=
  InnerProductSpace.mat2_isSymm _ _ _

/-- `p.riccatiG P` is symmetric for every `2 × 2` matrix `P`. -/
theorem riccatiG_isSymm {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : (p.riccatiG P).IsSymm :=
  Matrix.IsSymm.smul
    (Matrix.IsSymm.add (Matrix.transpose_vecMulVec p.B p.B)
      (Matrix.transpose_vecMulVec p.D p.D))
    (P 0 0)

/-- `p.riccatiStep P` is symmetric for every `2 × 2` matrix `P`. -/
theorem riccatiStep_isSymm {m : ℕ} (p : LQControlParameters m)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : (p.riccatiStep P).IsSymm := by
  refine (p.riccatiF_isSymm P).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (p.riccatiG_isSymm P).inv.eq, Matrix.mul_assoc]

/-- Terminal-range value of `p.riccatiMatrix t` when `p.T ≤ t`. -/
@[simp] theorem riccatiMatrix_of_le {m : ℕ} (p : LQControlParameters m) {t : ℕ}
    (ht : p.T ≤ t) : p.riccatiMatrix t = p.QT := by
  rw [riccatiMatrix]; simp [ht]

/-- Terminal value `p.riccatiMatrix p.T = p.QT`. -/
theorem riccatiMatrix_terminal {m : ℕ} (p : LQControlParameters m) :
    p.riccatiMatrix p.T = p.QT :=
  p.riccatiMatrix_of_le le_rfl

/-- One-step backward recursion for `p.riccatiMatrix t` when `t < p.T`. -/
theorem riccatiMatrix_step {m : ℕ} (p : LQControlParameters m) {t : ℕ} (ht : t < p.T) :
    p.riccatiMatrix t = p.riccatiStep (p.riccatiMatrix (t + 1)) := by
  rw [riccatiMatrix]; simp [not_le_of_gt ht]

/-- `p.riccatiMatrix t` is symmetric for every `t < p.T` unconditionally. -/
theorem riccatiMatrix_isSymm_of_lt {m : ℕ} (p : LQControlParameters m) {t : ℕ}
    (ht : t < p.T) : (p.riccatiMatrix t).IsSymm := by
  rw [p.riccatiMatrix_step ht]; exact p.riccatiStep_isSymm _

/-- `p.riccatiMatrix t` is symmetric for all `t : ℕ` whenever `p.QT` is symmetric. -/
theorem riccatiMatrix_isSymm {m : ℕ} (p : LQControlParameters m)
    (hQT : p.QT.IsSymm) (t : ℕ) : (p.riccatiMatrix t).IsSymm :=
  if ht : t < p.T then p.riccatiMatrix_isSymm_of_lt ht
  else (p.riccatiMatrix_of_le (le_of_not_gt ht)) ▸ hQT

end LQControlParameters

example : Nonempty (CorrelatedWhiteNoise StdGaussianPair (1 / 2)) :=
  nonempty_correlatedWhiteNoiseStd ⟨by norm_num, by norm_num⟩

example :
    let p : LQControlParameters 1 :=
      { T := 1, A := 1, B := WithLp.toLp 2 (fun _ ↦ 1), C := 1,
        D := WithLp.toLp 2 (fun _ ↦ 1), aBar := 1, cBar := 1,
        rho := 1 / 2, lam := 1, QT := InnerProductSpace.mat2 1 0 0 1 }
    (p.riccatiMatrix 0).IsSymm :=
  LQControlParameters.riccatiMatrix_isSymm _ (InnerProductSpace.mat2_isSymm 1 0 1) 0

end ProbabilityTheory

end PaperLib
