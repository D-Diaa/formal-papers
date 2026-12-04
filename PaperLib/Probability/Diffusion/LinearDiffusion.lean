/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Process.TimeAverage

/-!
# Correlated Wiener Processes, Linear Diffusions, and Matrix-Valued Itô Integrals

This module develops finite-dimensional correlated Brownian motion, controlled linear additive-noise
diffusions, pathwise variation-of-constants Ornstein–Uhlenbeck flows, and matrix-valued Itô
integrals driven by independent filtered Brownian coordinates under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsCorrelatedWienerProcess`,
  `ProbabilityTheory.IsCorrelatedWienerProcess.isProbabilityMeasure`,
  `ProbabilityTheory.IsCorrelatedWienerProcess.indepFun_disjoint_increments`:
  filtered `S`-correlated Wiener processes on `n → ℝ` and independence of disjoint increments.
* `ProbabilityTheory.correlatedWienerFromIndep`,
  `ProbabilityTheory.correlatedWienerFromIndep_def`,
  `ProbabilityTheory.correlatedWienerFromIndep_apply`,
  `ProbabilityTheory.continuous_correlatedWienerFromIndep`,
  `ProbabilityTheory.isCorrelatedWienerProcess_correlatedWienerFromIndep`,
  `ProbabilityTheory.isCorrelatedWienerProcess_multiWiener`:
  construction of correlated Wiener processes `L *ᵥ B` from independent filtered Brownian motions
  and on canonical product Wiener space via `CFC.sqrt S`.
* `ProbabilityTheory.IsLinearDiffusionSolution`,
  `ProbabilityTheory.IsLinearDiffusionSolution.ae_eq_zero`:
  pathwise integral solutions of `dx_t = (A x_t + B u_t) dt + dW_t`.
* `ProbabilityTheory.linearDiffusionFlow`, `ProbabilityTheory.linearDiffusionFlow_def`,
  `ProbabilityTheory.linearDiffusionFlow_zero`, `ProbabilityTheory.continuous_linearDiffusionFlow`,
  `ProbabilityTheory.linearDiffusionFlow_integral_eq`,
  `ProbabilityTheory.isLinearDiffusionSolution_linearFeedback`:
  variation-of-constants Ornstein–Uhlenbeck flow and closed-loop linear feedback realizations.
* `ProbabilityTheory.matrixItoIntegral`, `ProbabilityTheory.matrixItoIntegral_def`,
  `ProbabilityTheory.matrixItoIntegral_apply`, `ProbabilityTheory.matrixItoIntegral_zero_ae`,
  `ProbabilityTheory.integral_matrixItoIntegral_apply_eq_zero`,
  `ProbabilityTheory.integral_mul_matrixItoIntegral_apply`,
  `ProbabilityTheory.integral_sq_matrixItoIntegral_apply`:
  matrix-valued Itô integrals with entrywise zero mean, bilinear covariance, and Itô isometry.
* Positive and negative `Fin 2` witnesses on `MultiWienerSpace (Fin 2)`:
  `ProbabilityTheory.isCorrelatedWienerProcess_multiWiener_finTwo_one`,
  `ProbabilityTheory.not_isCorrelatedWienerProcess_zero_finTwo_one`,
  `ProbabilityTheory.not_isCorrelatedWienerProcess_neg_one_finTwo`,
  `ProbabilityTheory.isLinearDiffusionSolution_ou_finTwo`,
  `ProbabilityTheory.not_isLinearDiffusionSolution_zero_finTwo`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Correlated Wiener Processes -/

section CorrelatedWiener

/-- `IsCorrelatedWienerProcess ℱ S W P` states that `S` is positive semidefinite and
`W : ℝ≥0 → Ω → (n → ℝ)` is a continuous, `ℱ`-adapted process starting at `0` almost surely, with
`ℱ s`-independent increments over `[s, t]` distributed as
`multivariateGaussian 0 (((t : ℝ) - (s : ℝ)) • S)`. -/
structure IsCorrelatedWienerProcess {n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix n n ℝ)
    (W : ℝ≥0 → Ω → (n → ℝ)) (P : Measure Ω := by volume_tac) : Prop where
  /-- The stationary covariance matrix `S` is positive semidefinite. -/
  posSemidef : S.PosSemidef
  /-- Almost every path starts at zero. -/
  zero_ae : ∀ᵐ ω ∂P, W 0 ω = 0
  /-- Almost every sample path is continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  /-- The process `W` is adapted to `ℱ`. -/
  adapted : Adapted ℱ W
  /-- Each increment `W t - W s` (`s ≤ t`) is independent of `ℱ s`. -/
  indep_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (ℱ s) P
  /-- Each increment `W t - W s` (`s ≤ t`) has centered multivariate Gaussian law `(t - s) • S`. -/
  hasLaw_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    HasLaw (fun ω ↦ WithLp.toLp 2 (W t ω - W s ω))
      (multivariateGaussian 0 (((t : ℝ) - (s : ℝ)) • S)) P

/-- Any measure supporting a correlated Wiener process is a probability measure. -/
theorem IsCorrelatedWienerProcess.isProbabilityMeasure {n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix n n ℝ}
    {W : ℝ≥0 → Ω → (n → ℝ)} {P : Measure Ω} (hW : IsCorrelatedWienerProcess ℱ S W P) :
    IsProbabilityMeasure P :=
  (hW.hasLaw_sub (le_refl 0)).isProbabilityMeasure

/-- Disjoint increments of a correlated Wiener process are independent. -/
theorem IsCorrelatedWienerProcess.indepFun_disjoint_increments {n Ω : Type*} [Fintype n]
    [DecidableEq n] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix n n ℝ}
    {W : ℝ≥0 → Ω → (n → ℝ)} {P : Measure Ω} (hW : IsCorrelatedWienerProcess ℱ S W P)
    {s₁ s₂ t₁ t₂ : ℝ≥0} (hs : s₁ ≤ s₂) (hmid : s₂ ≤ t₁) (ht : t₁ ≤ t₂) :
    IndepFun (fun ω ↦ W t₂ ω - W t₁ ω) (fun ω ↦ W s₂ ω - W s₁ ω) P := by
  rw [IndepFun_iff_Indep]
  have hm₁ : Measurable[ℱ t₁] (W s₁) := (hW.adapted s₁).mono (ℱ.mono (hs.trans hmid)) le_rfl
  have hm₂ : Measurable[ℱ t₁] (W s₂) := (hW.adapted s₂).mono (ℱ.mono hmid) le_rfl
  exact indep_of_indep_of_le_right (hW.indep_sub ht) (hm₂.sub hm₁).comap_le

/-- Linear transformation `L *ᵥ B` of an `n`-indexed family of scalar processes `B`. -/
def correlatedWienerFromIndep {n Ω : Type*} [Fintype n] (L : Matrix n n ℝ)
    (B : n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : n → ℝ :=
  L *ᵥ fun j ↦ B j t ω

/-- Function-level definitional formula for `ProbabilityTheory.correlatedWienerFromIndep`. -/
theorem correlatedWienerFromIndep_def {n Ω : Type*} [Fintype n] (L : Matrix n n ℝ)
    (B : n → ℝ≥0 → Ω → ℝ) :
    correlatedWienerFromIndep L B = fun t ω ↦ L *ᵥ fun j ↦ B j t ω := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.correlatedWienerFromIndep`. -/
@[simp, grind =]
theorem correlatedWienerFromIndep_apply {n Ω : Type*} [Fintype n] (L : Matrix n n ℝ)
    (B : n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    correlatedWienerFromIndep L B t ω = L *ᵥ fun j ↦ B j t ω := by rfl

/-- Pathwise continuity of `correlatedWienerFromIndep L B` from coordinate path continuity. -/
theorem continuous_correlatedWienerFromIndep {n Ω : Type*} [Fintype n] (L : Matrix n n ℝ)
    {B : n → ℝ≥0 → Ω → ℝ} {ω : Ω} (hcB : ∀ j, Continuous (fun t ↦ B j t ω)) :
    Continuous (fun t ↦ correlatedWienerFromIndep L B t ω) := by
  refine continuous_pi fun i ↦ ?_
  simp only [correlatedWienerFromIndep_apply, Matrix.mulVec, dotProduct]
  fun_prop

private lemma map_pi_gaussianReal_eq_multivariateGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (v : ℝ≥0) :
    (Measure.pi fun _ : n ↦ gaussianReal 0 v).map (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ n) ((v : ℝ) • (1 : Matrix n n ℝ)) := by
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc_sq : c ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have h1d : (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [hc_sq]
  have hpi : (Measure.pi fun _ : n ↦ gaussianReal 0 1).map (fun x i ↦ c * x i) =
      Measure.pi fun _ : n ↦ gaussianReal 0 v := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    simp_rw [h1d]
  have hscale := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ n) Matrix.PosSemidef.one
    0 c
  rw [smul_zero, add_zero, hc_sq] at hscale
  rw [← hscale, multivariateGaussian_one_eq_map_pi, ← hpi,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x i
  simp [Function.comp_apply]

/-- Any matrix square-root factor `L` (`L * Lᵀ = S`) applied to an independent filtered Brownian
family produces an `S`-correlated Wiener process. -/
theorem isCorrelatedWienerProcess_correlatedWienerFromIndep {n Ω : Type*} [Fintype n]
    [DecidableEq n] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {L S : Matrix n n ℝ} (hL : L * Lᵀ = S) :
    IsCorrelatedWienerProcess ℱ S (correlatedWienerFromIndep L B) P := by
  have := hB.isProbabilityMeasure
  have hmul_cont : Continuous (fun x : n → ℝ ↦ L *ᵥ x) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hL, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · have hdot : star x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hdot]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · have hall : ∀ᵐ ω ∂P, ∀ j, B j 0 ω = 0 :=
      ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal j).eval_zero_ae_eq_zero
    filter_upwards [hall] with ω hω
    ext i
    simp [correlatedWienerFromIndep_apply, Matrix.mulVec, dotProduct, hω]
  · filter_upwards [ae_all_iff.mpr hcB] with ω hω
    exact continuous_correlatedWienerFromIndep L hω
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact hmul_cont.measurable.comp (measurable_pi_iff.mpr fun j ↦ hB.2.2.1 j t)
  · intro s t hst
    have hsub : (fun ω ↦ correlatedWienerFromIndep L B t ω - correlatedWienerFromIndep L B s ω) =
        (fun x : n → ℝ ↦ L *ᵥ x) ∘ (fun ω j ↦ B j t ω - B j s ω) := by
      ext ω i
      simp only [Function.comp_apply, correlatedWienerFromIndep_apply]
      rw [← Matrix.mulVec_sub]; rfl
    rw [hsub, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.2.2.2 hst).2
      (MeasurableSpace.comap_mono hmul_cont.measurable.comap_le)
  · intro s t hst
    have hcoord_meas (j : n) : Measurable (fun ω ↦ B j t ω - B j s ω) :=
      ((hB.2.2.1 j t).mono (ℱ.le t) le_rfl).sub ((hB.2.2.1 j s).mono (ℱ.le s) le_rfl)
    have hvec_meas : Measurable (fun ω j ↦ B j t ω - B j s ω) := measurable_pi_iff.mpr hcoord_meas
    have hmap_pi : P.map (fun ω j ↦ B j t ω - B j s ω) =
        Measure.pi fun _ : n ↦ gaussianReal 0 (t - s) := by
      have hind := (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hcoord_meas j).aemeasurable).mp
        (hB.2.2.2 hst).1
      rw [hind]
      congr 1
      funext j
      convert ((hB.2.1 j).hasLaw_sub t s).map_eq using 2
      ext
      simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
        NNReal.coe_sub hst]
    have hmap_lp : P.map (fun ω ↦ WithLp.toLp 2 (fun j ↦ B j t ω - B j s ω)) =
        multivariateGaussian 0 (((t - s : ℝ≥0) : ℝ) • (1 : Matrix n n ℝ)) := by
      rw [show (fun ω ↦ WithLp.toLp 2 (fun j ↦ B j t ω - B j s ω)) =
            (WithLp.toLp 2) ∘ (fun ω j ↦ B j t ω - B j s ω) from rfl,
        ← Measure.map_map (by fun_prop) hvec_meas, hmap_pi,
        map_pi_gaussianReal_eq_multivariateGaussian]
    have hsub_lp : (fun ω ↦ WithLp.toLp 2
        (correlatedWienerFromIndep L B t ω - correlatedWienerFromIndep L B s ω)) =
        (fun x : EuclideanSpace ℝ n ↦ L.toEuclideanLin x + 0) ∘
          (fun ω ↦ WithLp.toLp 2 (fun j ↦ B j t ω - B j s ω)) := by
      ext ω i
      simp only [Function.comp_apply, correlatedWienerFromIndep_apply, add_zero]
      rw [← Matrix.mulVec_sub]
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have htoLp_meas : Measurable (fun ω ↦ WithLp.toLp 2 (fun j ↦ B j t ω - B j s ω)) :=
      (by fun_prop : Continuous (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n)).measurable.comp
        hvec_meas
    have haff_meas : Measurable (fun x : EuclideanSpace ℝ n ↦ L.toEuclideanLin x + 0) :=
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ n ↦ L.toEuclideanLin x + 0).measurable
    refine ⟨?_, ?_⟩
    · rw [hsub_lp]
      exact (haff_meas.comp htoLp_meas).aemeasurable
    · rw [hsub_lp, ← Measure.map_map haff_meas htoLp_meas, hmap_lp]
      have hpsd : (((t - s : ℝ≥0) : ℝ) • (1 : Matrix n n ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (t - s).coe_nonneg
      rw [map_affine_multivariateGaussian 0 hpsd L 0]
      simp only [map_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hL,
        NNReal.coe_sub hst]

/-- The canonical product Wiener space supports an `S`-correlated Wiener process for every positive
semidefinite covariance matrix `S` via `CFC.sqrt S`. -/
theorem isCorrelatedWienerProcess_multiWiener {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    IsCorrelatedWienerProcess (multiWienerFiltration n) S
      (correlatedWienerFromIndep (CFC.sqrt S) (multiWienerCoord (κ := n)))
      (multiWienerMeasure n) := by
  have hB : IsFilteredIndepPreBrownian (multiWienerFiltration n)
      (multiWienerCoord (κ := n)) (multiWienerMeasure n) := by
    refine ⟨inferInstance,
      fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
      fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
    have hcomap : MeasurableSpace.comap
        (fun (ω : MultiWienerSpace n) (k : n) ↦
          multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
        ⨆ k : n, MeasurableSpace.comap
          (multiWienerCoord k t - multiWienerCoord k s) inferInstance := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hcomap]
    exact indep_iSup_comap_sub_multiWienerFiltration hst
  exact isCorrelatedWienerProcess_correlatedWienerFromIndep hB
    (fun k ↦ Filter.Eventually.of_forall (continuous_multiWienerCoord k))
    hS.sqrt_mul_transpose_sqrt

end CorrelatedWiener

/-! ### Section 2: Controlled Linear Additive-Noise Diffusions -/

section LinearDiffusion

/-- `IsLinearDiffusionSolution ℱ A B W x₀ u x P` states that `x` is an `ℱ`-adapted, a.s.
continuous solution of the integral equation
`x_t = x₀ + ∫_0^t (A x_s + B u_s) ds + (W_t - W_0)`. -/
structure IsLinearDiffusionSolution {p q Ω : Type*} [Fintype p] [Fintype q]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (A : Matrix p p ℝ) (B : Matrix p q ℝ)
    (W : ℝ≥0 → Ω → (p → ℝ)) (x₀ : Ω → (p → ℝ)) (u : ℝ≥0 → Ω → (q → ℝ))
    (x : ℝ≥0 → Ω → (p → ℝ)) (P : Measure Ω := by volume_tac) : Prop where
  /-- The state process `x` is adapted to `ℱ`. -/
  adapted : Adapted ℱ x
  /-- Almost every state trajectory is continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ x t ω)
  /-- On every finite horizon `[0, T]`, the drift is a.s. interval-integrable. -/
  ae_integrable : ∀ T : ℝ≥0, ∀ᵐ ω ∂P,
    IntervalIntegrable (fun s : ℝ ↦ A *ᵥ x s.toNNReal ω + B *ᵥ u s.toNNReal ω)
      volume 0 (T : ℝ)
  /-- Integral SDE identity at every time `t`. -/
  ae_integral_eq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
    x t ω = x₀ ω +
      (∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ x s.toNNReal ω + B *ᵥ u s.toNNReal ω)) +
      (W t ω - W 0 ω)

/-- Any linear diffusion solution satisfies `x 0 =ᵐ[P] x₀`. -/
theorem IsLinearDiffusionSolution.ae_eq_zero {p q Ω : Type*} [Fintype p] [Fintype q]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {A : Matrix p p ℝ} {B : Matrix p q ℝ}
    {W : ℝ≥0 → Ω → (p → ℝ)} {x₀ : Ω → (p → ℝ)} {u : ℝ≥0 → Ω → (q → ℝ)}
    {x : ℝ≥0 → Ω → (p → ℝ)} {P : Measure Ω}
    (hx : IsLinearDiffusionSolution ℱ A B W x₀ u x P) :
    x 0 =ᵐ[P] x₀ := by
  filter_upwards [hx.ae_integral_eq 0] with ω hω
  simpa using hω

end LinearDiffusion

/-! ### Section 3: Variation-of-Constants Ornstein–Uhlenbeck Flow -/

section VariationOfConstants

open scoped Matrix.Norms.L2Operator

variable {p : Type*} [Fintype p] [DecidableEq p]

private lemma continuous_exp_smul (A : Matrix p p ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix p p ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma hasDerivAt_exp_smul_left (A : Matrix p p ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  let : NormedAlgebra ℚ (Matrix p p ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' A t

private lemma exp_sub_smul_eq (A : Matrix p p ℝ) (t s : ℝ) :
    NormedSpace.exp ((t - s) • A) = NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A) := by
  let : NormedAlgebra ℚ (Matrix p p ℝ) := .restrictScalars ℚ ℝ _
  rw [sub_eq_add_neg, add_smul]
  exact NormedSpace.exp_add_of_commute
    (Commute.smul_right (Commute.smul_left (Commute.refl A) t) (-s))

private lemma mul_exp_smul_comm (A : Matrix p p ℝ) (r : ℝ) :
    A * NormedSpace.exp (r • A) = NormedSpace.exp (r • A) * A :=
  ((Commute.smul_right (Commute.refl A) r).exp_right).eq

private def mulVecCLM (M : Matrix p p ℝ) : (p → ℝ) →L[ℝ] (p → ℝ) :=
  (Matrix.mulVecLin M).toContinuousLinearMap

omit [DecidableEq p] in
private lemma continuous_mulVec_pair {α : Type*} [TopologicalSpace α]
    {M : α → Matrix p p ℝ} {v : α → p → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun a ↦ M a *ᵥ v a) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  have hMe (j : p) : Continuous fun a ↦ M a i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  have hve (j : p) : Continuous fun a ↦ v a j := (continuous_apply j).comp hv
  fun_prop

/-- Pathwise variation-of-constants / Ornstein–Uhlenbeck flow solving
`x(t) = x₀ + ∫_0^t (A x(s) + f(s)) ds + W(t)` via integration by parts of the driving path `W`. -/
def linearDiffusionFlow (A : Matrix p p ℝ) (x₀ : p → ℝ) (f W : ℝ≥0 → p → ℝ) (t : ℝ≥0) : p → ℝ :=
  NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀ + W t +
    (∫ s in (0 : ℝ)..(t : ℝ), (A * NormedSpace.exp (((t : ℝ) - s) • A)) *ᵥ W s.toNNReal) +
    (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ f s.toNNReal)

/-- Function-level definitional formula for `ProbabilityTheory.linearDiffusionFlow`. -/
theorem linearDiffusionFlow_def (A : Matrix p p ℝ) (x₀ : p → ℝ) (f W : ℝ≥0 → p → ℝ) :
    linearDiffusionFlow A x₀ f W = fun t : ℝ≥0 ↦
      NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀ + W t +
        (∫ s in (0 : ℝ)..(t : ℝ), (A * NormedSpace.exp (((t : ℝ) - s) • A)) *ᵥ W s.toNNReal) +
        (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ f s.toNNReal) := by rfl

/-- At `t = 0`, if `W 0 = 0`, the flow equals the initial state `x₀`. -/
@[simp]
theorem linearDiffusionFlow_zero (A : Matrix p p ℝ) (x₀ : p → ℝ) (f W : ℝ≥0 → p → ℝ)
    (hW0 : W 0 = 0) :
    linearDiffusionFlow A x₀ f W 0 = x₀ := by
  simp [linearDiffusionFlow_def, hW0]

private lemma linearDiffusionFlow_eq_exp_mulVec_add (A : Matrix p p ℝ) (x₀ : p → ℝ)
    {f W : ℝ≥0 → p → ℝ} (hf : Continuous f) (hW : Continuous W) (t : ℝ≥0) :
    linearDiffusionFlow A x₀ f W t =
      NormedSpace.exp ((t : ℝ) • A) *ᵥ
        (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal + f s.toNNReal)) + W t := by
  have hcW : Continuous fun s : ℝ ↦ W s.toNNReal := hW.comp continuous_real_toNNReal
  have hcf : Continuous fun s : ℝ ↦ f s.toNNReal := hf.comp continuous_real_toNNReal
  have hce : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) :=
    (continuous_exp_smul A).comp continuous_neg
  have hiW : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal)) volume 0 (t : ℝ) :=
    (continuous_mulVec_pair hce
      (continuous_mulVec_pair continuous_const hcW)).intervalIntegrable _ _
  have hif : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ f s.toNNReal) volume 0 (t : ℝ) :=
    (continuous_mulVec_pair hce hcf).intervalIntegrable _ _
  have h1 : ∫ s in (0 : ℝ)..(t : ℝ), (A * NormedSpace.exp (((t : ℝ) - s) • A)) *ᵥ W s.toNNReal =
      NormedSpace.exp ((t : ℝ) • A) *ᵥ
        ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal) := by
    have hcomm := (mulVecCLM (NormedSpace.exp ((t : ℝ) • A))).intervalIntegral_comp_comm hiW
    change ∫ s in (0 : ℝ)..(t : ℝ), (A * NormedSpace.exp (((t : ℝ) - s) • A)) *ᵥ W s.toNNReal =
      mulVecCLM (NormedSpace.exp ((t : ℝ) • A))
        (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal))
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (A * NormedSpace.exp (((t : ℝ) - s) • A)) *ᵥ W s.toNNReal =
      NormedSpace.exp ((t : ℝ) • A) *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal))
    rw [mul_exp_smul_comm, exp_sub_smul_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have h2 : ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ f s.toNNReal =
      NormedSpace.exp ((t : ℝ) • A) *ᵥ
        ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((-s) • A) *ᵥ f s.toNNReal := by
    have hcomm := (mulVecCLM (NormedSpace.exp ((t : ℝ) • A))).intervalIntegral_comp_comm hif
    change ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ f s.toNNReal =
      mulVecCLM (NormedSpace.exp ((t : ℝ) • A))
        (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((-s) • A) *ᵥ f s.toNNReal)
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ f s.toNNReal =
      NormedSpace.exp ((t : ℝ) • A) *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ f s.toNNReal)
    rw [exp_sub_smul_eq, Matrix.mulVec_mulVec]
  rw [linearDiffusionFlow_def]
  dsimp only
  rw [h1, h2]
  have hsum : ∫ s in (0 : ℝ)..(t : ℝ),
      NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal + f s.toNNReal) =
      (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal)) +
      (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((-s) • A) *ᵥ f s.toNNReal) := by
    simp_rw [Matrix.mulVec_add]
    exact intervalIntegral.integral_add hiW hif
  rw [hsum, Matrix.mulVec_add, Matrix.mulVec_add]
  abel

/-- The pathwise variation-of-constants flow is continuous when `f` and `W` are continuous. -/
theorem continuous_linearDiffusionFlow (A : Matrix p p ℝ) (x₀ : p → ℝ)
    {f W : ℝ≥0 → p → ℝ} (hf : Continuous f) (hW : Continuous W) :
    Continuous (linearDiffusionFlow A x₀ f W) := by
  have heq : linearDiffusionFlow A x₀ f W = fun t : ℝ≥0 ↦
      NormedSpace.exp ((t : ℝ) • A) *ᵥ
        (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal + f s.toNNReal)) + W t :=
    funext fun t ↦ linearDiffusionFlow_eq_exp_mulVec_add A x₀ hf hW t
  rw [heq]
  have hg : Continuous fun s : ℝ ↦
      NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal + f s.toNNReal) :=
    continuous_mulVec_pair ((continuous_exp_smul A).comp continuous_neg)
      ((continuous_mulVec_pair continuous_const (hW.comp continuous_real_toNNReal)).add
        (hf.comp continuous_real_toNNReal))
  have hint : Continuous fun r : ℝ ↦
      ∫ s in (0 : ℝ)..r, NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ W s.toNNReal + f s.toNNReal) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
  exact (continuous_mulVec_pair ((continuous_exp_smul A).comp NNReal.continuous_coe)
    (continuous_const.add (hint.comp NNReal.continuous_coe))).add hW

/-- **Pathwise variation-of-constants integral identity**: for continuous forcing `f` and continuous
driving path `W`, `x = linearDiffusionFlow A x₀ f W` satisfies
`x(t) = x₀ + ∫_0^t (A x(s) + f(s)) ds + W(t)` for every `t : ℝ≥0`. -/
theorem linearDiffusionFlow_integral_eq (A : Matrix p p ℝ) (x₀ : p → ℝ)
    {f W : ℝ≥0 → p → ℝ} (hf : Continuous f) (hW : Continuous W) (t : ℝ≥0) :
    linearDiffusionFlow A x₀ f W t =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        (A *ᵥ linearDiffusionFlow A x₀ f W s.toNNReal + f s.toNNReal)) + W t := by
  let g : ℝ → p → ℝ := fun s ↦ A *ᵥ W s.toNNReal + f s.toNNReal
  have hg_cont : Continuous g :=
    (continuous_mulVec_pair continuous_const (hW.comp continuous_real_toNNReal)).add
      (hf.comp continuous_real_toNNReal)
  have hce : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) :=
    (continuous_exp_smul A).comp continuous_neg
  have hint_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ g s :=
    continuous_mulVec_pair hce hg_cont
  let z : ℝ → p → ℝ := fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, NormedSpace.exp ((-s) • A) *ᵥ g s
  let y : ℝ → p → ℝ := fun r ↦ NormedSpace.exp (r • A) *ᵥ z r
  have hz_deriv (r : ℝ) : HasDerivAt z (NormedSpace.exp ((-r) • A) *ᵥ g r) r := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 r)
      (hint_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hint_cont.continuousAt
    exact h1.const_add x₀
  have hy_deriv (r : ℝ) : HasDerivAt y (A *ᵥ y r + g r) r := by
    rw [hasDerivAt_pi]
    intro i
    have hE := hasDerivAt_exp_smul_left A r
    have hEi (j : p) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
        ((A * NormedSpace.exp (r • A)) i j) r := by
      let ev : Matrix p p ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
      exact ev.hasFDerivAt.comp_hasDerivAt r hE
    have hzj (j : p) : HasDerivAt (fun s : ℝ ↦ z s j) ((NormedSpace.exp ((-r) • A) *ᵥ g r) j) r :=
      (hasDerivAt_pi.mp (hz_deriv r)) j
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : p, NormedSpace.exp (s • A) i j * z s j)
        (∑ j : p, ((A * NormedSpace.exp (r • A)) i j * z r j +
          NormedSpace.exp (r • A) i j * (NormedSpace.exp ((-r) • A) *ᵥ g r) j)) r :=
      HasDerivAt.fun_sum fun j _ ↦ (hEi j).mul (hzj j)
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have ht1 : ∑ j : p, (A * NormedSpace.exp (r • A)) i j * z r j = (A *ᵥ y r) i := by
      change ((A * NormedSpace.exp (r • A)) *ᵥ z r) i = (A *ᵥ (NormedSpace.exp (r • A) *ᵥ z r)) i
      rw [Matrix.mulVec_mulVec]
    have ht2 : ∑ j : p, NormedSpace.exp (r • A) i j * (NormedSpace.exp ((-r) • A) *ᵥ g r) j =
        g r i := by
      change (NormedSpace.exp (r • A) *ᵥ (NormedSpace.exp ((-r) • A) *ᵥ g r)) i = g r i
      rw [Matrix.mulVec_mulVec, ← exp_sub_smul_eq, sub_self, zero_smul, NormedSpace.exp_zero,
        Matrix.one_mulVec]
    rw [ht1, ht2, Pi.add_apply]
  have hy_cont : Continuous y :=
    continuous_mulVec_pair (continuous_exp_smul A)
      (continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b ↦ hint_cont.intervalIntegrable a b) 0))
  have hftc : ∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ y s + g s) = y (t : ℝ) - y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy_deriv s)
      ((continuous_mulVec_pair continuous_const hy_cont).add hg_cont |>.intervalIntegrable _ _)
  have hy0 : y 0 = x₀ := by
    simp [y, z]
  have hflow (u : ℝ≥0) : linearDiffusionFlow A x₀ f W u = y (u : ℝ) + W u :=
    linearDiffusionFlow_eq_exp_mulVec_add A x₀ hf hW u
  have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
      (A *ᵥ linearDiffusionFlow A x₀ f W s.toNNReal + f s.toNNReal) =
      ∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ y s + g s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := by
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      exact hs.1
    rw [hflow s.toNNReal, Real.coe_toNNReal s hs0, Matrix.mulVec_add]
    dsimp only [g]
    abel
  rw [hcongr, hftc, hy0, hflow t]
  abel

/-- **Closed-loop linear feedback realization**: for a correlated Wiener process `W` with everywhere
continuous paths, an `ℱ 0`-measurable initial state `x₀`, feedback gain `K`, and continuous
`ℱ`-adapted external input `v`, the variation-of-constants flow for `A + B * K` solves the
controlled linear diffusion `dx_t = (A x_t + B (K x_t + v_t)) dt + dW_t`. -/
theorem isLinearDiffusionSolution_linearFeedback {q Ω : Type*} [Fintype q]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix p p ℝ}
    {W : ℝ≥0 → Ω → (p → ℝ)} {P : Measure Ω}
    (hW : IsCorrelatedWienerProcess ℱ S W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (A : Matrix p p ℝ) (B : Matrix p q ℝ) (K : Matrix q p ℝ)
    {x₀ : Ω → (p → ℝ)} (hx₀ : Measurable[ℱ 0] x₀)
    {v : ℝ≥0 → Ω → (q → ℝ)} (hv_ad : Adapted ℱ v) (hcv : ∀ ω, Continuous (fun t ↦ v t ω)) :
    let x : ℝ≥0 → Ω → (p → ℝ) := fun t ω ↦
      linearDiffusionFlow (A + B * K) (x₀ ω) (fun s ↦ B *ᵥ v s ω) (fun s ↦ W s ω) t
    IsLinearDiffusionSolution ℱ A B W x₀ (fun t ω ↦ K *ᵥ x t ω + v t ω) x P := by
  intro x
  let Acl : Matrix p p ℝ := A + B * K
  have hB_cont : Continuous fun w : q → ℝ ↦ B *ᵥ w := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hK_cont : Continuous fun w : p → ℝ ↦ K *ᵥ w := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hBv_cont (ω : Ω) : Continuous fun s : ℝ≥0 ↦ B *ᵥ v s ω := hB_cont.comp (hcv ω)
  have hx_cont (ω : Ω) : Continuous fun t : ℝ≥0 ↦ x t ω :=
    continuous_linearDiffusionFlow Acl (x₀ ω) (hBv_cont ω) (hcW ω)
  have hW_prog : IsStronglyProgressive ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hcW
  have hv_prog : IsStronglyProgressive ℱ v :=
    hv_ad.stronglyAdapted.isStronglyProgressive_of_continuous hcv
  have hH_prog : IsStronglyProgressive ℱ (fun s ω ↦
      NormedSpace.exp ((-(s : ℝ)) • Acl) *ᵥ (Acl *ᵥ W s ω + B *ᵥ v s ω)) := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    have h1 : StronglyMeasurable fun q : Set.Iic T × Ω ↦ W q.1.1 q.2 := hW_prog T
    have h2 : StronglyMeasurable fun q : Set.Iic T × Ω ↦ v q.1.1 q.2 := hv_prog T
    have hcontE : Continuous fun s : Set.Iic T ↦ NormedSpace.exp ((-(s.1 : ℝ)) • Acl) :=
      (continuous_exp_smul Acl).comp
        (continuous_neg.comp (NNReal.continuous_coe.comp continuous_subtype_val))
    have hE : StronglyMeasurable fun q : Set.Iic T × Ω ↦
        NormedSpace.exp ((-(q.1.1 : ℝ)) • Acl) :=
      hcontE.stronglyMeasurable.comp_measurable measurable_fst
    have hmul : Continuous fun z : Matrix p p ℝ × (p → ℝ) ↦ z.1 *ᵥ z.2 :=
      continuous_mulVec_pair continuous_fst continuous_snd
    have hAcl : Continuous fun w : p → ℝ ↦ Acl *ᵥ w :=
      continuous_mulVec_pair continuous_const continuous_id
    exact hmul.comp_stronglyMeasurable
      (hE.prodMk ((hAcl.comp_stronglyMeasurable h1).add (hB_cont.comp_stronglyMeasurable h2)))
  have hint_ad : StronglyAdapted ℱ (fun t ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ),
        NormedSpace.exp ((-(s.toNNReal : ℝ)) • Acl) *ᵥ
          (Acl *ᵥ W s.toNNReal ω + B *ᵥ v s.toNNReal ω)) :=
    hH_prog.stronglyAdapted_timeIntegral
  refine ⟨?_, Filter.Eventually.of_forall hx_cont, ?_, ?_⟩
  · intro t
    have hx_eq : x t = fun ω ↦
        NormedSpace.exp ((t : ℝ) • Acl) *ᵥ
          (x₀ ω + ∫ s in (0 : ℝ)..(t : ℝ),
            NormedSpace.exp ((-(s.toNNReal : ℝ)) • Acl) *ᵥ
              (Acl *ᵥ W s.toNNReal ω + B *ᵥ v s.toNNReal ω)) + W t ω := by
      ext ω i
      have hflow := linearDiffusionFlow_eq_exp_mulVec_add Acl (x₀ ω) (hBv_cont ω) (hcW ω) t
      have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp ((-s) • Acl) *ᵥ (Acl *ᵥ W s.toNNReal ω + B *ᵥ v s.toNNReal ω) =
          ∫ s in (0 : ℝ)..(t : ℝ),
            NormedSpace.exp ((-(s.toNNReal : ℝ)) • Acl) *ᵥ
              (Acl *ᵥ W s.toNNReal ω + B *ᵥ v s.toNNReal ω) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le t.coe_nonneg] at hs
        rw [Real.coe_toNNReal s hs.1]
      rw [← hcongr]
      exact congrFun hflow i
    rw [hx_eq]
    have hx₀_t : Measurable[ℱ t] x₀ := hx₀.mono (ℱ.mono zero_le) le_rfl
    have hmul : Continuous fun w : p → ℝ ↦ NormedSpace.exp ((t : ℝ) • Acl) *ᵥ w :=
      continuous_mulVec_pair continuous_const continuous_id
    exact (hmul.measurable.comp (hx₀_t.add (hint_ad t).measurable)).add (hW.adapted t)
  · intro T
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hc : Continuous fun s : ℝ ↦
        A *ᵥ x s.toNNReal ω + B *ᵥ (K *ᵥ x s.toNNReal ω + v s.toNNReal ω) := by
      have hx_s : Continuous fun s : ℝ ↦ x s.toNNReal ω :=
        (hx_cont ω).comp continuous_real_toNNReal
      have hv_s : Continuous fun s : ℝ ↦ v s.toNNReal ω :=
        (hcv ω).comp continuous_real_toNNReal
      exact (continuous_mulVec_pair continuous_const hx_s).add
        (hB_cont.comp ((hK_cont.comp hx_s).add hv_s))
    exact hc.intervalIntegrable 0 (T : ℝ)
  · intro t
    filter_upwards [hW.zero_ae] with ω hω0
    have hmain := linearDiffusionFlow_integral_eq Acl (x₀ ω) (hBv_cont ω) (hcW ω) t
    have hdrift (s : ℝ) :
        Acl *ᵥ x s.toNNReal ω + B *ᵥ v s.toNNReal ω =
          A *ᵥ x s.toNNReal ω + B *ᵥ (K *ᵥ x s.toNNReal ω + v s.toNNReal ω) := by
      simp only [Acl, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    simp_rw [← hdrift]
    simpa [x, hω0] using hmain

end VariationOfConstants

/-! ### Section 4: Matrix-Valued Itô Integral -/

section MatrixItoIntegral

variable {m p Ω : Type*} [Fintype p] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : p → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Matrix-valued Itô integral `(∫_0^t Z_s d(L B_s))_{i j} = ∑_k ∫_0^t Z_s^i L_{j k} dB^k_s`. -/
def matrixItoIntegral
    (hB : ∀ k, IsFilteredPreBrownianReal ℱ (B k) P)
    (L : Matrix p p ℝ) (Z : ℝ≥0 → Ω → (m → ℝ)) (t : ℝ≥0) (ω : Ω) : Matrix m p ℝ :=
  Matrix.of fun i j ↦ ∑ k : p, (hB k).itoIntegral (fun s ω' ↦ Z s ω' i * L j k) t ω

/-- Function-level definitional formula for `ProbabilityTheory.matrixItoIntegral`. -/
theorem matrixItoIntegral_def
    (hB : ∀ k, IsFilteredPreBrownianReal ℱ (B k) P)
    (L : Matrix p p ℝ) (Z : ℝ≥0 → Ω → (m → ℝ)) :
    matrixItoIntegral hB L Z = fun t ω ↦
      Matrix.of fun i j ↦ ∑ k : p, (hB k).itoIntegral (fun s ω' ↦ Z s ω' i * L j k) t ω := by
  rfl

/-- Entrywise evaluation formula for `ProbabilityTheory.matrixItoIntegral`. -/
@[simp, grind =]
theorem matrixItoIntegral_apply
    (hB : ∀ k, IsFilteredPreBrownianReal ℱ (B k) P)
    (L : Matrix p p ℝ) (Z : ℝ≥0 → Ω → (m → ℝ)) (t : ℝ≥0) (ω : Ω) (i : m) (j : p) :
    matrixItoIntegral hB L Z t ω i j =
      ∑ k : p, (hB k).itoIntegral (fun s ω' ↦ Z s ω' i * L j k) t ω := by rfl

private lemma brownianIntegrable_mul_const {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (c : ℝ) : BrownianIntegrable ℱ P (fun s ω ↦ H s ω * c) := by
  have heq : (fun s ω ↦ H s ω * c) = fun s ω ↦ c * H s ω := by
    ext s ω; exact mul_comm _ _
  rw [heq]
  exact hH.const_mul c

/-- At `t = 0`, the matrix-valued Itô integral vanishes `P`-almost everywhere. -/
theorem matrixItoIntegral_zero_ae [Countable m]
    (hB : ∀ k, IsFilteredPreBrownianReal ℱ (B k) P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (L : Matrix p p ℝ) {Z : ℝ≥0 → Ω → (m → ℝ)}
    (hZ : ∀ i, BrownianIntegrable ℱ P (fun s ω ↦ Z s ω i)) :
    matrixItoIntegral hB L Z 0 =ᵐ[P] 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ i : m, ∀ j : p, ∀ k : p,
      (hB k).itoIntegral (fun s ω' ↦ Z s ω' i * L j k) 0 ω = 0 := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ?_
    exact (hB k).itoIntegral_zero_ae_eq (hcB k) (brownianIntegrable_mul_const (hZ i) (L j k))
  filter_upwards [hall] with ω hω
  ext i j
  simp [matrixItoIntegral_apply, hω]

/-- Every entry of the matrix-valued Itô integral has expectation zero. -/
theorem integral_matrixItoIntegral_apply_eq_zero
    (hB : ∀ k, IsFilteredPreBrownianReal ℱ (B k) P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (L : Matrix p p ℝ) {Z : ℝ≥0 → Ω → (m → ℝ)}
    (hZ : ∀ i, BrownianIntegrable ℱ P (fun s ω ↦ Z s ω i))
    (t : ℝ≥0) (i : m) (j : p) :
    ∫ ω, matrixItoIntegral hB L Z t ω i j ∂P = 0 := by
  have hzero (k : p) :
      ∫ ω, (hB k).itoIntegral (fun s ω' ↦ Z s ω' i * L j k) t ω ∂P = 0 :=
    (hB k).integral_itoIntegral_eq_zero (hcB k) (brownianIntegrable_mul_const (hZ i) (L j k)) t
  have hint (k : p) :
      Integrable (fun ω ↦ (hB k).itoIntegral (fun s ω' ↦ Z s ω' i * L j k) t ω) P := by
    have := ((hB k).hasLaw_eval 0).isProbabilityMeasure
    exact ((hB k).memLp_itoIntegral (hcB k)
      (brownianIntegrable_mul_const (hZ i) (L j k)) t).integrable one_le_two
  simp_rw [matrixItoIntegral_apply]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_eq_zero fun k _ ↦ hzero k

/-- **Entrywise bilinear Itô covariance** for matrix-valued Itô integrals driven by independent
filtered Brownian coordinates `B`:
`E[I_{i₁ j₁}(t) * I_{i₂ j₂}(t)] = (L * Lᵀ)_{j₁ j₂} * ∫_{[0,t]×Ω} Z_s^{i₁} Z_s^{i₂} ds dP`. -/
theorem integral_mul_matrixItoIntegral_apply
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (L : Matrix p p ℝ) {Z : ℝ≥0 → Ω → (m → ℝ)}
    (hZ : ∀ i, BrownianIntegrable ℱ P (fun s ω ↦ Z s ω i))
    (t : ℝ≥0) (i₁ i₂ : m) (j₁ j₂ : p) :
    ∫ ω, matrixItoIntegral hB.coord_isFilteredPreBrownianReal L Z t ω i₁ j₁ *
        matrixItoIntegral hB.coord_isFilteredPreBrownianReal L Z t ω i₂ j₂ ∂P =
      (L * Lᵀ) j₁ j₂ *
        ∫ q, Z q.1 q.2 i₁ * Z q.1 q.2 i₂ ∂((timeMeasure t).prod P) := by
  classical
  have := hB.isProbabilityMeasure
  let I₁ (k : p) (ω : Ω) : ℝ :=
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun s ω' ↦ Z s ω' i₁ * L j₁ k) t ω
  let I₂ (k : p) (ω : Ω) : ℝ :=
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun s ω' ↦ Z s ω' i₂ * L j₂ k) t ω
  have hmem₁ (k : p) : MemLp (I₁ k) 2 P :=
    (hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k)
      (brownianIntegrable_mul_const (hZ i₁) (L j₁ k)) t
  have hmem₂ (k : p) : MemLp (I₂ k) 2 P :=
    (hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k)
      (brownianIntegrable_mul_const (hZ i₂) (L j₂ k)) t
  have hprod : (fun ω ↦ matrixItoIntegral hB.coord_isFilteredPreBrownianReal L Z t ω i₁ j₁ *
      matrixItoIntegral hB.coord_isFilteredPreBrownianReal L Z t ω i₂ j₂) =
      fun ω ↦ ∑ k₁ : p, ∑ k₂ : p, I₁ k₁ ω * I₂ k₂ ω := by
    ext ω
    simp only [matrixItoIntegral_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum ..
  have hint_pair (k₁ k₂ : p) : Integrable (fun ω ↦ I₁ k₁ ω * I₂ k₂ ω) P :=
    (hmem₁ k₁).integrable_mul (hmem₂ k₂)
  rw [hprod, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_pair k₁ k₂]
  have hdiag (k₁ : p) : ∫ ω, ∑ k₂ : p, I₁ k₁ ω * I₂ k₂ ω ∂P =
      (L j₁ k₁ * L j₂ k₁) * ∫ q, Z q.1 q.2 i₁ * Z q.1 q.2 i₂ ∂((timeMeasure t).prod P) := by
    rw [integral_finsetSum _ fun k₂ _ ↦ hint_pair k₁ k₂]
    rw [Finset.sum_eq_single k₁]
    · have hcov := (hB.coord_isFilteredPreBrownianReal k₁).integral_mul_itoIntegral (hcB k₁)
        (brownianIntegrable_mul_const (hZ i₁) (L j₁ k₁))
        (brownianIntegrable_mul_const (hZ i₂) (L j₂ k₁)) t
      rw [hcov, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      ring
    · intro k₂ _ hne
      exact hB.integral_itoIntegral_mul_of_ne hne.symm (hcB k₁) (hcB k₂)
        (brownianIntegrable_mul_const (hZ i₁) (L j₁ k₁))
        (brownianIntegrable_mul_const (hZ i₂) (L j₂ k₂)) t
    · intro h; exact absurd (Finset.mem_univ k₁) h
  simp_rw [hdiag, ← Finset.sum_mul]
  congr 1

/-- **Entrywise Itô isometry** for matrix-valued Itô integrals driven by independent filtered
Brownian coordinates `B`:
`E[(I_{i j}(t))^2] = (L * Lᵀ)_{j j} * ∫_{[0,t]×Ω} (Z_s^i)^2 ds dP`. -/
theorem integral_sq_matrixItoIntegral_apply
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (L : Matrix p p ℝ) {Z : ℝ≥0 → Ω → (m → ℝ)}
    (hZ : ∀ i, BrownianIntegrable ℱ P (fun s ω ↦ Z s ω i))
    (t : ℝ≥0) (i : m) (j : p) :
    ∫ ω, (matrixItoIntegral hB.coord_isFilteredPreBrownianReal L Z t ω i j) ^ 2 ∂P =
      (L * Lᵀ) j j * ∫ q, (Z q.1 q.2 i) ^ 2 ∂((timeMeasure t).prod P) := by
  simpa only [sq] using integral_mul_matrixItoIntegral_apply hB hcB L hZ t i i j j

end MatrixItoIntegral

/-! ### Section 5: Concrete Positive and Negative Witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

/-- Positive witness: `correlatedWienerFromIndep 1 multiWienerCoord` on `MultiWienerSpace (Fin 2)`
is a `1`-correlated Wiener process. -/
theorem isCorrelatedWienerProcess_multiWiener_finTwo_one :
    IsCorrelatedWienerProcess (multiWienerFiltration (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (correlatedWienerFromIndep (1 : Matrix (Fin 2) (Fin 2) ℝ) (multiWienerCoord (κ := Fin 2)))
      (multiWienerMeasure (Fin 2)) := by
  have h := isCorrelatedWienerProcess_multiWiener (n := Fin 2) Matrix.PosSemidef.one
  simpa only [CFC.sqrt_one] using h

/-- Negative witness: the identically zero process is not a `1`-correlated Wiener process on
`MultiWienerSpace (Fin 2)`. -/
theorem not_isCorrelatedWienerProcess_zero_finTwo_one :
    ¬ IsCorrelatedWienerProcess (multiWienerFiltration (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ _ ↦ 0) (multiWienerMeasure (Fin 2)) := by
  intro h
  have hlaw := h.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ 1)
  have hmap : (multiWienerMeasure (Fin 2)).map
      (fun _ : MultiWienerSpace (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa using hlaw.map_eq
  have hdirac : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← hmap, Measure.map_const, measure_univ, one_smul]
  have hv := congrArg (fun μ ↦ Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; μ]) hdirac
  rw [variance_dirac, variance_eval_multivariateGaussian Matrix.PosSemidef.one (0 : Fin 2)] at hv
  norm_num at hv

/-- Negative sharpness witness: the identically zero process is not a `(-1)`-correlated Wiener
process on `MultiWienerSpace (Fin 2)` because `-1` is not positive semidefinite. -/
theorem not_isCorrelatedWienerProcess_neg_one_finTwo :
    ¬ IsCorrelatedWienerProcess (multiWienerFiltration (Fin 2)) (-1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ _ ↦ 0) (multiWienerMeasure (Fin 2)) := by
  intro h
  have hnonneg :
      0 ≤ (1 : Fin 2 → ℝ) ⬝ᵥ ((-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (1 : Fin 2 → ℝ)) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp h.posSemidef).2 1
  simp [dotProduct, Matrix.mulVec] at hnonneg
  linarith

/-- Positive witness: the 2-dimensional Ornstein–Uhlenbeck flow with `A = -1`, `B = 1`, `x₀ = 0`,
and `u = 0` on `MultiWienerSpace (Fin 2)` satisfies `IsLinearDiffusionSolution`. -/
theorem isLinearDiffusionSolution_ou_finTwo :
    let W := correlatedWienerFromIndep (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (multiWienerCoord (κ := Fin 2))
    let x : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ) := fun t ω ↦
      linearDiffusionFlow (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (fun s ↦ W s ω) t
    IsLinearDiffusionSolution (multiWienerFiltration (Fin 2))
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      W 0 0 x (multiWienerMeasure (Fin 2)) := by
  intro W x
  have h := isLinearDiffusionSolution_linearFeedback
    isCorrelatedWienerProcess_multiWiener_finTwo_one
    (fun ω ↦ continuous_correlatedWienerFromIndep 1 (fun j ↦ continuous_multiWienerCoord j ω))
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (0 : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ := (0 : MultiWienerSpace (Fin 2) → (Fin 2 → ℝ))) measurable_const
    (v := (0 : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ))) (adapted_const _ 0)
    (fun _ ↦ continuous_const)
  convert h using 1
  · ext t ω i; simp
  · ext t ω i
    have hf0 : (fun s : ℝ≥0 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (0 : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ)) s ω) = 0 := by
      ext s j; simp
    have hA : (-1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 * 0 = -1 := by simp
    dsimp only [x]
    rw [hA, hf0]
    rfl

/-- Negative witness: the identically zero process does not solve `dx_t = dW_t` on
`MultiWienerSpace (Fin 2)` when `W` is the standard `Fin 2` Wiener process. -/
theorem not_isLinearDiffusionSolution_zero_finTwo :
    let W := correlatedWienerFromIndep (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (multiWienerCoord (κ := Fin 2))
    ¬ IsLinearDiffusionSolution (multiWienerFiltration (Fin 2))
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      W 0 0 0 (multiWienerMeasure (Fin 2)) := by
  intro W h
  have hae : (fun ω : MultiWienerSpace (Fin 2) ↦ WithLp.toLp 2 (W 1 ω - W 0 ω)) =ᵐ[
      multiWienerMeasure (Fin 2)] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [h.ae_integral_eq 1] with ω hω
    have h0 : W 1 ω - W 0 ω = 0 := by simpa using hω.symm
    simp [h0]
  have hlaw := isCorrelatedWienerProcess_multiWiener_finTwo_one.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ 1)
  have hlaw_eq : (multiWienerMeasure (Fin 2)).map
      (fun ω : MultiWienerSpace (Fin 2) ↦ WithLp.toLp 2 (W 1 ω - W 0 ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [W] using hlaw.map_eq
  have hdirac : Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← hlaw_eq, Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hv := congrArg (fun μ ↦ Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; μ]) hdirac
  rw [variance_dirac, variance_eval_multivariateGaussian Matrix.PosSemidef.one (0 : Fin 2)] at hv
  norm_num at hv

end Witnesses

end ProbabilityTheory
