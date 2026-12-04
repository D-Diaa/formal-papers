/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.GaussianCotype
public import PaperLib.Analysis.GammaRadonifying.GaussianKahane
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

import PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gaussian.Defect
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Gaussian `K`-Convexity, Complex Mehler Semigroup, and Pisier Lens Contour

This module defines complex Gaussian `K`-convexity (`TauCeti.HasGaussianKConvexity`) via boundedness
of the first circular Wiener chaos projection on `L²(Ω; X)`, proves the Hilbert-space `K = 1`
theorem and non-vacuity witnesses, and builds the real and complex Mehler semigroup and Pisier
Möbius/lens-contour machinery used in `GammaSchattenDuality.lean` to prove Pisier's holomorphic
Mehler interpolation theorem for Schatten classes `SchattenEnd ℂ K p` (`1 < p < ∞`).

## Main declarations

* `TauCeti.HasGaussianKConvexity`, `TauCeti.hasGaussianKConvexity_def`,
  `TauCeti.hasGaussianKConvexity_iff`, `TauCeti.HasGaussianKConvexity.mono`: complex Gaussian
  `K`-convexity predicate and monotonicity.
* `TauCeti.innerProductSpace_hasGaussianKConvexity`: every complex inner product space is Gaussian
  `K`-convex with sharp constant `1`, together with domain-authentic positive and negative witnesses
  (`TauCeti.exists_hasGaussianKConvexity_and_not`).
* `TauCeti.map_realMehler_stdGaussian`, `TauCeti.eLpNorm_realMehler_le`: rotation invariance of
  `(stdGaussian E).prod (stdGaussian E)` and real Mehler contraction on `L²(stdGaussian E; X)` for
  any normed space `X` and `|r| ≤ 1`.
* `TauCeti.stdGaussianHermiteBasis`, `TauCeti.coeFn_stdGaussianHermiteBasis`,
  `TauCeti.multiDeg`, `TauCeti.multiDeg_def`, `TauCeti.complexMehlerL2`,
  `TauCeti.norm_complexMehlerL2_le`, `TauCeti.complexMehlerL2_basis`,
  `TauCeti.inner_stdGaussianHermiteBasis_complexMehlerL2`, `TauCeti.coeFn_complexMehlerL2_ofReal`,
  `TauCeti.differentiableOn_inner_complexMehlerL2`: orthonormal multivariate Hermite Hilbert basis,
  spectral complex Mehler semigroup on `L²(stdGaussian)`, identification with the real Mehler
  integral for `r ∈ [-1, 1]`, and holomorphicity of matrix coefficients.
* `TauCeti.pisierMobius`, `TauCeti.pisierMobius_def`, `TauCeti.norm_pisierMobius_le`,
  `TauCeti.pisierMobius_re_zero_eq_real`, `TauCeti.differentiableOn_pisierMobius`,
  `TauCeti.pisierLensCurve`, `TauCeti.pisierLensCurve_def`,
  `TauCeti.pisierLensCurve_eq_pisierMobius`, `TauCeti.pisierLensCurve_bounds`,
  `TauCeti.pisierLensCurve_neg`, `TauCeti.pisierLensCurve_endpoints`,
  `TauCeti.hasDerivAt_pisierLensCurve`, `TauCeti.norm_deriv_pisierLensCurve_le`,
  `TauCeti.integral_pisierLensCurve_monomial`: Pisier's Möbius strip map, lens contour, derivative
  bounds, and 1D Fundamental Theorem of Calculus monomial extraction identity.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
  Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace TauCeti

/-- A complex normed space `X` has **Gaussian `K`-convexity with constant `K_const`** when
`0 ≤ K_const` and for every `n : ℕ` and every `F : EuclideanSpace ℝ (Fin n × Fin 2) → X` in
`L²(stdGaussian)`, the circular first Wiener chaos projection coefficients
`c j = ∫ g, conj (circGauss g j) • F g ∂stdGaussian` satisfy
`complexGaussianSecondMoment c ≤ K_const * √(∫ g, ‖F g‖ ^ 2 ∂stdGaussian)`. -/
def HasGaussianKConvexity (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (K_const : ℝ) : Prop :=
  0 ≤ K_const ∧ ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n × Fin 2) → X),
    MemLp F 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) →
    complexGaussianSecondMoment
        (fun j : Fin n ↦ ∫ g, conj (circGauss g j) • F g
          ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) ≤
      K_const * √(∫ g, ‖F g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)))

theorem hasGaussianKConvexity_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K_const : ℝ} :
    HasGaussianKConvexity X K_const =
      (0 ≤ K_const ∧ ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n × Fin 2) → X),
        MemLp F 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) →
        complexGaussianSecondMoment
            (fun j : Fin n ↦ ∫ g, conj (circGauss g j) • F g
              ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) ≤
          K_const * √(∫ g, ‖F g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)))) := (rfl)

@[simp, grind =]
theorem hasGaussianKConvexity_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K_const : ℝ} :
    HasGaussianKConvexity X K_const ↔
      0 ≤ K_const ∧ ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n × Fin 2) → X),
        MemLp F 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) →
        complexGaussianSecondMoment
            (fun j : Fin n ↦ ∫ g, conj (circGauss g j) • F g
              ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) ≤
          K_const * √(∫ g, ‖F g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) := Iff.rfl

/-- Increasing the constant preserves `HasGaussianKConvexity`. -/
theorem HasGaussianKConvexity.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K₁ K₂ : ℝ} (h : HasGaussianKConvexity X K₁) (hle : K₁ ≤ K₂) :
    HasGaussianKConvexity X K₂ :=
  ⟨h.1.trans hle, fun n F hF ↦ (h.2 n F hF).trans <|
    mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)⟩

/-! ### Section 1: Hilbert-Space `K = 1` Witness and Non-Vacuity -/

section HilbertKConvexity

private lemma memLp_conj_circGauss {ι : Type*} [Fintype ι] (j : ι) (r : ℝ≥0∞) (hr : r ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ conj (circGauss g j)) r
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss j r hr)

private lemma integrable_conj_circGauss_smul {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : EuclideanSpace ℝ (ι × Fin 2) → X}
    (hF : MemLp F 2 (stdGaussian (EuclideanSpace ℝ (ι × Fin 2)))) (j : ι) :
    Integrable (fun g ↦ conj (circGauss g j) • F g)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
  have hmeas : AEStronglyMeasurable (fun g ↦ conj (circGauss g j) • F g)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) :=
    (MemLp.aestronglyMeasurable (memLp_conj_circGauss j 2 (by simp))).smul
      (MemLp.aestronglyMeasurable hF)
  refine ((MemLp.integrable_norm_pow (memLp_conj_circGauss j 2 (by simp)) two_ne_zero).add
    (MemLp.integrable_norm_pow hF two_ne_zero)).mono' hmeas (.of_forall fun g ↦ ?_)
  rw [norm_smul]
  dsimp only [Pi.add_apply]
  linarith [sq_nonneg (‖conj (circGauss g j)‖ - ‖F g‖),
    mul_nonneg (norm_nonneg (conj (circGauss g j))) (norm_nonneg (F g))]

private lemma memLp_smul_const {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞}
    {f : α → ℂ} (hf : MemLp f p μ) (v : E) :
    MemLp (fun x ↦ f x • v) p μ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).comp_memLp' hf

private lemma memLp_sum_finset {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_inner_of_memLp_two {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f g : α → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪f x, g x⟫_ℂ) μ :=
    (MemLp.aestronglyMeasurable hf).inner (MemLp.aestronglyMeasurable hg)
  refine ((MemLp.integrable_norm_pow hf two_ne_zero).add
    (MemLp.integrable_norm_pow hg two_ne_zero)).mono' hmeas (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hcs : ‖⟪f x, g x⟫_ℂ‖ ≤ ‖f x‖ * ‖g x‖ := norm_inner_le_norm _ _
  linarith [sq_nonneg (‖f x‖ - ‖g x‖), mul_nonneg (norm_nonneg (f x)) (norm_nonneg (g x))]

/-- **Every complex inner product space is Gaussian `K`-convex with sharp constant `1`:**
the circular Gaussian coordinates `circGauss g j` form an orthonormal system in `L²(stdGaussian)`,
so the first Wiener chaos projection is a contractive orthogonal projection. -/
theorem innerProductSpace_hasGaussianKConvexity (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    HasGaussianKConvexity H 1 := by
  refine ⟨zero_le_one, fun n F hF ↦ ?_⟩
  rw [one_mul, complexGaussianSecondMoment_innerProductSpace]
  refine Real.sqrt_le_sqrt ?_
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))
  let c : Fin n → H := fun j ↦ ∫ g, conj (circGauss g j) • F g ∂μ
  change ∑ j : Fin n, ‖c j‖ ^ 2 ≤ ∫ g, ‖F g‖ ^ 2 ∂μ
  by_cases hH : CompleteSpace H
  · let P : EuclideanSpace ℝ (Fin n × Fin 2) → H := fun g ↦ ∑ j : Fin n, circGauss g j • c j
    have hP_mem : MemLp P 2 μ :=
      memLp_sum_finset Finset.univ fun j _ ↦
        memLp_smul_const (memLp_circGauss j 2 (by simp)) (c j)
    have hint_FP : Integrable (fun g ↦ ⟪P g, F g⟫_ℂ) μ := integrable_inner_of_memLp_two hP_mem hF
    have hint_F : Integrable (fun g ↦ ‖F g‖ ^ 2) μ := MemLp.integrable_norm_pow hF two_ne_zero
    have hint_P : Integrable (fun g ↦ ‖P g‖ ^ 2) μ := MemLp.integrable_norm_pow hP_mem two_ne_zero
    have hFP_eq : ∫ g, (⟪P g, F g⟫_ℂ).re ∂μ = ∑ j : Fin n, ‖c j‖ ^ 2 := by
      have hexp (g : EuclideanSpace ℝ (Fin n × Fin 2)) : ⟪P g, F g⟫_ℂ =
          ∑ j : Fin n, ⟪c j, conj (circGauss g j) • F g⟫_ℂ := by
        dsimp only [P]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, mul_comm]
      have hint_j (j : Fin n) : Integrable (fun g ↦ ⟪c j, conj (circGauss g j) • F g⟫_ℂ) μ :=
        (innerSL ℂ (c j)).integrable_comp (integrable_conj_circGauss_smul hF j)
      have h1 : ∫ g, ⟪P g, F g⟫_ℂ ∂μ = ∑ j : Fin n, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [hexp]
        rw [integral_finsetSum _ fun j _ ↦ hint_j j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomm := (innerSL ℂ (c j)).integral_comp_comm (integrable_conj_circGauss_smul hF j)
        simp only [innerSL_apply_apply] at hcomm
        change ∫ g, ⟪c j, conj (circGauss g j) • F g⟫_ℂ ∂μ = _
        rw [hcomm]
        change ⟪c j, c j⟫_ℂ = _
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      have hre := RCLike.reCLM (K := ℂ).integral_comp_comm hint_FP
      simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
      rw [hre, h1, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
    have hPP_eq : ∫ g, ‖P g‖ ^ 2 ∂μ = ∑ j : Fin n, ‖c j‖ ^ 2 := by
      have h1 := complexGaussianSecondMoment_innerProductSpace c
      have h2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        complexGaussianSecondMoment_sq] at h2
      refine (integral_congr_ae (.of_forall fun g ↦ ?_)).trans h2
      dsimp only [P]; simp_rw [circGauss_def]
    have hpt (g : EuclideanSpace ℝ (Fin n × Fin 2)) :
        ‖F g - P g‖ ^ 2 = (‖F g‖ ^ 2 - 2 * (⟪P g, F g⟫_ℂ).re) + ‖P g‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re]
      have hsymm : (⟪F g, P g⟫_ℂ).re = (⟪P g, F g⟫_ℂ).re := by
        rw [← inner_conj_symm (P g) (F g), Complex.conj_re]
      linarith
    have hint_re : Integrable (fun g ↦ (⟪P g, F g⟫_ℂ).re) μ :=
      Complex.reCLM.integrable_comp hint_FP
    have hid : ∫ g, ‖F g - P g‖ ^ 2 ∂μ =
        (∫ g, ‖F g‖ ^ 2 ∂μ) - 2 * (∫ g, (⟪P g, F g⟫_ℂ).re ∂μ) + ∫ g, ‖P g‖ ^ 2 ∂μ := by
      simp_rw [hpt]
      have h1 := integral_add (f := fun g ↦ ‖F g‖ ^ 2 - 2 * (⟪P g, F g⟫_ℂ).re)
        (g := fun g ↦ ‖P g‖ ^ 2) (hint_F.sub (hint_re.const_mul 2)) hint_P
      have h2 := integral_sub (f := fun g ↦ ‖F g‖ ^ 2) (g := fun g ↦ 2 * (⟪P g, F g⟫_ℂ).re)
        hint_F (hint_re.const_mul 2)
      rw [h1, h2, integral_const_mul]
    have hnonneg : 0 ≤ ∫ g, ‖F g - P g‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hFP_eq, hPP_eq] at hid
    linarith
  · have hc0 (j : Fin n) : c j = 0 := integral_of_not_completeSpace hH
    have hsum0 : ∑ j : Fin n, ‖c j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hc0 j, norm_zero, zero_pow two_ne_zero]
    rw [hsum0]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Non-vacuity and sharpness witnesses for `HasGaussianKConvexity` on the nontrivial Hilbert space
`ℂ`: `ℂ` satisfies `HasGaussianKConvexity ℂ 1`, while `HasGaussianKConvexity ℂ (1 / 2)` fails. -/
theorem exists_hasGaussianKConvexity_and_not :
    HasGaussianKConvexity ℂ 1 ∧ ¬ HasGaussianKConvexity ℂ (1 / 2) := by
  refine ⟨innerProductSpace_hasGaussianKConvexity ℂ, fun h ↦ ?_⟩
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 1 × Fin 2))
  let F : EuclideanSpace ℝ (Fin 1 × Fin 2) → ℂ := fun g ↦ circGauss g 0
  have hF : MemLp F 2 μ := memLp_circGauss 0 2 (by simp)
  have hle := h.2 1 F hF
  have hc0 : (∫ g, conj (circGauss g 0) • F g ∂μ) = 1 := by
    simp only [F, smul_eq_mul]
    simpa using integral_conj_circGauss_mul (0 : Fin 1) 0
  have hlhs : complexGaussianSecondMoment
      (fun j : Fin 1 ↦ ∫ g, conj (circGauss g j) • F g ∂μ) = 1 := by
    rw [complexGaussianSecondMoment_innerProductSpace, Fin.sum_univ_one, hc0, norm_one, one_pow,
      Real.sqrt_one]
  have hrhs : ∫ g, ‖F g‖ ^ 2 ∂μ = 1 := by
    have h1 (g : EuclideanSpace ℝ (Fin 1 × Fin 2)) :
        ‖F g‖ ^ 2 = (conj (circGauss g 0) * circGauss g 0).re := by
      dsimp only [F]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [h1]
    have hint : Integrable (fun g ↦ conj (circGauss g 0) * circGauss g 0) μ := by
      simpa only [F, smul_eq_mul] using integrable_conj_circGauss_smul hF 0
    have hre := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hre
    rw [hre, integral_conj_circGauss_mul, ite_eq_left rfl, Complex.one_re]
  change complexGaussianSecondMoment (fun j : Fin 1 ↦ ∫ g, conj (circGauss g j) • F g ∂μ) ≤
    (1 / 2) * √(∫ g, ‖F g‖ ^ 2 ∂μ) at hle
  rw [hlhs, hrhs, Real.sqrt_one] at hle
  norm_num at hle

end HilbertKConvexity

/-! ### Section 2: Real Mehler Contraction and Multivariate Hermite Eigenrelation -/

section RealMehlerAndHermite

/-- Measure-preserving rotation invariance of `(stdGaussian E).prod (stdGaussian E)` under the real
Mehler map `(x, y) ↦ r • x + √(1 - r ^ 2) • y` (`|r| ≤ 1`). -/
theorem map_realMehler_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : |r| ≤ 1) :
    ((stdGaussian E).prod (stdGaussian E)).map
      (fun p : E × E ↦ r • p.1 + √(1 - r ^ 2) • p.2) = stdGaussian E := by
  have hr2 : r ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg r) hr
  let s : ℝ := √(1 - r ^ 2)
  have hrs : r ^ 2 + s ^ 2 = 1 := by dsimp only [s]; rw [Real.sq_sqrt (sub_nonneg.2 hr2)]; ring
  let T : E × E →L[ℝ] E :=
    (r • ContinuousLinearMap.id ℝ E).comp (.fst ℝ E E) +
      (s • ContinuousLinearMap.id ℝ E).comp (.snd ℝ E E)
  have hT_eq : (fun p : E × E ↦ r • p.1 + s • p.2) = ⇑T := by
    ext p; simp [T]
  rw [hT_eq]
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFunDual_prod,
    charFun_eq_charFunDual_toDualMap]
  have hinl : ((InnerProductSpace.toDualMap ℝ E z).comp T).comp (.inl ℝ E E) =
      innerSL ℝ (r • z) := by
    ext w
    simp [T, InnerProductSpace.toDualMap_apply_apply, mul_comm]
  have hinr : ((InnerProductSpace.toDualMap ℝ E z).comp T).comp (.inr ℝ E E) =
      innerSL ℝ (s • z) := by
    ext w
    simp [T, InnerProductSpace.toDualMap_apply_apply, mul_comm]
  rw [hinl, hinr, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add]
  simp only [innerSL_apply_norm, LinearIsometry.norm_map, norm_smul, Real.norm_eq_abs]
  congr 1
  norm_cast
  have hnorm : |r| ^ 2 * ‖z‖ ^ 2 + |s| ^ 2 * ‖z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [sq_abs, sq_abs, ← add_mul, hrs, one_mul]
  linarith [mul_pow |r| ‖z‖ 2, mul_pow |s| ‖z‖ 2, hnorm]

/-- **Real Mehler contraction on `L²(stdGaussian E; X)` for any normed space `X`:**
for every `r ∈ [-1, 1]` and `f : E → X` in `L²(stdGaussian E)`, the Ornstein–Uhlenbeck / Mehler
average `g ↦ ∫ g', f (r • g + √(1 - r²) • g') ∂stdGaussian E` satisfies
`eLpNorm (realMehler r f) 2 ≤ eLpNorm f 2`. -/
theorem eLpNorm_realMehler_le {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ} (hr : |r| ≤ 1) {f : E → X} (hf : MemLp f 2 (stdGaussian E)) :
    let μ := stdGaussian E
    let T : E × E → E := fun p ↦ r • p.1 + √(1 - r ^ 2) • p.2
    AEStronglyMeasurable (fun g ↦ ∫ g', f (T (g, g')) ∂μ) μ ∧
      (∀ᵐ g ∂μ, Integrable (fun g' ↦ f (T (g, g'))) μ) ∧
      eLpNorm (fun g ↦ ∫ g', f (T (g, g')) ∂μ) 2 μ ≤ eLpNorm f 2 μ := by
  intro μ T
  have hT_cont : Continuous T :=
    (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hmp : MeasurePreserving T (μ.prod μ) μ := ⟨hT_cont.measurable, map_realMehler_stdGaussian hr⟩
  have hfT : MemLp (f ∘ T) 2 (μ.prod μ) := hf.comp_measurePreserving hmp
  have hfT_int : Integrable (f ∘ T) (μ.prod μ) := hfT.integrable one_le_two
  have hae_int : ∀ᵐ g ∂μ, Integrable (fun g' ↦ f (T (g, g'))) μ := hfT_int.prod_right_ae
  have hmeas : AEStronglyMeasurable (fun g ↦ ∫ g', f (T (g, g')) ∂μ) μ :=
    hfT_int.1.integral_prod_right'
  refine ⟨hmeas, hae_int, ?_⟩
  have hprob : μ univ = 1 := measure_univ
  have hfT_aem : AEMeasurable (fun p : E × E ↦ ‖f (T p)‖ₑ) (μ.prod μ) :=
    hfT.aestronglyMeasurable.eNorm
  have hae_aem : ∀ᵐ g ∂μ, AEMeasurable (fun g' ↦ ‖f (T (g, g'))‖ₑ) μ :=
    hae_int.mono fun g hg ↦ hg.1.eNorm
  have hpt_ae : ∀ᵐ g ∂μ,
      ‖∫ g', f (T (g, g')) ∂μ‖ₑ ^ (2 : ℝ) ≤ ∫⁻ g', ‖f (T (g, g'))‖ₑ ^ (2 : ℝ) ∂μ := by
    filter_upwards [hae_aem] with g hg_aem
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hg_aem aemeasurable_const (g := fun _ ↦ 1)
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hprob] at hcs
    have hpow := ENNReal.rpow_le_rpow
      ((eNorm_integral_le_lintegral_eNorm _).trans hcs) zero_le_two
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at hpow
  have hlin_le : (∫⁻ g, ‖∫ g', f (T (g, g')) ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ∫⁻ g, ‖f g‖ₑ ^ (2 : ℝ) ∂μ := by
    calc ∫⁻ g, ‖∫ g', f (T (g, g')) ∂μ‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ g, ∫⁻ g', ‖f (T (g, g'))‖ₑ ^ (2 : ℝ) ∂μ ∂μ := lintegral_mono_ae hpt_ae
      _ = ∫⁻ p : E × E, ‖f (T p)‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) :=
          (lintegral_prod _ (hfT_aem.pow_const 2)).symm
      _ = ∫⁻ g, ‖f g‖ₑ ^ (2 : ℝ) ∂μ := by
          have h1 := eLpNorm_comp_measurePreserving (p := 2) (MemLp.aestronglyMeasurable hf) hmp
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              hfT.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              (MemLp.aestronglyMeasurable hf),
            ENNReal.toReal_ofNat] at h1
          have h2 := congrArg (· ^ (2 : ℝ)) h1
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0),
            ENNReal.rpow_one, ENNReal.rpow_one] at h2
          exact h2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (MemLp.aestronglyMeasurable hf),
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow hlin_le (by positivity)

private lemma integrable_aeval_hermite_affine (k : ℕ) (a b : ℝ) :
    Integrable (fun y : ℝ ↦ Polynomial.aeval (a + b * y) (Polynomial.hermite k))
      (gaussianReal 0 1) := by
  have h1 := (memLp_two_eval_gaussianReal 0 1
    ((hermiteℝ k).comp (Polynomial.C a + Polynomial.C b * Polynomial.X))).integrable one_le_two
  refine h1.congr (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, eval_hermiteℝ]

/-- **One-dimensional probabilists' Hermite Mehler eigenrelation:**
for every `m : ℕ`, `r ∈ [-1, 1]`, and `x ∈ ℝ`,
`∫ y : ℝ, H_m(r x + √(1 - r²) y) ∂N(0, 1) = r^m H_m(x)`. -/
private lemma integral_hermite_mehler_oneDim (m : ℕ) {r : ℝ} (hr : |r| ≤ 1) (x : ℝ) :
    ∫ y : ℝ, Polynomial.aeval (r * x + √(1 - r ^ 2) * y) (Polynomial.hermite m)
      ∂(gaussianReal 0 1) = r ^ m * Polynomial.aeval x (Polynomial.hermite m) := by
  have hr2 : r ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg r) hr
  let s : ℝ := √(1 - r ^ 2)
  have hrs : r ^ 2 + s ^ 2 = 1 := by dsimp only [s]; rw [Real.sq_sqrt (sub_nonneg.2 hr2)]; ring
  let γ : Measure ℝ := gaussianReal 0 1
  change ∫ y : ℝ, Polynomial.aeval (r * x + s * y) (Polynomial.hermite m) ∂γ =
    r ^ m * Polynomial.aeval x (Polynomial.hermite m)
  induction m generalizing x with
  | zero => simp [γ]
  | succ m ih =>
    let Q := Polynomial.hermite (m + 1)
    let gL : ℝ → ℝ := fun u ↦ ∫ y : ℝ, Polynomial.aeval (r * u + s * y) Q ∂γ
    let gR : ℝ → ℝ := fun u ↦ r ^ (m + 1) * Polynomial.aeval u Q
    have hQ'_aeval (z : ℝ) :
        Polynomial.aeval z (Polynomial.derivative Q) =
          ((m + 1 : ℕ) : ℝ) * Polynomial.aeval z (Polynomial.hermite m) := by
      dsimp only [Q]
      rw [Polynomial.derivative_hermite_succ, map_nsmul, nsmul_eq_mul]
    have hderiv_L (u : ℝ) :
        HasDerivAt gL
          (r * ((m + 1 : ℕ) : ℝ) *
            ∫ y : ℝ, Polynomial.aeval (r * u + s * y) (Polynomial.hermite m) ∂γ) u := by
      let M : ℝ := |r| * (|u| + 1) + |s|
      let B : ℝ → ℝ := fun y ↦
        |r| * (((m + 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (m + 1),
            |((Polynomial.hermite m).coeff k : ℝ)| * M ^ k * (1 + |y|) ^ k)
      have hB_int : Integrable B γ := by
        refine Integrable.const_mul (Integrable.const_mul ?_ _) _
        refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul ?_ _
        have hbinom (y : ℝ) : (1 + |y|) ^ k =
            ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * |y| ^ j := by
          rw [add_comm, add_pow]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hbinom]
        refine integrable_finsetSum _ fun j _ ↦ Integrable.const_mul ?_ _
        exact (integrable_pow_gaussianReal 0 1 j).norm.congr (.of_forall fun y ↦ by simp)
      have hbound (y v : ℝ) (hv : v ∈ Metric.ball u 1) :
          ‖((m + 1 : ℕ) : ℝ) * Polynomial.aeval (r * v + s * y) (Polynomial.hermite m) * r‖ ≤
            B y := by
        have hvu : |v| ≤ |u| + 1 := by
          have hd : |v - u| < 1 := by simpa [Real.dist_eq] using hv
          linarith [abs_sub_abs_le_abs_sub v u]
        have hzy : |r * v + s * y| ≤ M * (1 + |y|) := by
          calc |r * v + s * y| ≤ |r| * |v| + |s| * |y| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ |r| * (|u| + 1) + |s| * |y| := by gcongr
            _ ≤ M + M * |y| := by
                have h2 : |s| ≤ M := by
                  dsimp only [M]
                  linarith [mul_nonneg (abs_nonneg r) (by positivity : 0 ≤ |u| + 1)]
                nlinarith [abs_nonneg s, abs_nonneg y, mul_le_mul_of_nonneg_right h2 (abs_nonneg y)]
            _ = M * (1 + |y|) := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm _ |r|, Nat.abs_cast]
        dsimp only [B]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (abs_nonneg r)
        rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_hermite]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [zsmul_eq_mul, abs_mul, abs_pow, mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzy k) (abs_nonneg _)
      have hmeas_F (v : ℝ) :
          AEStronglyMeasurable (fun y : ℝ ↦ Polynomial.aeval (r * v + s * y) Q) γ :=
        (integrable_aeval_hermite_affine (m + 1) (r * v) s).aestronglyMeasurable
      have hmeas_F' :
          AEStronglyMeasurable
            (fun y : ℝ ↦ ((m + 1 : ℕ) : ℝ) *
              Polynomial.aeval (r * u + s * y) (Polynomial.hermite m) * r) γ :=
        ((integrable_aeval_hermite_affine m (r * u) s).const_mul _ |>.mul_const
          _).aestronglyMeasurable
      have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds u zero_lt_one)
        (.of_forall hmeas_F)
        (integrable_aeval_hermite_affine (m + 1) (r * u) s)
        hmeas_F'
        (.of_forall fun y v hv ↦ hbound y v hv)
        hB_int
        (.of_forall fun y v _ ↦ by
          have h1 : HasDerivAt (fun w : ℝ ↦ r * w + s * y) r v := by
            simpa using ((hasDerivAt_id v).const_mul r).add_const (s * y)
          have h2 := (Q.hasDerivAt_aeval (r * v + s * y)).comp v h1
          rw [hQ'_aeval] at h2
          exact h2)
      refine hhd.2.congr_deriv ?_
      have hrw : (fun y : ℝ ↦ ((m + 1 : ℕ) : ℝ) *
          Polynomial.aeval (r * u + s * y) (Polynomial.hermite m) * r) =
          fun y : ℝ ↦ (r * ((m + 1 : ℕ) : ℝ)) *
            Polynomial.aeval (r * u + s * y) (Polynomial.hermite m) := by
        ext y; ring
      rw [hrw, integral_const_mul]
    have hderiv_R (u : ℝ) :
        HasDerivAt gR
          (r ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * Polynomial.aeval u (Polynomial.hermite m))) u := by
      have h1 := (Q.hasDerivAt_aeval u).const_mul (r ^ (m + 1))
      rwa [hQ'_aeval] at h1
    have hderiv_diff (u : ℝ) : HasDerivAt (fun v ↦ gL v - gR v) 0 u := by
      have hdL := hderiv_L u
      rw [ih u, show r * ((m + 1 : ℕ) : ℝ) * (r ^ m * Polynomial.aeval u (Polynomial.hermite m)) =
        r ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * Polynomial.aeval u (Polynomial.hermite m)) by ring]
        at hdL
      have hsub := hdL.sub (hderiv_R u)
      rw [sub_self] at hsub
      exact hsub
    have hconst (u : ℝ) : gL u - gR u = gL 0 - gR 0 :=
      is_const_of_deriv_eq_zero (fun v ↦ (hderiv_diff v).differentiableAt)
        (fun v ↦ (hderiv_diff v).deriv) u 0
    have hH_zero : ∫ z : ℝ, Polynomial.aeval z Q ∂γ = 0 := by
      have h0 := integral_hermite_mul_hermite_gaussianReal (m + 1) 0
      simpa [Q, Polynomial.hermite_zero] using h0
    have hgR_int_val : ∫ u : ℝ, gR u ∂γ = 0 := by
      dsimp only [gR]
      rw [integral_const_mul, hH_zero, mul_zero]
    have hmap : (γ.prod γ).map (fun p : ℝ × ℝ ↦ r * p.1 + s * p.2) = γ :=
      TauCeti.Probability.gaussianReal_map_linear_combination r s hrs
    have hint_Q : Integrable (fun z : ℝ ↦ Polynomial.aeval z Q) γ :=
      (integrable_aeval_hermite_affine (m + 1) 0 1).congr
        (.of_forall fun z ↦ by dsimp only [Q]; rw [zero_add, one_mul])
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Polynomial.aeval (r * p.1 + s * p.2) Q)
        (γ.prod γ) :=
      MeasurePreserving.integrable_comp_of_integrable ⟨by fun_prop, hmap⟩ hint_Q
    have hgL_int_val : ∫ u : ℝ, gL u ∂γ = 0 := by
      dsimp only [gL]
      rw [← integral_prod _ hint_prod]
      have hmap_int := integral_map (μ := γ.prod γ) (φ := fun p : ℝ × ℝ ↦ r * p.1 + s * p.2)
        (by fun_prop) (f := fun z : ℝ ↦ Polynomial.aeval z Q)
        (by rw [hmap]; exact hint_Q.aestronglyMeasurable)
      rw [hmap] at hmap_int
      exact hmap_int.symm.trans hH_zero
    have hgL_int : Integrable gL γ := hint_prod.integral_prod_left
    have hgR_int : Integrable gR γ := hint_Q.const_mul _
    have hzero_const : gL 0 - gR 0 = 0 := by
      have h1 : ∫ u : ℝ, (gL u - gR u) ∂γ = gL 0 - gR 0 := by
        simp_rw [hconst]
        simp [γ]
      rw [integral_sub hgL_int hgR_int, hgL_int_val, hgR_int_val, sub_zero] at h1
      exact h1.symm
    exact sub_eq_zero.1 ((hconst x).trans hzero_const)

end RealMehlerAndHermite

/-! ### Section 3: Complex Mehler Semigroup on `L²(stdGaussian)` via Hermite Basis -/

section ComplexMehler

private abbrev GaussSpace (ι : Type*) := EuclideanSpace ℝ ι

private abbrev gaussPiMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)

private lemma measurePreserving_toLp_gauss (ι : Type*) [Fintype ι] :
    MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → GaussSpace ι)
      (gaussPiMeasure ι) (stdGaussian (GaussSpace ι)) :=
  ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩

private lemma measurePreserving_ofLp_gauss (ι : Type*) [Fintype ι] :
    MeasurePreserving (WithLp.ofLp : GaussSpace ι → (ι → ℝ))
      (stdGaussian (GaussSpace ι)) (gaussPiMeasure ι) := by
  refine ⟨(PiLp.continuous_ofLp 2 _).measurable, ?_⟩
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  exact Measure.map_id

/-- Measure-preserving `L²` isometric equivalence between `L²(stdGaussian (GaussSpace ι))` and
`L²(gaussPiMeasure ι)`. -/
private def gaussL2Equiv (ι : Type*) [Fintype ι] :
    Lp ℂ 2 (stdGaussian (GaussSpace ι)) ≃ₗᵢ[ℂ] Lp ℂ 2 (gaussPiMeasure ι) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_toLp_gauss ι) (measurePreserving_ofLp_gauss ι)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Orthonormal multivariate Hermite Hilbert basis on
`L²(stdGaussian (EuclideanSpace ℝ ι))`. -/
def stdGaussianHermiteBasis (ι : Type*) [Fintype ι] :
    HilbertBasis (ι → ℕ) ℂ
      (Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι))) :=
  (gaussianHermitePiBasis ℂ ι).mapₗᵢ (gaussL2Equiv ι).symm

/-- Almost-everywhere evaluation of the `a`-th multivariate Hermite basis function. -/
theorem coeFn_stdGaussianHermiteBasis {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    ⇑(stdGaussianHermiteBasis ι a) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun g : EuclideanSpace ℝ ι ↦
        ∏ i : ι,
          (((Polynomial.aeval (g i) (Polynomial.hermite (a i)) /
            √((a i).factorial : ℝ)) : ℝ) : ℂ) := by
  rw [stdGaussianHermiteBasis, HilbertBasis.mapₗᵢ_apply, gaussL2Equiv]
  refine (Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (measurePreserving_toLp_gauss ι) (measurePreserving_ofLp_gauss ι)
    (Eventually.of_forall fun _ ↦ rfl)
    (gaussianHermitePiBasis ℂ ι a)).trans ?_
  have hae := (measurePreserving_ofLp_gauss ι).quasiMeasurePreserving.ae_eq_comp
    (coeFn_gaussianHermitePiBasis ℂ ι a)
  filter_upwards [hae] with g hg
  simpa only [Function.comp_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_eq_complex_ofReal]
    using hg

/-- Total degree `∑ i, a i` of a multivariate Hermite multi-index `a`. -/
def multiDeg {ι : Type*} [Fintype ι] (a : ι → ℕ) : ℕ :=
  ∑ i : ι, a i

/-- Definitional unfolding lemma for `TauCeti.multiDeg`. -/
theorem multiDeg_def {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    multiDeg a = ∑ i : ι, a i := by
  rw [multiDeg]

/-- Bounded sequence `(w ^ multiDeg a)_a` in `ℓ^∞` whenever `‖w‖ ≤ 1`. -/
private def mehlerEigenSeq (ι : Type*) [Fintype ι] (w : ℂ) : ℓ^∞(ι → ℕ, ℂ) :=
  if hw : ‖w‖ ≤ 1 then
    ⟨fun a ↦ w ^ multiDeg a, ⟨1, by
      rintro _ ⟨a, rfl⟩
      dsimp only
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg w) hw⟩⟩
  else 0

private lemma mehlerEigenSeq_apply {ι : Type*} [Fintype ι] {w : ℂ} (hw : ‖w‖ ≤ 1)
    (a : ι → ℕ) :
    mehlerEigenSeq ι w a = w ^ multiDeg a := by
  dsimp only [mehlerEigenSeq]; rw [dite_eq_left hw]

private lemma norm_mehlerEigenSeq_le {ι : Type*} [Fintype ι] {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖mehlerEigenSeq ι w‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun a ↦ ?_
  rw [mehlerEigenSeq_apply hw, norm_pow]
  exact pow_le_one₀ (norm_nonneg w) hw

/-- **Complex Mehler operator on `L²(stdGaussian)`** for `‖w‖ ≤ 1`, defined via spectral
multiplication `a ↦ w ^ multiDeg a` in the multivariate Hermite Hilbert basis. -/
def complexMehlerL2 (ι : Type*) [Fintype ι] (w : ℂ) :
    Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
  (stdGaussianHermiteBasis ι).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) (mehlerEigenSeq ι w)).comp
      (stdGaussianHermiteBasis ι).repr.toContinuousLinearEquiv.toContinuousLinearMap)

section ComplexMehlerProps

variable {ι : Type*} [Fintype ι]

/-- Contraction bound `‖complexMehlerL2 ι w‖ ≤ 1` for every `‖w‖ ≤ 1`. -/
theorem norm_complexMehlerL2_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖complexMehlerL2 ι w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  dsimp only [complexMehlerL2]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]
  calc ‖lp.diagonalCLM (p := 2) (mehlerEigenSeq ι w) ((stdGaussianHermiteBasis ι).repr f)‖
      ≤ ‖lp.diagonalCLM (p := 2) (mehlerEigenSeq ι w)‖ *
          ‖(stdGaussianHermiteBasis ι).repr f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := by
        rw [lp.norm_diagonalCLM, LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_mehlerEigenSeq_le hw) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Eigenvalue action of `complexMehlerL2 ι w` on multivariate Hermite basis vectors. -/
theorem complexMehlerL2_basis {w : ℂ} (hw : ‖w‖ ≤ 1) (a : ι → ℕ) :
    complexMehlerL2 ι w (stdGaussianHermiteBasis ι a) =
      (w ^ multiDeg a) • stdGaussianHermiteBasis ι a := by
  classical
  apply (stdGaussianHermiteBasis ι).repr.injective
  rw [map_smul]
  dsimp only [complexMehlerL2]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply,
    HilbertBasis.repr_self]
  ext b
  simp only [lp.diagonalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mehlerEigenSeq_apply hw, lp.single_apply]
  by_cases hba : b = a
  · subst hba; simp
  · simp [hba]

/-- Hermite coefficient formula `⟪H_a, complexMehlerL2 ι w f⟫ = w ^ multiDeg a * ⟪H_a, f⟫`. -/
theorem inner_stdGaussianHermiteBasis_complexMehlerL2 {w : ℂ} (hw : ‖w‖ ≤ 1)
    (a : ι → ℕ)
    (f : Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    ⟪stdGaussianHermiteBasis ι a, complexMehlerL2 ι w f⟫_ℂ =
      w ^ multiDeg a * ⟪stdGaussianHermiteBasis ι a, f⟫_ℂ := by
  calc ⟪stdGaussianHermiteBasis ι a, complexMehlerL2 ι w f⟫_ℂ
      = ((stdGaussianHermiteBasis ι).repr (complexMehlerL2 ι w f)) a :=
          ((stdGaussianHermiteBasis ι).repr_apply_apply _ a).symm
    _ = (lp.diagonalCLM (p := 2) (mehlerEigenSeq ι w)
          ((stdGaussianHermiteBasis ι).repr f)) a := by
          dsimp only [complexMehlerL2]
          simp only [ContinuousLinearMap.comp_apply,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.apply_symm_apply]
    _ = w ^ multiDeg a * ⟪stdGaussianHermiteBasis ι a, f⟫_ℂ := by
          rw [lp.diagonalCLM_apply, mehlerEigenSeq_apply hw,
            (stdGaussianHermiteBasis ι).repr_apply_apply]

/-- **Multivariate Hermite Mehler eigenrelation on `GaussSpace ι`:**
for `r ∈ [-1, 1]` and `a : ι → ℕ`, the real Mehler average of the `a`-th multivariate
Hermite basis function equals `r ^ multiDeg a` times itself everywhere. -/
private lemma integral_prod_hermite_realMehler {r : ℝ} (hr : |r| ≤ 1)
    (a : ι → ℕ) (g : GaussSpace ι) :
    ∫ g' : GaussSpace ι,
        (∏ i : ι,
          (((Polynomial.aeval (r * g i + √(1 - r ^ 2) * g' i) (Polynomial.hermite (a i)) /
            √((a i).factorial : ℝ)) : ℝ) : ℂ))
        ∂stdGaussian (GaussSpace ι) =
      ((r : ℂ) ^ multiDeg a) *
        ∏ i : ι,
          (((Polynomial.aeval (g i) (Polynomial.hermite (a i)) /
            √((a i).factorial : ℝ)) : ℝ) : ℂ) := by
  let s : ℝ := √(1 - r ^ 2)
  let factor (i : ι) (y : ℝ) : ℂ :=
    (((Polynomial.aeval (r * g i + s * y) (Polynomial.hermite (a i)) /
      √((a i).factorial : ℝ)) : ℝ) : ℂ)
  have hmp := measurePreserving_toLp_gauss ι
  have hmeas_prod : Measurable (fun y : GaussSpace ι ↦ ∏ i : ι, factor i (y i)) :=
    Finset.measurable_prod _ fun i _ ↦ by
      dsimp only [factor]
      have hc : Continuous fun y : GaussSpace ι ↦
          (((Polynomial.aeval (r * g i + s * y i) (Polynomial.hermite (a i)) /
            √((a i).factorial : ℝ)) : ℝ) : ℂ) := by
        have h1 : Continuous fun y : GaussSpace ι ↦ r * g i + s * y i :=
          continuous_const.add (continuous_const.mul (EuclideanSpace.proj i).continuous)
        have h2 : Continuous fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite (a i)) := by
          simpa only [eval_hermiteℝ] using (hermiteℝ (a i)).continuous
        exact Complex.continuous_ofReal.comp ((h2.comp h1).div_const _)
      exact hc.measurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_prod.aestronglyMeasurable]
  change ∫ x : ι → ℝ, (∏ i : ι, factor i (x i)) ∂gaussPiMeasure ι = _
  rw [integral_fintype_prod_eq_prod]
  have h1d (i : ι) :
      ∫ y : ℝ, factor i y ∂gaussianReal 0 1 =
        (r : ℂ) ^ a i *
          (((Polynomial.aeval (g i) (Polynomial.hermite (a i)) /
            √((a i).factorial : ℝ)) : ℝ) : ℂ) := by
    dsimp only [factor]
    have hre : (fun y : ℝ ↦ (((Polynomial.aeval (r * g i + s * y) (Polynomial.hermite (a i)) /
          √((a i).factorial : ℝ)) : ℝ) : ℂ)) =
        fun y : ℝ ↦ ((Polynomial.aeval (r * g i + s * y) (Polynomial.hermite (a i)) : ℝ) : ℂ) *
          (((√((a i).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
      ext y; push_cast; ring
    rw [hre, integral_mul_const]
    have hofR := Complex.ofRealCLM.integral_comp_comm
      (integrable_aeval_hermite_affine (a i) (r * g i) s)
    simp only [Complex.ofRealCLM_apply] at hofR
    change (∫ y : ℝ, ((Polynomial.aeval (r * g i + s * y)
      (Polynomial.hermite (a i)) : ℝ) : ℂ) ∂gaussianReal 0 1) * _ = _
    rw [hofR, integral_hermite_mehler_oneDim (a i) hr (g i)]
    push_cast; ring
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

private lemma measurePreserving_realMehler_rot {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : |r| ≤ 1) :
    let μ := stdGaussian E
    let s : ℝ := √(1 - r ^ 2)
    let Φ : E × E →L[ℝ] E × E :=
      ContinuousLinearMap.prod
        ((r • ContinuousLinearMap.id ℝ E).comp (.fst ℝ E E) +
          (s • ContinuousLinearMap.id ℝ E).comp (.snd ℝ E E))
        ((s • ContinuousLinearMap.id ℝ E).comp (.fst ℝ E E) -
          (r • ContinuousLinearMap.id ℝ E).comp (.snd ℝ E E))
    MeasurePreserving Φ (μ.prod μ) (μ.prod μ) := by
  intro μ s Φ
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    dsimp only [s]
    have hr2 : r ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg r) hr
    rw [Real.sq_sqrt (sub_nonneg.2 hr2)]; ring
  refine ⟨Φ.continuous.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  let L₁ : StrongDual ℝ E := L.comp (.inl ℝ E E)
  let L₂ : StrongDual ℝ E := L.comp (.inr ℝ E E)
  let v₁ : E := (InnerProductSpace.toDual ℝ E).symm L₁
  let v₂ : E := (InnerProductSpace.toDual ℝ E).symm L₂
  have hL₁_eq : L₁ = innerSL ℝ v₁ := by
    ext x; exact InnerProductSpace.toDual_symm_apply.symm
  have hL₂_eq : L₂ = innerSL ℝ v₂ := by
    ext x; exact InnerProductSpace.toDual_symm_apply.symm
  have hLΦ1 : (L.comp Φ).comp (.inl ℝ E E) = innerSL ℝ (r • v₁ + s • v₂) := by
    ext x
    have hdecomp : Φ (x, 0) = (r • x, s • x) := by simp [Φ]
    change L (Φ (x, 0)) = ⟪r • v₁ + s • v₂, x⟫_ℝ
    have hlin : (r • x, s • x) = (ContinuousLinearMap.inl ℝ E E) (r • x) +
        (ContinuousLinearMap.inr ℝ E E) (s • x) := by simp
    rw [hdecomp, hlin, map_add]
    change L₁ (r • x) + L₂ (s • x) = _
    rw [hL₁_eq, hL₂_eq]
    simp [inner_add_left, inner_smul_left]
  have hLΦ2 : (L.comp Φ).comp (.inr ℝ E E) = innerSL ℝ (s • v₁ - r • v₂) := by
    ext x
    have hdecomp : Φ (0, x) = (s • x, -(r • x)) := by simp [Φ]
    change L (Φ (0, x)) = ⟪s • v₁ - r • v₂, x⟫_ℝ
    have hlin : (s • x, -(r • x)) = (ContinuousLinearMap.inl ℝ E E) (s • x) -
        (ContinuousLinearMap.inr ℝ E E) (r • x) := by ext <;> simp
    rw [hdecomp, hlin, map_sub]
    change L₁ (s • x) - L₂ (r • x) = _
    rw [hL₁_eq, hL₂_eq]
    simp [inner_sub_left, inner_smul_left]
  rw [hLΦ1, hLΦ2, show L.comp (.inl ℝ E E) = L₁ from rfl,
    show L.comp (.inr ℝ E E) = L₂ from rfl, hL₁_eq, hL₂_eq,
    charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, charFunDual_stdGaussian,
    ← Complex.exp_add, ← Complex.exp_add]
  simp only [innerSL_apply_norm]
  congr 1; norm_cast
  have hpyth : ‖r • v₁ + s • v₂‖ ^ 2 + ‖s • v₁ - r • v₂‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    calc r ^ 2 * ‖v₁‖ ^ 2 + 2 * (r * (s * ⟪v₁, v₂⟫_ℝ)) + s ^ 2 * ‖v₂‖ ^ 2 +
          (s ^ 2 * ‖v₁‖ ^ 2 - 2 * (s * (r * ⟪v₁, v₂⟫_ℝ)) + r ^ 2 * ‖v₂‖ ^ 2)
        = (r ^ 2 + s ^ 2) * ‖v₁‖ ^ 2 + (r ^ 2 + s ^ 2) * ‖v₂‖ ^ 2 := by ring
      _ = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by rw [hrs, one_mul, one_mul]
  linarith [hpyth]

/-- **Identification of `complexMehlerL2` at real parameters `r ∈ [-1, 1]` with the real Mehler
integral:** for every `f : Lp ℂ 2 (stdGaussian)` and `r ∈ [-1, 1]`, `complexMehlerL2 ι r f` agrees
almost everywhere with `g ↦ ∫ g', f (r • g + √(1 - r²) • g') ∂stdGaussian`. -/
theorem coeFn_complexMehlerL2_ofReal {r : ℝ} (hr : |r| ≤ 1)
    (f : Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    ⇑(complexMehlerL2 ι (r : ℂ) f) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun g ↦ ∫ g', f (r • g + √(1 - r ^ 2) • g')
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  let μ := stdGaussian (GaussSpace ι)
  let T : GaussSpace ι × GaussSpace ι → GaussSpace ι := fun p ↦ r • p.1 + √(1 - r ^ 2) • p.2
  have hrc : ‖(r : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨-, -, hM_bound⟩ := eLpNorm_realMehler_le hr (Lp.memLp f)
  have hM_memLp : MemLp (fun g ↦ ∫ g', f (T (g, g')) ∂μ) 2 μ :=
    hM_bound.trans_lt (Lp.eLpNorm_lt_top f)
  let Mf : Lp ℂ 2 μ := hM_memLp.toLp _
  suffices hEq : complexMehlerL2 ι (r : ℂ) f = Mf by
    rw [hEq]; exact hM_memLp.coeFn_toLp
  apply (stdGaussianHermiteBasis ι).repr.injective
  ext a
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_stdGaussianHermiteBasis_complexMehlerL2 hrc a f]
  let Ψ : GaussSpace ι → ℂ := fun g ↦
    ∏ i : ι,
      (((Polynomial.aeval (g i) (Polynomial.hermite (a i)) /
        √((a i).factorial : ℝ)) : ℝ) : ℂ)
  have hΨ_ae : ⇑(stdGaussianHermiteBasis ι a) =ᵐ[μ] Ψ := coeFn_stdGaussianHermiteBasis a
  have hΨ_real (g : GaussSpace ι) : conj (Ψ g) = Ψ g := by
    dsimp only [Ψ]
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Complex.conj_ofReal _
  have hT_cont : Continuous T := by
    change Continuous fun p : GaussSpace ι × GaussSpace ι ↦ r • p.1 + √(1 - r ^ 2) • p.2
    fun_prop
  have hmp_T : MeasurePreserving T (μ.prod μ) μ :=
    ⟨hT_cont.measurable, map_realMehler_stdGaussian hr⟩
  let s : ℝ := √(1 - r ^ 2)
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    dsimp only [s]
    have hr2 : r ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg r) hr
    rw [Real.sq_sqrt (sub_nonneg.2 hr2)]; ring
  let Φ : GaussSpace ι × GaussSpace ι →L[ℝ] GaussSpace ι × GaussSpace ι :=
    ContinuousLinearMap.prod
      ((r • ContinuousLinearMap.id ℝ (GaussSpace ι)).comp (.fst ℝ _ _) +
        (s • ContinuousLinearMap.id ℝ (GaussSpace ι)).comp (.snd ℝ _ _))
      ((s • ContinuousLinearMap.id ℝ (GaussSpace ι)).comp (.fst ℝ _ _) -
        (r • ContinuousLinearMap.id ℝ (GaussSpace ι)).comp (.snd ℝ _ _))
  have hΦ_fst (p : GaussSpace ι × GaussSpace ι) : (Φ p).1 = T p := rfl
  have hT_Φ (p : GaussSpace ι × GaussSpace ι) : T (Φ p) = p.1 := by
    ext i
    change r * (r * p.1 i + s * p.2 i) + s * (s * p.1 i - r * p.2 i) = p.1 i
    calc r * (r * p.1 i + s * p.2 i) + s * (s * p.1 i - r * p.2 i)
        = (r ^ 2 + s ^ 2) * p.1 i := by ring
      _ = p.1 i := by rw [hrs, one_mul]
  have hmp_Φ : MeasurePreserving Φ (μ.prod μ) (μ.prod μ) :=
    measurePreserving_realMehler_rot (E := GaussSpace ι) hr
  have hΨ_memLp : MemLp Ψ 2 μ :=
    (Lp.memLp (stdGaussianHermiteBasis ι a)).ae_eq hΨ_ae
  have hprod_int1 : Integrable (fun p : GaussSpace ι × GaussSpace ι ↦ Ψ p.1 * f (T p))
      (μ.prod μ) := by
    have h1 : MemLp (fun p : GaussSpace ι × GaussSpace ι ↦ Ψ p.1) 2 (μ.prod μ) :=
      hΨ_memLp.comp_measurePreserving measurePreserving_fst
    have h2 : MemLp (fun p : GaussSpace ι × GaussSpace ι ↦ f (T p)) 2 (μ.prod μ) :=
      (Lp.memLp f).comp_measurePreserving hmp_T
    have hm : AEStronglyMeasurable (fun p : GaussSpace ι × GaussSpace ι ↦ Ψ p.1 * f (T p))
        (μ.prod μ) := h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
    refine ((MemLp.integrable_norm_pow h1 two_ne_zero).add
      (MemLp.integrable_norm_pow h2 two_ne_zero)).mono' hm (.of_forall fun p ↦ ?_)
    rw [norm_mul]; dsimp only [Pi.add_apply]
    linarith [sq_nonneg (‖Ψ p.1‖ - ‖f (T p)‖),
      mul_nonneg (norm_nonneg (Ψ p.1)) (norm_nonneg (f (T p)))]
  have hprod_int2 : Integrable (fun p : GaussSpace ι × GaussSpace ι ↦ Ψ (T p) * f p.1)
      (μ.prod μ) := by
    have hcomp := hmp_Φ.integrable_comp_of_integrable hprod_int1
    refine hcomp.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hΦ_fst p, hT_Φ p]
  have hswap : ∫ p : GaussSpace ι × GaussSpace ι, Ψ p.1 * f (T p) ∂(μ.prod μ) =
      ∫ p : GaussSpace ι × GaussSpace ι, Ψ (T p) * f p.1 ∂(μ.prod μ) := by
    have hmap_int := integral_map (μ := μ.prod μ) (φ := Φ) hmp_Φ.measurable.aemeasurable
      (f := fun p : GaussSpace ι × GaussSpace ι ↦ Ψ p.1 * f (T p))
      (by rw [hmp_Φ.map_eq]; exact hprod_int1.aestronglyMeasurable)
    rw [hmp_Φ.map_eq] at hmap_int
    refine hmap_int.trans (integral_congr_ae (.of_forall fun p ↦ ?_))
    dsimp only; rw [hΦ_fst p, hT_Φ p]
  rw [L2.inner_def, L2.inner_def]
  have hlhs : ∫ g : GaussSpace ι, ⟪stdGaussianHermiteBasis ι a g, Mf g⟫_ℂ ∂μ =
      ∫ p : GaussSpace ι × GaussSpace ι, Ψ p.1 * f (T p) ∂(μ.prod μ) := by
    rw [integral_prod _ hprod_int1]
    refine integral_congr_ae ?_
    filter_upwards [hΨ_ae, hM_memLp.coeFn_toLp] with g hgΨ hgM
    rw [hgΨ, hgM, RCLike.inner_apply, hΨ_real g, mul_comm, ← integral_const_mul]
  have hrhs : ((r : ℂ) ^ multiDeg a) *
        ∫ g : GaussSpace ι, ⟪stdGaussianHermiteBasis ι a g, f g⟫_ℂ ∂μ =
      ∫ p : GaussSpace ι × GaussSpace ι, Ψ (T p) * f p.1 ∂(μ.prod μ) := by
    rw [integral_prod _ hprod_int2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hΨ_ae] with z hzΨ
    rw [hzΨ, RCLike.inner_apply, hΨ_real z, mul_comm (f z) (Ψ z), ← mul_assoc,
      ← integral_prod_hermite_realMehler hr a z, ← integral_mul_const]
    rfl
  exact hlhs.symm ▸ hrhs.symm ▸ hswap.symm

end ComplexMehlerProps

end ComplexMehler

/-! ### Section 4: Pisier's Möbius Strip Map, Holomorphic Pairing, and Lens Contour Extraction -/

section PisierLensContour

/-- Pisier's scaled Möbius map `ζ ↦ ε * (1 - w)/(1 + w)` with
`w = exp(I * (π / 2) * (ζ + I * b))`, scaled by `ε` (typically `ε = ±(1 / 2)`). -/
def pisierMobius (ε b : ℝ) (ζ : ℂ) : ℂ :=
  let w : ℂ := Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ)))
  (ε : ℂ) * ((1 - w) / (1 + w))

/-- Definitional unfolding lemma for `TauCeti.pisierMobius`. -/
theorem pisierMobius_def (ε b : ℝ) (ζ : ℂ) :
    pisierMobius ε b ζ =
      (ε : ℂ) * ((1 - Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          (ζ + Complex.I * (b : ℂ)))) /
        (1 + Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          (ζ + Complex.I * (b : ℂ))))) := by
  rw [pisierMobius]

private lemma pisierMobius_exp_eq (b : ℝ) (ζ : ℂ) :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ))) =
      (Real.exp (-(Real.pi / 2) * (ζ.im + b)) : ℂ) *
        ((Real.cos (Real.pi / 2 * ζ.re) : ℂ) +
          (Real.sin (Real.pi / 2 * ζ.re) : ℂ) * Complex.I) := by
  have hexp_eq : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ)) =
      ((-(Real.pi / 2) * (ζ.im + b) : ℝ) : ℂ) + (((Real.pi / 2) * ζ.re : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.add_re, Complex.mul_im, Complex.add_im]
      ring
    · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re,
        Complex.add_re, Complex.mul_re, Complex.add_im]
      ring
  rw [hexp_eq, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

private lemma pisierMobius_aux_re_nonneg {b : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ HadamardThreeLines.verticalClosedStrip 0 1) :
    0 ≤ (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ)))).re ∧
      1 ≤ ‖1 + Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ)))‖ := by
  let w : ℂ := Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ)))
  have hw_re : 0 ≤ w.re := by
    dsimp only [w]
    rw [pisierMobius_exp_eq]
    have hcos : 0 ≤ Real.cos (Real.pi / 2 * ζ.re) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, hζ.1], by nlinarith [Real.pi_pos, hζ.2]⟩
    have hexp_re : ((Real.exp (-(Real.pi / 2) * (ζ.im + b)) : ℂ) *
        ((Real.cos (Real.pi / 2 * ζ.re) : ℂ) +
          (Real.sin (Real.pi / 2 * ζ.re) : ℂ) * Complex.I)).re =
        Real.exp (-(Real.pi / 2) * (ζ.im + b)) * Real.cos (Real.pi / 2 * ζ.re) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      ring
    rw [hexp_re]
    exact mul_nonneg (Real.exp_pos _).le hcos
  refine ⟨hw_re, (show (1 : ℝ) ≤ (1 + w).re by simp [hw_re]).trans (Complex.re_le_norm (1 + w))⟩

/-- Uniform disk bound `‖pisierMobius ε b ζ‖ ≤ 1 / 2` on the closed strip `0 ≤ Re ζ ≤ 1` whenever
`|ε| ≤ 1 / 2`. -/
theorem norm_pisierMobius_le {ε b : ℝ} (hε : |ε| ≤ 1 / 2) {ζ : ℂ}
    (hζ : ζ ∈ HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖pisierMobius ε b ζ‖ ≤ 1 / 2 := by
  obtain ⟨hw_re, hden_ge1⟩ := pisierMobius_aux_re_nonneg (b := b) hζ
  let w : ℂ := Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ)))
  have hden_pos : 0 < ‖1 + w‖ := zero_lt_one.trans_le hden_ge1
  have hnum_le_den : ‖1 - w‖ ≤ ‖1 + w‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.add_re,
      Complex.sub_im, Complex.one_im, Complex.add_im]
    nlinarith [hw_re]
  dsimp only [pisierMobius]
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  calc |ε| * (‖1 - w‖ / ‖1 + w‖)
      ≤ (1 / 2) * 1 := mul_le_mul hε ((div_le_one hden_pos).2 hnum_le_den)
        (by positivity) (by positivity)
    _ = 1 / 2 := mul_one _

/-- On the left boundary `Re ζ = 0`, `pisierMobius ε b ζ` is a real scalar `r ∈ [-1/2, 1/2]`. -/
theorem pisierMobius_re_zero_eq_real {ε b : ℝ} (hε : |ε| ≤ 1 / 2) {ζ : ℂ}
    (hζ : ζ.re = 0) :
    ∃ r : ℝ, |r| ≤ 1 / 2 ∧ pisierMobius ε b ζ = (r : ℂ) := by
  have hζ_mem : ζ ∈ HadamardThreeLines.verticalClosedStrip 0 1 := ⟨by simp [hζ], by simp [hζ]⟩
  let s : ℝ := Real.exp (-(Real.pi / 2) * (ζ.im + b))
  have hw_eq : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ζ + Complex.I * (b : ℂ))) =
      (s : ℂ) := by
    rw [pisierMobius_exp_eq, hζ]; simp [s]
  let r : ℝ := ε * ((1 - s) / (1 + s))
  have hval : pisierMobius ε b ζ = (r : ℂ) := by
    dsimp only [pisierMobius, r]; rw [hw_eq]; push_cast; rfl
  refine ⟨r, ?_, hval⟩
  have hn := norm_pisierMobius_le (b := b) hε hζ_mem
  rwa [hval, Complex.norm_real, Real.norm_eq_abs] at hn

/-- `pisierMobius ε b` is holomorphic on the wider open vertical strip `-1/2 < Re ζ < 3/2`. -/
theorem differentiableOn_pisierMobius (ε b : ℝ) :
    DifferentiableOn ℂ (pisierMobius ε b)
      (HadamardThreeLines.verticalStrip (-1 / 2) (3 / 2)) := by
  intro ζ hζ
  have hw_ne : 1 + Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
      (ζ + Complex.I * (b : ℂ))) ≠ 0 := by
    intro h0
    have hexp_eval := pisierMobius_exp_eq b ζ
    have him : (1 + Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        (ζ + Complex.I * (b : ℂ)))).im =
        Real.exp (-(Real.pi / 2) * (ζ.im + b)) * Real.sin (Real.pi / 2 * ζ.re) := by
      rw [hexp_eval]
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    have hre : (1 + Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        (ζ + Complex.I * (b : ℂ)))).re =
        1 + Real.exp (-(Real.pi / 2) * (ζ.im + b)) * Real.cos (Real.pi / 2 * ζ.re) := by
      rw [hexp_eval]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have h0_im : Real.sin (Real.pi / 2 * ζ.re) = 0 := by
      have hi := congrArg Complex.im h0
      rw [him, Complex.zero_im, mul_eq_zero] at hi
      exact hi.resolve_left (Real.exp_pos _).ne'
    have hcos1 : Real.cos (Real.pi / 2 * ζ.re) = 1 := by
      have hgt : -Real.pi < Real.pi / 2 * ζ.re := by nlinarith [Real.pi_pos, hζ.1]
      have hlt2 : Real.pi / 2 * ζ.re < Real.pi := by nlinarith [Real.pi_pos, hζ.2]
      by_cases hle : Real.pi / 2 * ζ.re ≤ 0
      · by_cases hlt0 : Real.pi / 2 * ζ.re < 0
        · exfalso; linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt0 hgt]
        · rw [le_antisymm hle (not_lt.1 hlt0), Real.cos_zero]
      · exfalso; linarith [Real.sin_pos_of_pos_of_lt_pi (not_le.1 hle) hlt2]
    have hr := congrArg Complex.re h0
    rw [hre, hcos1, mul_one, Complex.zero_re] at hr
    linarith [Real.exp_pos (-(Real.pi / 2) * (ζ.im + b))]
  have hd_w : DifferentiableAt ℂ
      (fun z ↦ Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (z + Complex.I * (b : ℂ)))) ζ :=
    by fun_prop
  exact ((differentiableAt_const _).mul
    (((differentiableAt_const 1).sub hd_w).div ((differentiableAt_const 1).add hd_w)
      hw_ne)).differentiableWithinAt

/-- Holomorphic `L²` Hermite-series pairing `w ↦ ⟪u, complexMehlerL2 ι w f⟫_ℂ` on `{‖w‖ < 1}`. -/
theorem differentiableOn_inner_complexMehlerL2 {ι : Type*} [Fintype ι]
    (u f : Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    DifferentiableOn ℂ (fun w ↦ ⟪u, complexMehlerL2 ι w f⟫_ℂ)
      (Metric.ball (0 : ℂ) 1) := by
  let b := stdGaussianHermiteBasis ι
  have heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ⟪u, complexMehlerL2 ι w f⟫_ℂ =
        ∑' a : ι → ℕ, (conj (b.repr u a) * b.repr f a) * w ^ multiDeg a := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    rw [(b.repr.inner_map_map u (complexMehlerL2 ι w f)).symm, lp.inner_eq_tsum]
    refine tsum_congr fun a ↦ ?_
    have hcoeff : b.repr (complexMehlerL2 ι w f) a = w ^ multiDeg a * b.repr f a := by
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
      exact inner_stdGaussianHermiteBasis_complexMehlerL2 hw1 a f
    rw [RCLike.inner_apply, hcoeff]; ring
  have hsumm : Summable fun a : ι → ℕ ↦ ‖conj (b.repr u a) * b.repr f a‖ := by
    have hu_sum : Summable fun a ↦ ‖b.repr u a‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using b.summable_norm_sq_inner u
    have hf_sum : Summable fun a ↦ ‖b.repr f a‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using b.summable_norm_sq_inner f
    refine (hu_sum.add hf_sum).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ ?_
    rw [norm_mul, Complex.norm_conj]; dsimp only [Pi.add_apply]
    linarith [sq_nonneg (‖b.repr u a‖ - ‖b.repr f a‖),
      mul_nonneg (norm_nonneg (b.repr u a)) (norm_nonneg (b.repr f a))]
  refine (Complex.differentiableOn_tsum_of_summable_norm hsumm (fun a ↦ by fun_prop)
    Metric.isOpen_ball fun a w hw ↦ ?_).congr heq
  rw [mem_ball_zero_iff] at hw
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw.le)

/-- **Lens contour curves `γ_±(φ)` (`φ ∈ [0, π/2]`)** for angle `α = π θ / 2 ∈ (0, π / 2)`. -/
def pisierLensCurve (ε α φ : ℝ) : ℂ :=
  (ε : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) /
    ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ)))

/-- Definitional unfolding lemma for `TauCeti.pisierLensCurve`. -/
theorem pisierLensCurve_def (ε α φ : ℝ) :
    pisierLensCurve ε α φ =
      (ε : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) /
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := by
  rw [pisierLensCurve]

/-- Identification of the interior lens-contour point `pisierLensCurve ε (π θ / 2) φ` with the
strip-interior value `pisierMobius ε (-(2/π) log(tan φ)) θ`. -/
theorem pisierLensCurve_eq_pisierMobius {ε θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    pisierLensCurve ε (Real.pi * θ / 2) φ =
      pisierMobius ε (-(2 / Real.pi) * Real.log (Real.tan φ)) (θ : ℂ) := by
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [Real.pi_pos, hφ.2])
  have htan_pos : 0 < Real.tan φ := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  let b : ℝ := -(2 / Real.pi) * Real.log (Real.tan φ)
  have hw_eq : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
      ((θ : ℂ) + Complex.I * (b : ℂ))) =
      ((Real.sin φ : ℂ) / (Real.cos φ : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ)) := by
    have hexp_arg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((θ : ℂ) + Complex.I * (b : ℂ)) =
        (Real.log (Real.tan φ) : ℂ) + Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ) := by
      dsimp only [b]
      apply Complex.ext
      · simp; field_simp [Real.pi_pos.ne']
      · simp; ring
    rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log htan_pos,
      Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hθ_mem : (θ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 :=
    ⟨by simp [hθ.1], by simp [hθ.2]⟩
  have hw_den_ne : 1 + ((Real.sin φ : ℂ) / (Real.cos φ : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hge1 := (pisierMobius_aux_re_nonneg (b := b) hθ_mem).2
    rw [hw_eq, h0, norm_zero] at hge1; linarith
  have hcos_ne : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcos_pos.ne'
  have hden2_ne : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0; apply hw_den_ne
    calc 1 + (Real.sin φ : ℂ) / (Real.cos φ : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ))
        = ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ))) / (Real.cos φ : ℂ) := by
            field_simp [hcos_ne]
      _ = 0 := by rw [h0, zero_div]
  dsimp only [pisierLensCurve, pisierMobius]
  rw [hw_eq]
  field_simp [hcos_ne, hw_den_ne, hden2_ne]

private lemma pisierLensCurve_den_normSq {α φ : ℝ} :
    Complex.normSq ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
      1 + 2 * Real.cos φ * Real.sin φ * Real.cos α ∧
    Complex.normSq ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
      1 - 2 * Real.cos φ * Real.sin φ * Real.cos α := by
  have he : Complex.exp (Complex.I * (α : ℂ)) =
      (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcs (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  rw [he]
  refine ⟨?_, ?_⟩
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    nlinarith [hcs φ, hcs α]
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.add_im, Complex.mul_im]
    nlinarith [hcs φ, hcs α]

/-- Uniform denominator and modulus bounds along the lens contour `pisierLensCurve (1 / 2) α φ`. -/
theorem pisierLensCurve_bounds {α φ : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    let den := (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))
    1 - Real.cos α ≤ Complex.normSq den ∧
      Complex.normSq den ≤ 2 ∧
      den ≠ 0 ∧
      (1 / 2) * √((1 - Real.cos α) / 2) ≤ ‖pisierLensCurve (1 / 2) α φ‖ ∧
      ‖pisierLensCurve (1 / 2) α φ‖ ≤ 1 / 2 := by
  intro den
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
  have hcosα_lt1 : Real.cos α < 1 := by
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
    nlinarith [Real.cos_sq_add_sin_sq α, sq_pos_of_pos hsin_pos]
  have hcosφ_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
  have hsinφ_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [Real.pi_pos, hφ.2]⟩
  have h2cs_le1 : 2 * Real.cos φ * Real.sin φ ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq φ, sq_nonneg (Real.cos φ - Real.sin φ)]
  obtain ⟨hden_sq, hnum_sq⟩ := pisierLensCurve_den_normSq (α := α) (φ := φ)
  have hden_ge1 : 1 ≤ Complex.normSq den := by
    dsimp only [den]; rw [hden_sq]
    nlinarith [mul_nonneg (mul_nonneg hcosφ_nn hsinφ_nn) hcosα_pos.le]
  have hden_le : Complex.normSq den ≤ 2 := by
    dsimp only [den]; rw [hden_sq]; nlinarith [h2cs_le1, hcosα_lt1]
  have hnum_ge : 1 - Real.cos α ≤ Complex.normSq
      ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) := by
    rw [hnum_sq]; nlinarith [h2cs_le1, hcosα_pos]
  have hnum_le_den : Complex.normSq
      ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ≤
      Complex.normSq den := by
    dsimp only [den]; rw [hnum_sq, hden_sq]
    nlinarith [mul_nonneg (mul_nonneg hcosφ_nn hsinφ_nn) hcosα_pos.le]
  have hnorm_eq (z : ℂ) : ‖z‖ = √(Complex.normSq z) := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  refine ⟨by linarith, hden_le, Complex.normSq_pos.1 (by linarith), ?_, ?_⟩
  · dsimp only [pisierLensCurve]
    rw [norm_div, norm_mul, show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hnorm_eq, hnorm_eq, ← Real.sqrt_div (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    calc (1 - Real.cos α) / 2
        ≤ (1 - Real.cos α) / Complex.normSq den :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hden_le
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (by linarith)
  · dsimp only [pisierLensCurve]
    rw [norm_div, norm_mul, show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num, mul_div_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [hnorm_eq, hnorm_eq]
    exact (div_le_one (Real.sqrt_pos.2 (by linarith))).2 (Real.sqrt_le_sqrt hnum_le_den)

/-- Odd symmetry `pisierLensCurve (-ε) α φ = -pisierLensCurve ε α φ` in the scale parameter `ε`. -/
theorem pisierLensCurve_neg (ε α φ : ℝ) :
    pisierLensCurve (-ε) α φ = -pisierLensCurve ε α φ := by
  dsimp only [pisierLensCurve]; push_cast; ring

/-- Endpoint values `pisierLensCurve ε α 0 = ε` and `pisierLensCurve ε α (π / 2) = -ε`. -/
theorem pisierLensCurve_endpoints (ε α : ℝ) :
    pisierLensCurve ε α 0 = (ε : ℂ) ∧ pisierLensCurve ε α (Real.pi / 2) = -(ε : ℂ) := by
  dsimp only [pisierLensCurve]
  refine ⟨by simp, ?_⟩
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have he : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_sub, zero_add, one_mul]
  field_simp [he]

/-- Explicit derivative of `pisierLensCurve ε α` on `[0, π / 2]` for `α ∈ (0, π / 2)`. -/
theorem hasDerivAt_pisierLensCurve (ε α φ : ℝ) (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    HasDerivAt (pisierLensCurve ε α)
      (-(2 : ℂ) * (ε : ℂ) * Complex.exp (Complex.I * (α : ℂ)) /
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2) φ := by
  let e : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hden_ne : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * e ≠ 0 :=
    (pisierLensCurve_bounds hα hφ).2.2.1
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin φ : ℂ)) φ := by
    simpa using (Real.hasDerivAt_cos φ).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos φ : ℂ) φ := by
    simpa using (Real.hasDerivAt_sin φ).ofReal_comp
  have hquot := ((hcos.sub (hsin.mul_const e)).const_mul (ε : ℂ)).div
    (hcos.add (hsin.mul_const e)) hden_ne
  refine hquot.congr_deriv ?_
  dsimp only [e]; congr 1
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hnorm_num :
      (ε : ℂ) * (-(Real.sin φ : ℂ) - (Real.cos φ : ℂ) * e) *
          ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * e) -
        (ε : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * e) *
          (-(Real.sin φ : ℂ) + (Real.cos φ : ℂ) * e) =
      -(2 : ℂ) * (ε : ℂ) * e * ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) := by ring
  simpa only [Pi.sub_apply, Pi.add_apply] using hnorm_num.trans (by rw [hcs, mul_one])

/-- Uniform unit bound on the speed of `pisierLensCurve (1 / 2) α` along `[0, π / 2]`. -/
theorem norm_deriv_pisierLensCurve_le {α φ : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    ‖-(2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) /
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2‖ ≤ 1 := by
  let den := (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))
  have hden_ge1 : 1 ≤ ‖den‖ := by
    have hcosα_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
    have hcosφ_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
    have hsinφ_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [Real.pi_pos, hφ.2]⟩
    have hsq : 1 ≤ Complex.normSq den := by
      rw [(pisierLensCurve_den_normSq (α := α) (φ := φ)).1]
      nlinarith [mul_nonneg (mul_nonneg hcosφ_nn hsinφ_nn) hcosα_pos.le]
    rw [show ‖den‖ = √(Complex.normSq den) by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg den)]]
    exact Real.one_le_sqrt.2 hsq
  have he_norm : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_div, norm_mul, norm_mul, he_norm, norm_pow,
    show ‖-(2 : ℂ)‖ * ‖((1 / 2 : ℝ) : ℂ)‖ * 1 = 1 by norm_num]
  exact div_le_one_of_le₀ (one_le_pow₀ hden_ge1) (sq_nonneg _)

private lemma I_mul_pisierLensCurve_mem_slitPlane {α φ : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    Complex.I * pisierLensCurve (1 / 2) α φ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ_pos
  · right; rw [(pisierLensCurve_endpoints (1 / 2) α).1]; simp
  · rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
    · right; rw [(pisierLensCurve_endpoints (1 / 2) α).2]; simp
    · left
      have hcosφ_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ_pos], hφ_lt⟩
      have hsinφ_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos, hφ_lt])
      have hsinα_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      let den := (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))
      have hden_pos : 0 < Complex.normSq den :=
        Complex.normSq_pos.2 (pisierLensCurve_bounds hα hφ).2.2.1
      have him : (pisierLensCurve (1 / 2) α φ).im =
          -(Real.cos φ * Real.sin φ * Real.sin α) / Complex.normSq den := by
        dsimp only [pisierLensCurve]
        have he : Complex.exp (Complex.I * (α : ℂ)) =
            (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        change (((1 / 2 : ℝ) : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) *
          Complex.exp (Complex.I * (α : ℂ))) / den).im = _
        rw [Complex.div_im]; dsimp only [den]; rw [he]
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, him,
        neg_div, neg_neg]
      exact div_pos (mul_pos (mul_pos hcosφ_pos hsinφ_pos) hsinα_pos) hden_pos

/-- **1D Fundamental Theorem of Calculus lens-contour monomial identity:**
integrating `γ(φ)^{-2} γ'(φ) γ(φ)^k` over the two halves `γ_+` (`ε = 1/2`) and `γ_-` (`ε = -1/2`)
extracts `-2 π i · δ_{k, 1}` for every `k : ℕ`. -/
theorem integral_pisierLensCurve_monomial {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) (k : ℕ) :
    let γp := pisierLensCurve (1 / 2) α
    let γm := pisierLensCurve (-1 / 2) α
    let dγp := fun φ : ℝ ↦
      -(2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) /
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2
    let dγm := fun φ : ℝ ↦ -dγp φ
    (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ k) +
      (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * γm φ ^ k) =
      if k = 1 then -(2 * (Real.pi : ℂ) * Complex.I) else 0 := by
  intro γp γm dγp dγm
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have huIcc : uIcc (0 : ℝ) (Real.pi / 2) = Set.Icc 0 (Real.pi / 2) := uIcc_of_le hpi2_nn
  have hγp_ne : ∀ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), γp φ ≠ 0 := fun φ hφ h0 ↦ by
    have hbd := (pisierLensCurve_bounds hα hφ).2.2.2.1
    change _ ≤ ‖γp φ‖ at hbd; rw [h0, norm_zero] at hbd
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
    have hcos_lt1 : Real.cos α < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq α, sq_pos_of_pos hsin_pos]
    have hpos : 0 < (1 / 2 : ℝ) * √((1 - Real.cos α) / 2) :=
      mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
    linarith
  have hγm_eq (φ : ℝ) : γm φ = -γp φ := by
    have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    change pisierLensCurve (-1 / 2) α φ = -pisierLensCurve (1 / 2) α φ
    rw [hneg]; exact pisierLensCurve_neg (1 / 2) α φ
  have hdγp (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : HasDerivAt γp (dγp φ) φ :=
    hasDerivAt_pisierLensCurve (1 / 2) α φ hα hφ
  have hdγp_cont : ContinuousOn dγp (Set.Icc 0 (Real.pi / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦
      pow_ne_zero 2 (pisierLensCurve_bounds hα hφ).2.2.1
  have hγp_cont : ContinuousOn γp (Set.Icc 0 (Real.pi / 2)) :=
    fun φ hφ ↦ (hdγp φ hφ).continuousAt.continuousWithinAt
  rcases k with _ | _ | m
  · rw [ite_eq_right Nat.zero_ne_one]
    have hint_m : ∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * γm φ ^ 0 =
        -(∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ 0) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun φ _ ↦ by
        simp only [hγm_eq, dγm, even_two.neg_pow, pow_zero, mul_one, mul_neg]
    rw [hint_m, add_neg_cancel]
  · rw [ite_eq_left rfl]
    have hsame : ∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * γm φ ^ 1 =
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ 1 :=
      intervalIntegral.integral_congr fun φ _ ↦ by
        simp only [hγm_eq, dγm, even_two.neg_pow, pow_one]; ring
    rw [hsame, ← two_mul]
    have hint1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ 1 =
        Complex.log (Complex.I * γp (Real.pi / 2)) - Complex.log (Complex.I * γp 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ Complex.log (Complex.I * γp t)) (fun φ hφ ↦ ?_) ?_
      · rw [huIcc] at hφ
        have hlog := (Complex.hasDerivAt_log (I_mul_pisierLensCurve_mem_slitPlane hα hφ)).comp φ
          ((hdγp φ hφ).const_mul Complex.I)
        refine hlog.congr_deriv ?_
        have hne : γp φ ≠ 0 := hγp_ne φ hφ
        have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        change (Complex.I * γp φ)⁻¹ * (Complex.I * dγp φ) = (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ 1
        simp only [pow_one]; field_simp [hne, hI_ne]
      · refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
        exact ((hγp_cont.pow 2).inv₀ (fun φ hφ ↦ pow_ne_zero 2 (hγp_ne φ hφ)) |>.mul
          hdγp_cont).mul (hγp_cont.pow 1)
    rw [hint1]
    have hend := pisierLensCurve_endpoints (1 / 2) α
    change γp 0 = ((1 / 2 : ℝ) : ℂ) ∧ γp (Real.pi / 2) = -((1 / 2 : ℝ) : ℂ) at hend
    rw [hend.1, hend.2]
    have hlog1 : Complex.log (Complex.I * ((1 / 2 : ℝ) : ℂ)) =
        (Real.log (1 / 2) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
      rw [mul_comm, Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 2) Complex.I_ne_zero,
        Complex.log_I]
    have hlog2 : Complex.log (Complex.I * -((1 / 2 : ℝ) : ℂ)) =
        (Real.log (1 / 2) : ℂ) + (-(Real.pi / 2) : ℂ) * Complex.I := by
      rw [show Complex.I * -((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (-Complex.I) by ring,
        Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 2) (neg_ne_zero.2 Complex.I_ne_zero),
        Complex.log_neg_I]
    rw [hlog1, hlog2]; ring
  · rw [ite_eq_right (by omega)]
    have hpow_int (γ dγ : ℝ → ℂ) (hd : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt γ (dγ φ) φ)
        (hcont : ContinuousOn γ (Set.Icc 0 (Real.pi / 2)))
        (hd_cont : ContinuousOn dγ (Set.Icc 0 (Real.pi / 2)))
        (hne : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), γ φ ≠ 0) :
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ (m + 2) =
          (γ (Real.pi / 2) ^ (m + 1) - γ 0 ^ (m + 1)) / ((m + 1 : ℕ) : ℂ) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ γ t ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
        (f' := fun t ↦ (γ t ^ 2)⁻¹ * dγ t * γ t ^ (m + 2))
        (a := (0 : ℝ)) (b := Real.pi / 2) (fun φ hφ ↦ ?_) ?_
      · rw [h1, sub_div]
      · rw [huIcc] at hφ
        refine (((hd φ hφ).pow (m + 1)).div_const ((m + 1 : ℕ) : ℂ)).congr_deriv ?_
        have hne_φ : γ φ ≠ 0 := hne φ hφ
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
        simp only [Nat.add_sub_cancel]; field_simp [hne_φ, hm1]; ring
      · refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
        exact ((hcont.pow 2).inv₀ (fun φ hφ ↦ pow_ne_zero 2 (hne φ hφ)) |>.mul
          hd_cont).mul (hcont.pow (m + 2))
    rw [hpow_int γp dγp hdγp hγp_cont hdγp_cont hγp_ne,
      hpow_int γm dγm
        (fun φ hφ ↦ ((hdγp φ hφ).neg).congr_of_eventuallyEq (.of_forall hγm_eq))
        (hγp_cont.neg.congr fun φ _ ↦ hγm_eq φ) hdγp_cont.neg
        (fun φ hφ ↦ by rw [hγm_eq]; exact neg_ne_zero.2 (hγp_ne φ hφ))]
    have hend_p := pisierLensCurve_endpoints (1 / 2) α
    have hend_m := pisierLensCurve_endpoints (-1 / 2) α
    change γp 0 = ((1 / 2 : ℝ) : ℂ) ∧ γp (Real.pi / 2) = -((1 / 2 : ℝ) : ℂ) at hend_p
    change γm 0 = ((-1 / 2 : ℝ) : ℂ) ∧ γm (Real.pi / 2) = -((-1 / 2 : ℝ) : ℂ) at hend_m
    rw [hend_p.1, hend_p.2, hend_m.1, hend_m.2,
      show ((-1 / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring, neg_neg]
    ring

end PisierLensContour

end TauCeti
