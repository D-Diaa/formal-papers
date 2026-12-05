/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.FiniteDim

/-!
# Boundary Theory of Finite Blaschke Model Spaces

This module develops the boundary and reproducing-kernel theory of finite-dimensional Hardy model
spaces $K_\theta$ attached to finite Blaschke products
$\theta(z) = u \prod_{j=1}^n \frac{z - a_j}{1 - \bar{a}_j z}$ ($u \in S^1$, $|a_j| < 1$):

1. **Evaluation and polynomial factorization**: `HardyModelSpace.blaschkeProductEval`, numerator
   `HardyModelSpace.blaschkeNumPoly`, and denominator `HardyModelSpace.blaschkeDenomPoly`,
   bridged to `Complex.blaschkeProduct` and `HardyModelSpace.blaschkeProductMultiplier`, with
   nonvanishing of the denominator, unimodularity on $S^1$, strict contraction on $\mathbb{D}$,
   continuity, and complex differentiability on $\overline{\mathbb{D}}$.
2. **Rational characterization of $K_\theta$**: linear isomorphism
   `HardyModelSpace.polyEquivModelSpace` from polynomials of degree strictly less than $n$ onto
   $K_\theta$ via $P \mapsto P / Q$ where $Q(z) = \prod_{j=1}^n (1 - \bar{a}_j z)$, inducing
   continuous closed-disk evaluation `HardyModelSpace.modelSpaceEval`, $L^\infty$ boundedness on
   $\mathbb{T}$, and the boundary formula for the model conjugation $C_\theta$.
3. **Boundary reproducing kernels $k_\zeta^\theta$ ($\zeta \in S^1$)**: Riesz-represented
   boundary evaluation functionals `HardyModelSpace.boundaryModelKernel` with explicit closed-disk
   kernel formula, angular-derivative norm identity
   $\|k_\zeta^\theta\|^2 = \sum_{j=1}^n \frac{1 - |a_j|^2}{|\zeta - a_j|^2}$, orthogonality at
   distinct points in the same fiber, and conjugation eigen-identity
   $C_\theta k_\zeta^\theta = \theta(\zeta)\bar{\zeta}\,k_\zeta^\theta$.
4. **Exact $n$ distinct boundary preimages**: the boundary derivative formula
   `HardyModelSpace.deriv_blaschkeProductEval_circle` and the existence of an exact enumeration
   `HardyModelSpace.exists_bijective_preimages_blaschkeProductEval` of the $n$ distinct preimages
   of any $\gamma \in S^1$ under a nonconstant finite Blaschke product of degree $n \ge 1$.

## Main declarations

- `HardyModelSpace.blaschkeProductEval`, `HardyModelSpace.blaschkeNumPoly`,
  `HardyModelSpace.blaschkeDenomPoly`, `HardyModelSpace.blaschkeDenomPoly_eval_ne_zero`,
  `HardyModelSpace.blaschkeProductEval_eq_div`,
  `HardyModelSpace.blaschkeProductEval_eq_blaschkeProduct`,
  `HardyModelSpace.blaschkeProductEval_eq_diskFunction_toeplitz`,
  `HardyModelSpace.blaschkeProductEval_ae_eq_coeFn`,
  `HardyModelSpace.norm_blaschkeProductEval_eq_one`,
  `HardyModelSpace.norm_blaschkeProductEval_lt_one`,
  `HardyModelSpace.continuousOn_blaschkeProductEval_closedBall`,
  `HardyModelSpace.differentiableAt_blaschkeProductEval_of_mem_closedBall`.
- `HardyModelSpace.polyEquivModelSpace`, `HardyModelSpace.modelSpaceEval`,
  `HardyModelSpace.modelSpaceEval_polyEquivModelSpace`,
  `HardyModelSpace.modelSpaceEval_eq_diskFunction`,
  `HardyModelSpace.modelSpaceEval_ae_eq_coeFn`,
  `HardyModelSpace.continuousOn_modelSpaceEval_closedBall`,
  `HardyModelSpace.exists_lpTop_ae_eq_of_mem_blaschkeModelSpace`,
  `HardyModelSpace.modelSpaceEval_modelConjugation`.
- `HardyModelSpace.boundaryModelKernel`, `HardyModelSpace.inner_boundaryModelKernel`,
  `HardyModelSpace.eq_boundaryModelKernel_iff`,
  `HardyModelSpace.modelSpaceEval_boundaryModelKernel_of_ne`,
  `HardyModelSpace.modelSpaceEval_boundaryModelKernel_self`,
  `HardyModelSpace.norm_sq_boundaryModelKernel_eq_sum`,
  `HardyModelSpace.norm_boundaryModelKernel_pos`,
  `HardyModelSpace.inner_boundaryModelKernel_eq_zero_of_eq`,
  `HardyModelSpace.modelConjugation_boundaryModelKernel`.
- `HardyModelSpace.deriv_blaschkeProductEval_circle`,
  `HardyModelSpace.exists_bijective_preimages_blaschkeProductEval`.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set Polynomial
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 1))

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  dsimp only [radialSeq]
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := by
  dsimp only [radialSeq]
  have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
  linarith

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma isUnitDiscBlaschkeZeros_map_val (as : List (Metric.ball (0 : ℂ) 1)) :
    Complex.IsUnitDiscBlaschkeZeros (as.map Subtype.val : Multiset ℂ) := by
  rw [Complex.isUnitDiscBlaschkeZeros_iff]
  intro a ha
  rw [Multiset.mem_coe, List.mem_map] at ha
  rcases ha with ⟨x, -, rfl⟩
  exact mem_ball_zero_iff.mp x.2

private lemma circle_mul_conj (ζ : Circle) : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Circle.norm_coe, one_pow, Complex.ofReal_one]

private lemma circle_conj_mul (ζ : Circle) : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [mul_comm, circle_mul_conj]

private lemma isOpenPosMeasure_haarAddCircle : μT.IsOpenPosMeasure :=
  isOpenPosMeasure_of_addLeftInvariant_of_compact Set.univ isCompact_univ (by simp)

private lemma toCircle_surjective : Function.Surjective (AddCircle.toCircle (T := (1 : ℝ))) := by
  intro ζ
  refine ⟨((Complex.arg (ζ : ℂ)) / (2 * Real.pi) : ℝ), ?_⟩
  apply Subtype.ext
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [← fourier_one (T := 1), fourier_one_coe_apply]
  have hsimp : 2 * Real.pi * (Complex.arg (ζ : ℂ) / (2 * Real.pi)) / 1 = Complex.arg (ζ : ℂ) := by
    field_simp [hpi]
  rw [hsimp]
  have hpolar := Complex.norm_mul_cos_add_sin_mul_I (ζ : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hpolar
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using hpolar

/-! ### Section 1: Finite Blaschke Product Evaluation and Polynomials -/

section EvalAndPolys

/-- Pointwise evaluation of the finite Blaschke product
$B(z) = u \prod_{a \in as} \frac{z - a}{1 - \bar{a} z}$ on $\mathbb{C}$. -/
def blaschkeProductEval (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  (u : ℂ) * (as.map fun a ↦ (z - a.1) / (1 - starRingEnd ℂ a.1 * z)).prod

/-- Numerator polynomial $N(X) = \prod_{a \in as} (X - a)$ of a finite Blaschke product. -/
def blaschkeNumPoly (as : List (Metric.ball (0 : ℂ) 1)) : Polynomial ℂ :=
  (as.map fun a ↦ Polynomial.X - Polynomial.C a.1).prod

/-- Denominator polynomial $Q(X) = \prod_{a \in as} (1 - \bar{a} X)$ of a finite Blaschke
product. -/
def blaschkeDenomPoly (as : List (Metric.ball (0 : ℂ) 1)) : Polynomial ℂ :=
  (as.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a.1) * Polynomial.X).prod

/-- Definitional formula for `HardyModelSpace.blaschkeProductEval`. -/
theorem blaschkeProductEval_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    blaschkeProductEval u as z =
      (u : ℂ) * (as.map fun a ↦ (z - a.1) / (1 - starRingEnd ℂ a.1 * z)).prod := by
  rfl

/-- Definitional formula for `HardyModelSpace.blaschkeNumPoly`. -/
theorem blaschkeNumPoly_def (as : List (Metric.ball (0 : ℂ) 1)) :
    blaschkeNumPoly as = (as.map fun a ↦ Polynomial.X - Polynomial.C a.1).prod := by
  rfl

/-- Definitional formula for `HardyModelSpace.blaschkeDenomPoly`. -/
theorem blaschkeDenomPoly_def (as : List (Metric.ball (0 : ℂ) 1)) :
    blaschkeDenomPoly as =
      (as.map fun a ↦ 1 - Polynomial.C (starRingEnd ℂ a.1) * Polynomial.X).prod := by
  rfl

private lemma blaschkeNumPoly_eval (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    (blaschkeNumPoly as).eval z = (as.map fun a ↦ z - a.1).prod := by
  rw [blaschkeNumPoly_def, Polynomial.eval_list_prod, List.map_map]
  congr 1
  ext a
  simp

private lemma blaschkeDenomPoly_eval (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    (blaschkeDenomPoly as).eval z = (as.map fun a ↦ 1 - starRingEnd ℂ a.1 * z).prod := by
  rw [blaschkeDenomPoly_def, Polynomial.eval_list_prod, List.map_map]
  congr 1
  ext a
  simp

/-- The Blaschke denominator polynomial does not vanish on the closed unit disk
$\overline{\mathbb{D}}$. -/
theorem blaschkeDenomPoly_eval_ne_zero (as : List (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (blaschkeDenomPoly as).eval z ≠ 0 := by
  rw [blaschkeDenomPoly_eval]
  refine List.prod_ne_zero ?_
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨a, -, ha⟩
  have hne := Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
    (isUnitDiscBlaschkeZeros_map_val [a]) (a := a.1) (by simp) hz
  exact hne ha

/-- Rational quotient representation
$B(z) = u \, N(z) / Q(z)$ for `HardyModelSpace.blaschkeProductEval`. -/
theorem blaschkeProductEval_eq_div (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    blaschkeProductEval u as z =
      (u : ℂ) * (blaschkeNumPoly as).eval z / (blaschkeDenomPoly as).eval z := by
  rw [blaschkeProductEval_def, blaschkeNumPoly_eval, blaschkeDenomPoly_eval, mul_div_assoc]
  congr 1
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [div_mul_div_comm]

/-- Compatibility between `HardyModelSpace.blaschkeProductEval` and `Complex.blaschkeProduct`. -/
theorem blaschkeProductEval_eq_blaschkeProduct (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    blaschkeProductEval u as z = Complex.blaschkeProduct u (as.map Subtype.val) z := by
  rw [blaschkeProductEval_def, Complex.blaschkeProduct_def, Multiset.map_coe, Multiset.prod_coe,
    List.map_map]
  simp only [Function.comp_def, Complex.blaschkeFactor_def]

/-- Inside $\mathbb{D}$, `HardyModelSpace.blaschkeProductEval` agrees with the disc function of
$T_{\theta} e_0$. -/
theorem blaschkeProductEval_eq_diskFunction_toeplitz (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    blaschkeProductEval u as z =
      (toeplitz (blaschkeProductMultiplier u as) (hardyBasis 0)).diskFunction z := by
  rw [blaschkeProductEval_def, diskFunction_toeplitz_blaschkeProductMultiplier u as hz]

/-- Almost everywhere on $\mathbb{T}$, the $L^\infty$ multiplier `blaschkeProductMultiplier`
coincides with `blaschkeProductEval` composed with the circle character $e_1$. -/
theorem blaschkeProductEval_ae_eq_coeFn (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      blaschkeProductMultiplier u as t = blaschkeProductEval u as (fourier (T := 1) 1 t) := by
  induction as with
  | nil =>
    rw [blaschkeProductMultiplier_nil]
    filter_upwards [Lp.coeFn_smul (u : ℂ) (1 : LinfT), Lp.coeFn_one (E := ℂ) (μ := μT)]
      with t hsm h1
    rw [hsm, Pi.smul_apply, smul_eq_mul, h1, Pi.one_apply, mul_one, blaschkeProductEval_def]
    simp
  | cons a as ih =>
    rw [blaschkeProductMultiplier_cons]
    have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
    filter_upwards [Lp.coeFn_mul (blaschkeFactorLp a.1) (blaschkeProductMultiplier u as),
      coeFn_blaschkeFactorLp ha, ih] with t hmul hba hprod
    rw [hmul, Pi.mul_apply, hba, hprod, blaschkeProductEval_def, blaschkeProductEval_def,
      List.map_cons, List.prod_cons, fourier_one]
    ring

/-- Every finite Blaschke product is unimodular on the unit circle $S^1$. -/
theorem norm_blaschkeProductEval_eq_one (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖blaschkeProductEval u as z‖ = 1 := by
  rw [blaschkeProductEval_eq_blaschkeProduct]
  exact Complex.norm_blaschkeProduct_eq_one u (isUnitDiscBlaschkeZeros_map_val as) hz

/-- A nonconstant finite Blaschke product maps the open unit disk strictly inside itself. -/
theorem norm_blaschkeProductEval_lt_one (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖blaschkeProductEval u as z‖ < 1 := by
  rw [blaschkeProductEval_eq_blaschkeProduct]
  have hne : (as.map Subtype.val : Multiset ℂ) ≠ 0 := by
    cases as with
    | nil => exact absurd rfl has
    | cons _ _ => simp
  exact Complex.norm_blaschkeProduct_lt_one u (isUnitDiscBlaschkeZeros_map_val as) hne hz

/-- Every finite Blaschke product is continuous on $\overline{\mathbb{D}}$. -/
theorem continuousOn_blaschkeProductEval_closedBall (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) :
    ContinuousOn (blaschkeProductEval u as) (Metric.closedBall (0 : ℂ) 1) := by
  have heq : blaschkeProductEval u as = Complex.blaschkeProduct u (as.map Subtype.val) :=
    funext (blaschkeProductEval_eq_blaschkeProduct u as)
  rw [heq]
  exact (Complex.differentiableOn_blaschkeProduct_closedBall u
    (isUnitDiscBlaschkeZeros_map_val as)).continuousOn

/-- Every finite Blaschke product is complex-differentiable at each point of
$\overline{\mathbb{D}}$. -/
theorem differentiableAt_blaschkeProductEval_of_mem_closedBall (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    DifferentiableAt ℂ (blaschkeProductEval u as) z := by
  have heq : blaschkeProductEval u as = Complex.blaschkeProduct u (as.map Subtype.val) :=
    funext (blaschkeProductEval_eq_blaschkeProduct u as)
  rw [heq]
  exact Complex.differentiableAt_blaschkeProduct_of_mem_closedBall u
    (isUnitDiscBlaschkeZeros_map_val as) hz

end EvalAndPolys

/-! ### Section 2: Rational Characterization of $K_\theta$ -/

section RationalModelSpace

private def ratFn (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  P.eval z / (blaschkeDenomPoly as).eval z

private lemma continuousOn_ratFn (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) :
    ContinuousOn (ratFn as P) (Metric.closedBall (0 : ℂ) 1) :=
  P.continuous.continuousOn.div (blaschkeDenomPoly as).continuous.continuousOn
    fun _ hz ↦ blaschkeDenomPoly_eval_ne_zero as hz

private lemma continuous_ratFn_circle (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) :
    Continuous (fun t : UnitAddCircle ↦ ratFn as P (toC t)) :=
  (P.continuous.comp cont_toC).div ((blaschkeDenomPoly as).continuous.comp cont_toC) fun t ↦
    blaschkeDenomPoly_eval_ne_zero as (by simp [Metric.mem_closedBall, Circle.norm_coe])

private lemma memLp_ratFn_circle (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) :
    MemLp (fun t : UnitAddCircle ↦ ratFn as P (toC t)) ∞ μT := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_ratFn_circle as P).continuousOn
  exact memLp_top_of_bound (continuous_ratFn_circle as P).aestronglyMeasurable C
    (Eventually.of_forall fun t ↦ hC t (mem_univ t))

private def ratLinf (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) : LinfT :=
  (memLp_ratFn_circle as P).toLp (fun t : UnitAddCircle ↦ ratFn as P (toC t))

private lemma coeFn_ratLinf (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) :
    (ratLinf as P : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ ratFn as P (toC t) :=
  (memLp_ratFn_circle as P).coeFn_toLp

private lemma ratLinf_spec (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) :
    ratLinf as P ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (ratLinf as P) (hardyBasis 0)).diskFunction w = ratFn as P w := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_ratFn as P)
  have hdiff : DifferentiableOn ℂ (ratFn as P) (Metric.ball (0 : ℂ) 1) :=
    P.differentiable.differentiableOn.div (blaschkeDenomPoly as).differentiable.differentiableOn
      fun w hw ↦ blaschkeDenomPoly_eval_ne_zero as (Metric.ball_subset_closedBall hw)
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := M) hdiff
    (fun w hw ↦ hM w (Metric.ball_subset_closedBall hw))
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq ?_
  filter_upwards [coeFn_ratLinf as P] with t ht
  rw [ht]
  have hcontAt : ContinuousAt (ratFn as P) (toC t) :=
    (P.continuous.continuousAt).div (blaschkeDenomPoly as).continuous.continuousAt
      (blaschkeDenomPoly_eval_ne_zero as (by simp [Metric.mem_closedBall, Circle.norm_coe]))
  have hrad : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ) * toC t) atTop (𝓝 (toC t)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq).mul_const (toC t)
    rwa [Complex.ofReal_one, one_mul] at h1
  exact hcontAt.tendsto.comp hrad

private lemma coeFn_toeplitz_ratLinf (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial ℂ) :
    ((toeplitz (ratLinf as P) (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT]
      fun t ↦ ratFn as P (toC t) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (ratLinf_spec as P).1]
  filter_upwards [Lp.multiplicationOperator_ae (ratLinf as P) ((hardyBasis 0 : HardySpace) : L2T),
    coeFn_ratLinf as P, coeFn_fourierLp (T := 1) 2 0] with t hmul hrat h0
  rw [hmul, smul_eq_mul, hrat, coe_hardyBasis, coe_fourierBasis]
  simp only [Nat.cast_zero]
  rw [h0, fourier_zero, mul_one]

private lemma star_blaschkeDenomPoly_mul_pow (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    (ζ : ℂ) ^ as.length * starRingEnd ℂ ((blaschkeDenomPoly as).eval (ζ : ℂ)) =
      (blaschkeNumPoly as).eval (ζ : ℂ) := by
  rw [blaschkeDenomPoly_eval, blaschkeNumPoly_eval]
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons, map_mul, map_sub,
      map_one, Complex.conj_conj]
    calc (ζ : ℂ) ^ as.length * (ζ : ℂ) *
          ((1 - a.1 * starRingEnd ℂ (ζ : ℂ)) *
            starRingEnd ℂ (List.map (fun a ↦ 1 - starRingEnd ℂ a.1 * (ζ : ℂ)) as).prod)
        = ((ζ : ℂ) * (1 - a.1 * starRingEnd ℂ (ζ : ℂ))) *
            ((ζ : ℂ) ^ as.length *
              starRingEnd ℂ (List.map (fun a ↦ 1 - starRingEnd ℂ a.1 * (ζ : ℂ)) as).prod) := by
          ring
      _ = ((ζ : ℂ) - a.1) * (List.map (fun a ↦ (ζ : ℂ) - a.1) as).prod := by
          rw [ih]
          congr 1
          calc (ζ : ℂ) * (1 - a.1 * starRingEnd ℂ (ζ : ℂ))
              = (ζ : ℂ) - a.1 * ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) := by ring
            _ = (ζ : ℂ) - a.1 := by rw [circle_mul_conj, mul_one]

private def revPoly (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range n, Polynomial.C (starRingEnd ℂ (P.coeff m)) * Polynomial.X ^ (n - 1 - m)

private lemma revPoly_eval_circle {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℂ}
    (hP : P ∈ Polynomial.degreeLT ℂ n) (ζ : Circle) :
    (revPoly n P).eval (ζ : ℂ) = (ζ : ℂ) ^ (n - 1) * starRingEnd ℂ (P.eval (ζ : ℂ)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [revPoly]
  have hlt : P.natDegree < n := by
    have hd : P.degree < n := Polynomial.mem_degreeLT.mp hP
    rw [Polynomial.degree_eq_natDegree hP0] at hd
    exact_mod_cast hd
  have hPeval : P.eval (ζ : ℂ) = ∑ m ∈ Finset.range n, P.coeff m * (ζ : ℂ) ^ m := by
    rw [Polynomial.eval_eq_sum_range' hlt]
  have hrev_eval : (revPoly n P).eval (ζ : ℂ) =
      ∑ m ∈ Finset.range n, starRingEnd ℂ (P.coeff m) * (ζ : ℂ) ^ (n - 1 - m) := by
    rw [revPoly, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  rw [hrev_eval, hPeval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n - 1 := by
    have := Finset.mem_range.mp hm
    omega
  simp only [map_mul, map_pow]
  have hpow : (ζ : ℂ) ^ (n - 1) * (starRingEnd ℂ (ζ : ℂ)) ^ m = (ζ : ℂ) ^ (n - 1 - m) := by
    have hsplit : n - 1 = (n - 1 - m) + m := by omega
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, circle_mul_conj, one_pow, mul_one]
  calc starRingEnd ℂ (P.coeff m) * (ζ : ℂ) ^ (n - 1 - m)
      = starRingEnd ℂ (P.coeff m) * ((ζ : ℂ) ^ (n - 1) * (starRingEnd ℂ (ζ : ℂ)) ^ m) := by
        rw [hpow]
    _ = (ζ : ℂ) ^ (n - 1) * (starRingEnd ℂ (P.coeff m) * (starRingEnd ℂ (ζ : ℂ)) ^ m) := by ring

private lemma toeplitz_ratLinf_mem_hardyModelSpace (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (P : Polynomial.degreeLT ℂ as.length) :
    toeplitz (ratLinf as P.1) (hardyBasis 0) ∈
      hardyModelSpace (blaschkeProductMultiplier u as) := by
  by_cases has : as = []
  · subst has
    have hP0 : P.1 = 0 := by
      have hd0 : P.1.degree < (0 : WithBot ℕ) := Polynomial.mem_degreeLT.mp P.2
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hd0
      exact not_lt_of_ge (Nat.zero_le P.1.natDegree) (by exact_mod_cast hd0)
    have hzero : toeplitz (ratLinf [] P.1) (hardyBasis 0) = 0 := by
      apply Subtype.ext; apply Lp.ext
      filter_upwards [coeFn_toeplitz_ratLinf [] P.1, Lp.coeFn_zero ℂ 2 μT] with t ht hz
      change ((toeplitz (ratLinf [] P.1) (hardyBasis 0) : HardySpace) : L2T) t = (0 : L2T) t
      rw [ht, hz, Pi.zero_apply, ratFn, hP0, Polynomial.eval_zero, zero_div]
    rw [hzero]
    exact Submodule.zero_mem _
  · have hpos : 1 ≤ as.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil has)
    let Qp : Polynomial ℂ := Polynomial.C (u : ℂ) * revPoly as.length P.1
    let h0 : HardySpace := toeplitz (ratLinf as Qp) (hardyBasis 0)
    let g : L2T := (star (blaschkeProductMultiplier u as) •
      ((toeplitz (ratLinf as P.1) (hardyBasis 0) : HardySpace) : L2T) : L2T)
    have hstar_g : (star g : L2T) = (fourierLp (T := 1) ∞ 1 • (h0 : L2T) : L2T) := by
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_star g,
        Lp.coeFn_lpSMul (r := 2) (star (blaschkeProductMultiplier u as))
          ((toeplitz (ratLinf as P.1) (hardyBasis 0) : HardySpace) : L2T),
        Lp.coeFn_star (blaschkeProductMultiplier u as),
        blaschkeProductEval_ae_eq_coeFn u as,
        coeFn_toeplitz_ratLinf as P.1,
        Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (h0 : L2T),
        coeFn_fourierLp (T := 1) ∞ 1,
        coeFn_toeplitz_ratLinf as Qp] with t hsg hm1 hst hB hfp hm2 hf1 hh0
      rw [hsg, Pi.star_apply, RCLike.star_def, hm1, Pi.smul_apply', smul_eq_mul, hst,
        Pi.star_apply, RCLike.star_def, hB, hfp, hm2, Pi.smul_apply', smul_eq_mul, hf1, hh0,
        map_mul, Complex.conj_conj, fourier_one]
      let ζ : Circle := AddCircle.toCircle t
      have hQne : (blaschkeDenomPoly as).eval (ζ : ℂ) ≠ 0 :=
        blaschkeDenomPoly_eval_ne_zero as (by simp [Metric.mem_closedBall, Circle.norm_coe])
      have hQconj_ne : starRingEnd ℂ ((blaschkeDenomPoly as).eval (ζ : ℂ)) ≠ 0 :=
        (map_ne_zero (starRingEnd ℂ)).mpr hQne
      have hrev := revPoly_eval_circle hpos P.2 ζ
      have hN := star_blaschkeDenomPoly_mul_pow as ζ
      change blaschkeProductEval u as (ζ : ℂ) * starRingEnd ℂ (ratFn as P.1 (ζ : ℂ)) =
        (ζ : ℂ) * ratFn as Qp (ζ : ℂ)
      rw [blaschkeProductEval_eq_div, ratFn, ratFn, map_div₀, ← hN]
      simp only [Qp, Polynomial.eval_mul, Polynomial.eval_C, hrev]
      have hpow_split : (ζ : ℂ) ^ as.length = (ζ : ℂ) * (ζ : ℂ) ^ (as.length - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow_split]
      field_simp [hQne, hQconj_ne]
    rw [mem_hardyModelSpace_iff_star_smul_mem_orthogonal, mem_hardySubmodule_orthogonal_iff]
    intro k
    apply (starRingEnd ℂ).injective
    rw [(starRingEnd ℂ).map_zero]
    have h1 : fourierCoeff ((star g : L2T) : UnitAddCircle → ℂ) (-(k : ℤ)) =
        starRingEnd ℂ (fourierCoeff (g : UnitAddCircle → ℂ) (k : ℤ)) := by
      rw [Lp.fourierCoeff_star, neg_neg, RCLike.star_def]
    change starRingEnd ℂ (fourierCoeff (g : UnitAddCircle → ℂ) (k : ℤ)) = 0
    rw [← h1, hstar_g, fourierCoeff_fourierLp_smul]
    exact HardySpace.fourierCoeff_eq_zero h0 (by omega)

private def polyToModelSpaceLin (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    Polynomial.degreeLT ℂ as.length →ₗ[ℂ] hardyModelSpace (blaschkeProductMultiplier u as) where
  toFun P := ⟨toeplitz (ratLinf as P.1) (hardyBasis 0),
    toeplitz_ratLinf_mem_hardyModelSpace u as P⟩
  map_add' P Q := by
    apply Subtype.ext; apply Subtype.ext; apply Lp.ext
    filter_upwards [coeFn_toeplitz_ratLinf as (P.1 + Q.1), coeFn_toeplitz_ratLinf as P.1,
      coeFn_toeplitz_ratLinf as Q.1,
      Lp.coeFn_add ((toeplitz (ratLinf as P.1) (hardyBasis 0) : HardySpace) : L2T)
        ((toeplitz (ratLinf as Q.1) (hardyBasis 0) : HardySpace) : L2T)]
      with t hpq hp hq hadd
    change ((toeplitz (ratLinf as (P.1 + Q.1)) (hardyBasis 0) : HardySpace) : L2T) t =
      (((toeplitz (ratLinf as P.1) (hardyBasis 0) : HardySpace) : L2T) +
        ((toeplitz (ratLinf as Q.1) (hardyBasis 0) : HardySpace) : L2T)) t
    rw [hpq, hadd, Pi.add_apply, hp, hq, ratFn, ratFn, ratFn, Polynomial.eval_add, add_div]
  map_smul' c P := by
    apply Subtype.ext; apply Subtype.ext; apply Lp.ext
    filter_upwards [coeFn_toeplitz_ratLinf as (c • P.1), coeFn_toeplitz_ratLinf as P.1,
      Lp.coeFn_smul c ((toeplitz (ratLinf as P.1) (hardyBasis 0) : HardySpace) : L2T)]
      with t hcp hp hsm
    change ((toeplitz (ratLinf as (c • P.1)) (hardyBasis 0) : HardySpace) : L2T) t =
      (c • ((toeplitz (ratLinf as P.1) (hardyBasis 0) : HardySpace) : L2T)) t
    rw [hcp, hsm, Pi.smul_apply, smul_eq_mul, hp, ratFn, ratFn, Polynomial.eval_smul,
      smul_eq_mul, mul_div_assoc]

private lemma polyToModelSpaceLin_injective (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    Function.Injective (polyToModelSpaceLin u as) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply Subtype.ext
  have hdisk0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, P.1.eval w = 0 := by
    intro w hw
    have h0 : (toeplitz (ratLinf as P.1) (hardyBasis 0)).diskFunction w = 0 := by
      have hval : (polyToModelSpaceLin u as P : HardySpace) = 0 := congrArg Subtype.val hP
      change (polyToModelSpaceLin u as P : HardySpace).diskFunction w = 0
      rw [hval, HardySpace.diskFunction_zero]
    rw [(ratLinf_spec as P.1).2 w hw, ratFn, div_eq_zero_iff] at h0
    exact h0.resolve_right (blaschkeDenomPoly_eval_ne_zero as (Metric.ball_subset_closedBall hw))
  by_contra hPne
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ (P.1.roots.toFinset : Set ℂ) := by
    intro w hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    exact hdisk0 w hw
  have hinf : (Metric.ball (0 : ℂ) 1).Infinite := by
    have hsubR : (fun r : ℝ ↦ (r : ℂ)) '' Set.Ioo (0 : ℝ) 1 ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1
    exact ((Set.Ioo_infinite zero_lt_one).image
      (Complex.ofReal_injective.injOn)).mono hsubR
  exact hinf ((P.1.roots.toFinset.finite_toSet).subset hsub)

/-- Rational characterization of the finite Blaschke model space $K_\theta$: linear equivalence
identifying $\mathbb{C}_{< n}[X]$ with $K_\theta$ via $P \mapsto P / Q$, where
$Q(z) = \prod_{a \in as} (1 - \bar{a} z)$. -/
def polyEquivModelSpace (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    Polynomial.degreeLT ℂ as.length ≃ₗ[ℂ] hardyModelSpace (blaschkeProductMultiplier u as) := by
  have : FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
    finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u as
  have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ as.length) :=
    (Polynomial.degreeLTEquiv ℂ as.length).symm.finiteDimensional
  have hfin_eq : Module.finrank ℂ (Polynomial.degreeLT ℂ as.length) =
      Module.finrank ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) := by
    rw [finrank_hardyModelSpace_blaschkeProductMultiplier,
      (Polynomial.degreeLTEquiv ℂ as.length).finrank_eq, Module.finrank_fin_fun]
  have hbij : Function.Bijective (polyToModelSpaceLin u as) :=
    ⟨polyToModelSpaceLin_injective u as,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
        (polyToModelSpaceLin_injective u as)⟩
  exact LinearEquiv.ofBijective (polyToModelSpaceLin u as) hbij

/-- Continuous evaluation $f(z) = P_f(z) / Q(z)$ of a function $f \in K_\theta$ on $\mathbb{C}$,
extending its disc function continuously to the closed unit disk $\overline{\mathbb{D}}$. -/
def modelSpaceEval (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) (z : ℂ) : ℂ :=
  ((polyEquivModelSpace u as).symm f).1.eval z / (blaschkeDenomPoly as).eval z

/-- Definitional formula for `HardyModelSpace.modelSpaceEval`. -/
theorem modelSpaceEval_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) (z : ℂ) :
    modelSpaceEval u as f z =
      ((polyEquivModelSpace u as).symm f).1.eval z / (blaschkeDenomPoly as).eval z := by
  rfl

/-- Evaluation of `HardyModelSpace.polyEquivModelSpace` at $z$ is $P(z) / Q(z)$. -/
@[simp]
theorem modelSpaceEval_polyEquivModelSpace (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (P : Polynomial.degreeLT ℂ as.length) (z : ℂ) :
    modelSpaceEval u as (polyEquivModelSpace u as P) z =
      P.1.eval z / (blaschkeDenomPoly as).eval z := by
  rw [modelSpaceEval_def, LinearEquiv.symm_apply_apply]

/-- `HardyModelSpace.modelSpaceEval` vanishes at $0 \in K_\theta$. -/
@[simp]
theorem modelSpaceEval_zero (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    modelSpaceEval u as 0 z = 0 := by
  rw [modelSpaceEval_def, map_zero, Submodule.coe_zero, Polynomial.eval_zero, zero_div]

/-- Additivity of `HardyModelSpace.modelSpaceEval`. -/
@[simp]
theorem modelSpaceEval_add (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f g : hardyModelSpace (blaschkeProductMultiplier u as)) (z : ℂ) :
    modelSpaceEval u as (f + g) z = modelSpaceEval u as f z + modelSpaceEval u as g z := by
  rw [modelSpaceEval_def, map_add, Submodule.coe_add, Polynomial.eval_add, add_div,
    ← modelSpaceEval_def, ← modelSpaceEval_def]

/-- Homogeneity of `HardyModelSpace.modelSpaceEval`. -/
@[simp]
theorem modelSpaceEval_smul (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (c : ℂ) (f : hardyModelSpace (blaschkeProductMultiplier u as)) (z : ℂ) :
    modelSpaceEval u as (c • f) z = c * modelSpaceEval u as f z := by
  rw [modelSpaceEval_def, map_smul, SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul,
    mul_div_assoc, ← modelSpaceEval_def]

/-- Subtractivity of `HardyModelSpace.modelSpaceEval`. -/
@[simp]
theorem modelSpaceEval_sub (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f g : hardyModelSpace (blaschkeProductMultiplier u as)) (z : ℂ) :
    modelSpaceEval u as (f - g) z = modelSpaceEval u as f z - modelSpaceEval u as g z := by
  rw [modelSpaceEval_def, map_sub, Submodule.coe_sub, Polynomial.eval_sub, sub_div,
    ← modelSpaceEval_def, ← modelSpaceEval_def]

/-- Inside $\mathbb{D}$, `HardyModelSpace.modelSpaceEval` agrees with `HardySpace.diskFunction`. -/
theorem modelSpaceEval_eq_diskFunction (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) {z : ℂ} (hz : ‖z‖ < 1) :
    modelSpaceEval u as f z = (f : HardySpace).diskFunction z := by
  let P := (polyEquivModelSpace u as).symm f
  have hf : f = polyEquivModelSpace u as P := ((polyEquivModelSpace u as).apply_symm_apply f).symm
  rw [hf, modelSpaceEval_polyEquivModelSpace]
  have hcoe : (polyEquivModelSpace u as P : HardySpace) =
      toeplitz (ratLinf as P.1) (hardyBasis 0) := rfl
  rw [hcoe, (ratLinf_spec as P.1).2 z (mem_ball_zero_iff.mpr hz), ratFn]

/-- Almost everywhere on $\mathbb{T}$, the $L^2$ boundary representative of $f \in K_\theta$
agrees with `modelSpaceEval u as f ∘ fourier 1`. -/
theorem modelSpaceEval_ae_eq_coeFn (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) =
        modelSpaceEval u as f (fourier (T := 1) 1 t) := by
  let P := (polyEquivModelSpace u as).symm f
  have hf : f = polyEquivModelSpace u as P := ((polyEquivModelSpace u as).apply_symm_apply f).symm
  rw [hf]
  filter_upwards [coeFn_toeplitz_ratLinf as P.1] with t ht
  rw [modelSpaceEval_polyEquivModelSpace, fourier_one]
  exact ht

/-- For every $f \in K_\theta$, `modelSpaceEval u as f` is continuous on $\overline{\mathbb{D}}$. -/
theorem continuousOn_modelSpaceEval_closedBall (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) :
    ContinuousOn (modelSpaceEval u as f) (Metric.closedBall (0 : ℂ) 1) := by
  have heq : modelSpaceEval u as f = ratFn as ((polyEquivModelSpace u as).symm f).1 :=
    funext fun _ ↦ rfl
  rw [heq]
  exact continuousOn_ratFn as _

/-- Every element of a finite Blaschke model space has an $L^\infty(\mathbb{T})$ boundary
representative. -/
theorem exists_lpTop_ae_eq_of_mem_blaschkeModelSpace (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) :
    ∃ fInf : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      (fInf : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) := by
  refine ⟨ratLinf as ((polyEquivModelSpace u as).symm f).1, ?_⟩
  filter_upwards [coeFn_ratLinf as ((polyEquivModelSpace u as).symm f).1,
    modelSpaceEval_ae_eq_coeFn u as f] with t hrat hf
  rw [hrat, hf, fourier_one, modelSpaceEval_def, ratFn]

/-- Boundary formula for the model conjugation $C_\theta$ on a finite Blaschke model space:
$(C_\theta f)(\zeta) = \theta(\zeta)\,\overline{\zeta f(\zeta)}$ for all $\zeta \in S^1$. -/
theorem modelSpaceEval_modelConjugation (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) (ζ : Circle) :
    modelSpaceEval u as
        (modelConjugation _ (isInnerMultiplier_blaschkeProductMultiplier u as) f) (ζ : ℂ) =
      blaschkeProductEval u as (ζ : ℂ) *
        starRingEnd ℂ ((ζ : ℂ) * modelSpaceEval u as f (ζ : ℂ)) := by
  let lhs : UnitAddCircle → ℂ := fun t ↦
    modelSpaceEval u as
      (modelConjugation _ (isInnerMultiplier_blaschkeProductMultiplier u as) f) (toC t)
  let rhs : UnitAddCircle → ℂ := fun t ↦
    blaschkeProductEval u as (toC t) * starRingEnd ℂ (toC t * modelSpaceEval u as f (toC t))
  have hlhs_cont : Continuous lhs :=
    (continuousOn_modelSpaceEval_closedBall u as _).comp_continuous cont_toC fun t ↦ by
      simp [Metric.mem_closedBall, Circle.norm_coe]
  have hrhs_cont : Continuous rhs := by
    have hB : Continuous (fun t ↦ blaschkeProductEval u as (toC t)) :=
      (continuousOn_blaschkeProductEval_closedBall u as).comp_continuous cont_toC fun t ↦ by
        simp [Metric.mem_closedBall, Circle.norm_coe]
    have hf : Continuous (fun t ↦ modelSpaceEval u as f (toC t)) :=
      (continuousOn_modelSpaceEval_closedBall u as f).comp_continuous cont_toC fun t ↦ by
        simp [Metric.mem_closedBall, Circle.norm_coe]
    exact hB.mul (Complex.continuous_conj.comp (cont_toC.mul hf))
  have hae : lhs =ᵐ[μT] rhs := by
    let θ := blaschkeProductMultiplier u as
    have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
    filter_upwards [modelSpaceEval_ae_eq_coeFn u as (modelConjugation θ hθ f),
      modelSpaceEval_ae_eq_coeFn u as f,
      blaschkeProductEval_ae_eq_coeFn u as,
      Lp.coeFn_lpSMul (r := 2) θ
        (fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T) : L2T),
      Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ (-1))
        (star ((f : HardySpace) : L2T) : L2T),
      coeFn_fourierLp (T := 1) ∞ (-1),
      Lp.coeFn_star ((f : HardySpace) : L2T)]
      with t hCf hf hB hm1 hm2 hfm1 hst
    dsimp only [lhs, rhs, toC]
    rw [← fourier_one (T := 1) (x := t), ← hCf, coe_modelConjugation_apply, hm1, Pi.smul_apply',
      smul_eq_mul, hm2, Pi.smul_apply', smul_eq_mul, hB, hfm1, hst, Pi.star_apply,
      RCLike.star_def, hf, map_mul]
    have hfm1_eq : fourier (T := 1) (-1) t = starRingEnd ℂ (fourier (T := 1) 1 t) := by
      rw [fourier_apply, fourier_apply, neg_smul, one_zsmul, AddCircle.toCircle_neg,
        Circle.coe_inv_eq_conj]
    rw [hfm1_eq, fourier_one]
  have : μT.IsOpenPosMeasure := isOpenPosMeasure_haarAddCircle
  have hfun : lhs = rhs := (hlhs_cont.ae_eq_iff_eq μT hrhs_cont).mp hae
  obtain ⟨t, ht⟩ := toCircle_surjective ζ
  have hpt := congrFun hfun t
  simpa only [lhs, rhs, toC, ht] using hpt

end RationalModelSpace

/-! ### Section 3: Boundary Derivative and Boundary Reproducing Kernel $k_\zeta^\theta$ -/

section BoundaryKernel

private lemma hasDerivAt_blaschkeFactor_circle {a : ℂ} (ha : ‖a‖ < 1) (ζ : Circle) :
    HasDerivAt (fun z : ℂ ↦ (z - a) / (1 - starRingEnd ℂ a * z))
      (((ζ : ℂ) - a) / (1 - starRingEnd ℂ a * (ζ : ℂ)) *
        starRingEnd ℂ (ζ : ℂ) * (((1 - ‖a‖ ^ 2) / ‖(ζ : ℂ) - a‖ ^ 2 : ℝ) : ℂ)) (ζ : ℂ) := by
  have hden : 1 - starRingEnd ℂ a * (ζ : ℂ) ≠ 0 :=
    Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha) (by simp)
      (by simp [Metric.mem_closedBall, Circle.norm_coe])
  have hnum_d : HasDerivAt (fun z : ℂ ↦ z - a) 1 (ζ : ℂ) :=
    (hasDerivAt_id (ζ : ℂ)).sub_const a
  have hden_d : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a)) (ζ : ℂ) := by
    have h1 := ((hasDerivAt_id (ζ : ℂ)).const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
    have hfn : (fun x : ℂ ↦ 1 - starRingEnd ℂ a * id x) =
        fun z : ℂ ↦ 1 - starRingEnd ℂ a * z := rfl
    rw [hfn, mul_one] at h1
    exact h1
  have hq := hnum_d.div hden_d hden
  have hsub_ne : (ζ : ℂ) - a ≠ 0 := by
    intro h0
    have heq : (ζ : ℂ) = a := sub_eq_zero.mp h0
    rw [← heq, Circle.norm_coe] at ha
    exact lt_irrefl 1 ha
  have hden_rel : 1 - starRingEnd ℂ a * (ζ : ℂ) = (ζ : ℂ) * starRingEnd ℂ ((ζ : ℂ) - a) := by
    rw [map_sub, mul_sub, circle_mul_conj, mul_comm (ζ : ℂ) (starRingEnd ℂ a)]
  have hnorm_sq : (‖(ζ : ℂ) - a‖ : ℂ) ^ 2 = ((ζ : ℂ) - a) * starRingEnd ℂ ((ζ : ℂ) - a) := by
    rw [Complex.mul_conj']
  have ha_sq : (‖a‖ : ℂ) ^ 2 = a * starRingEnd ℂ a := by
    rw [Complex.mul_conj']
  convert hq using 1
  push_cast
  rw [hnorm_sq, ha_sq]
  have hnum_id : 1 * (1 - starRingEnd ℂ a * (ζ : ℂ)) - ((ζ : ℂ) - a) * -(starRingEnd ℂ a) =
      1 - a * starRingEnd ℂ a := by ring
  rw [hnum_id, hden_rel]
  have hconj_sub_ne : starRingEnd ℂ ((ζ : ℂ) - a) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hsub_ne
  have hζ_ne : (ζ : ℂ) ≠ 0 := by
    intro h0
    have := Circle.norm_coe ζ
    rw [h0, norm_zero] at this
    norm_num at this
  have hζ_inv : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := circle_conj_mul ζ
  field_simp [hsub_ne, hconj_sub_ne, hζ_ne]
  linear_combination (1 - a * starRingEnd ℂ a) * hζ_inv

private lemma hasDerivAt_blaschkeProductEval_circle (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    HasDerivAt (blaschkeProductEval u as)
      (blaschkeProductEval u as (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) *
        (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ)) (ζ : ℂ) := by
  induction as with
  | nil =>
    have heq : blaschkeProductEval u [] = fun _ ↦ (u : ℂ) := by
      ext z; simp [blaschkeProductEval_def]
    rw [heq]
    simpa using hasDerivAt_const (ζ : ℂ) (u : ℂ)
  | cons a as ih =>
    have hfun : blaschkeProductEval u (a :: as) =
        fun z ↦ ((z - a.1) / (1 - starRingEnd ℂ a.1 * z)) * blaschkeProductEval u as z := by
      ext z
      simp only [blaschkeProductEval_def, List.map_cons, List.prod_cons]
      ring
    rw [hfun]
    have hd := (hasDerivAt_blaschkeFactor_circle (mem_ball_zero_iff.mp a.2) ζ).mul ih
    convert hd using 1
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add]
    ring

/-- Boundary derivative formula for a finite Blaschke product on $S^1$:
$\theta'(\zeta) = \theta(\zeta)\bar{\zeta}\sum_{a \in as} \frac{1 - |a|^2}{|\zeta - a|^2}$. -/
theorem deriv_blaschkeProductEval_circle (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) :
    deriv (blaschkeProductEval u as) (ζ : ℂ) =
      blaschkeProductEval u as (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) *
        (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ) :=
  (hasDerivAt_blaschkeProductEval_circle u as ζ).deriv

private def boundaryEvalLin (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    hardyModelSpace (blaschkeProductMultiplier u as) →ₗ[ℂ] ℂ where
  toFun f := modelSpaceEval u as f (ζ : ℂ)
  map_add' f g := modelSpaceEval_add u as f g (ζ : ℂ)
  map_smul' c f := by simp [modelSpaceEval_smul]

/-- Boundary reproducing kernel $k_\zeta^\theta \in K_\theta$ ($\zeta \in S^1$) representing
point evaluation $f \mapsto f(\zeta)$ via Riesz representation. -/
def boundaryModelKernel (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    hardyModelSpace (blaschkeProductMultiplier u as) := by
  have : FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
    finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u as
  exact (InnerProductSpace.toDual ℂ (hardyModelSpace (blaschkeProductMultiplier u as))).symm
    (boundaryEvalLin u as ζ).toContinuousLinearMap

/-- Reproducing property of `HardyModelSpace.boundaryModelKernel`:
$\langle k_\zeta^\theta, f \rangle = f(\zeta)$ for every $f \in K_\theta$. -/
@[simp↓]
theorem inner_boundaryModelKernel (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) (f : hardyModelSpace (blaschkeProductMultiplier u as)) :
    ⟪boundaryModelKernel u as ζ, f⟫_ℂ = modelSpaceEval u as f (ζ : ℂ) := by
  have : FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
    finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u as
  rw [boundaryModelKernel, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Uniqueness characterization of `HardyModelSpace.boundaryModelKernel`. -/
theorem eq_boundaryModelKernel_iff (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) (k : hardyModelSpace (blaschkeProductMultiplier u as)) :
    k = boundaryModelKernel u as ζ ↔ ∀ f, ⟪k, f⟫_ℂ = modelSpaceEval u as f (ζ : ℂ) := by
  constructor
  · rintro rfl f
    exact inner_boundaryModelKernel u as ζ f
  · intro h
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [h f, inner_boundaryModelKernel]

private lemma modelSpaceEval_modelReproducingKernel_circle (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (z : Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    modelSpaceEval u as
        (modelReproducingKernel (blaschkeProductMultiplier u as) z) (ζ : ℂ) =
      (1 - starRingEnd ℂ (blaschkeProductEval u as (z : ℂ)) *
        blaschkeProductEval u as (ζ : ℂ)) / (1 - starRingEnd ℂ (z : ℂ) * (ζ : ℂ)) := by
  let θ := blaschkeProductMultiplier u as
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  let seq : ℕ → ℂ := fun n ↦ (radialSeq n : ℂ) * (ζ : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (ζ : ℂ)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq).mul_const (ζ : ℂ)
    rwa [Complex.ofReal_one, one_mul] at h1
  have hseq_ball : ∀ n, seq n ∈ Metric.ball (0 : ℂ) 1 := by
    intro n
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialSeq_pos n).le,
      Circle.norm_coe, mul_one]
    exact radialSeq_lt_one n
  have hseq_closed : ∀ n, seq n ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun n ↦ Metric.ball_subset_closedBall (hseq_ball n)
  have hden_ne : 1 - starRingEnd ℂ (z : ℂ) * (ζ : ℂ) ≠ 0 :=
    Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr (mem_ball_zero_iff.mp z.2))
      (by simp) (by simp [Metric.mem_closedBall, Circle.norm_coe])
  have hlhs : Tendsto (fun n ↦ modelSpaceEval u as (modelReproducingKernel θ z) (seq n))
      atTop (𝓝 (modelSpaceEval u as (modelReproducingKernel θ z) (ζ : ℂ))) :=
    ((continuousOn_modelSpaceEval_closedBall u as _).continuousWithinAt
      (by simp [Metric.mem_closedBall, Circle.norm_coe])).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
        (Eventually.of_forall hseq_closed))
  have hrhs_cont : ContinuousWithinAt
      (fun w : ℂ ↦ (1 - starRingEnd ℂ (blaschkeProductEval u as (z : ℂ)) *
        blaschkeProductEval u as w) / (1 - starRingEnd ℂ (z : ℂ) * w))
      (Metric.closedBall (0 : ℂ) 1) (ζ : ℂ) :=
    (continuousWithinAt_const.sub (continuousWithinAt_const.mul
      ((continuousOn_blaschkeProductEval_closedBall u as).continuousWithinAt
        (by simp [Metric.mem_closedBall, Circle.norm_coe])))).div
      (continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)) hden_ne
  have hrhs : Tendsto
      (fun n ↦ (1 - starRingEnd ℂ (blaschkeProductEval u as (z : ℂ)) *
        blaschkeProductEval u as (seq n)) / (1 - starRingEnd ℂ (z : ℂ) * seq n))
      atTop (𝓝 ((1 - starRingEnd ℂ (blaschkeProductEval u as (z : ℂ)) *
        blaschkeProductEval u as (ζ : ℂ)) / (1 - starRingEnd ℂ (z : ℂ) * (ζ : ℂ)))) :=
    hrhs_cont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
        (Eventually.of_forall hseq_closed))
  have heq_seq : ∀ n,
      modelSpaceEval u as (modelReproducingKernel θ z) (seq n) =
        (1 - starRingEnd ℂ (blaschkeProductEval u as (z : ℂ)) *
          blaschkeProductEval u as (seq n)) / (1 - starRingEnd ℂ (z : ℂ) * seq n) := by
    intro n
    have hzn : ‖seq n‖ < 1 := mem_ball_zero_iff.mp (hseq_ball n)
    rw [modelSpaceEval_eq_diskFunction u as _ hzn,
      diskFunction_modelReproducingKernel_of_isInnerMultiplier hθ z hzn,
      ← blaschkeProductEval_eq_diskFunction_toeplitz u as (mem_ball_zero_iff.mp z.2),
      ← blaschkeProductEval_eq_diskFunction_toeplitz u as hzn]
  exact tendsto_nhds_unique hlhs (by simpa only [← heq_seq] using hrhs)

private lemma modelSpaceEval_boundaryModelKernel_ball (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    modelSpaceEval u as (boundaryModelKernel u as ζ) z =
      (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) * blaschkeProductEval u as z) /
        (1 - starRingEnd ℂ (ζ : ℂ) * z) := by
  let θ := blaschkeProductMultiplier u as
  let zBall : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
  rw [modelSpaceEval_eq_diskFunction u as _ (mem_ball_zero_iff.mp hz),
    ← inner_modelReproducingKernel θ zBall (boundaryModelKernel u as ζ),
    ← inner_conj_symm, inner_boundaryModelKernel,
    modelSpaceEval_modelReproducingKernel_circle u as zBall ζ]
  dsimp only [zBall]
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_conj]
  ring

/-- Explicit closed-disk formula for the boundary reproducing kernel $k_\zeta^\theta$:
$k_\zeta^\theta(z) = \frac{1 - \overline{\theta(\zeta)}\,\theta(z)}{1 - \bar{\zeta} z}$ for
all $z \in \overline{\mathbb{D}} \setminus \{\zeta\}$. -/
theorem modelSpaceEval_boundaryModelKernel_of_ne (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hne : z ≠ (ζ : ℂ)) :
    modelSpaceEval u as (boundaryModelKernel u as ζ) z =
      (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) * blaschkeProductEval u as z) /
        (1 - starRingEnd ℂ (ζ : ℂ) * z) := by
  let seq : ℕ → ℂ := fun n ↦ (radialSeq n : ℂ) * z
  have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq).mul_const z
    rwa [Complex.ofReal_one, one_mul] at h1
  have hseq_ball : ∀ n, seq n ∈ Metric.ball (0 : ℂ) 1 := by
    intro n
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialSeq_pos n).le]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    calc radialSeq n * ‖z‖ ≤ radialSeq n * 1 := mul_le_mul_of_nonneg_left hz1 (radialSeq_pos n).le
      _ < 1 := by rw [mul_one]; exact radialSeq_lt_one n
  have hseq_closed : ∀ n, seq n ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun n ↦ Metric.ball_subset_closedBall (hseq_ball n)
  have hden_ne : 1 - starRingEnd ℂ (ζ : ℂ) * z ≠ 0 := by
    intro h0
    apply hne
    have h1 : starRingEnd ℂ (ζ : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
    calc z = ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * z := by rw [circle_mul_conj, one_mul]
      _ = (ζ : ℂ) * (starRingEnd ℂ (ζ : ℂ) * z) := by ring
      _ = (ζ : ℂ) := by rw [h1, mul_one]
  have hlhs : Tendsto (fun n ↦ modelSpaceEval u as (boundaryModelKernel u as ζ) (seq n))
      atTop (𝓝 (modelSpaceEval u as (boundaryModelKernel u as ζ) z)) :=
    ((continuousOn_modelSpaceEval_closedBall u as _).continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
        (Eventually.of_forall hseq_closed))
  have hrhs_cont : ContinuousWithinAt
      (fun w : ℂ ↦ (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        blaschkeProductEval u as w) / (1 - starRingEnd ℂ (ζ : ℂ) * w))
      (Metric.closedBall (0 : ℂ) 1) z :=
    (continuousWithinAt_const.sub (continuousWithinAt_const.mul
      ((continuousOn_blaschkeProductEval_closedBall u as).continuousWithinAt hz))).div
      (continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)) hden_ne
  have hrhs : Tendsto
      (fun n ↦ (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        blaschkeProductEval u as (seq n)) / (1 - starRingEnd ℂ (ζ : ℂ) * seq n))
      atTop (𝓝 ((1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        blaschkeProductEval u as z) / (1 - starRingEnd ℂ (ζ : ℂ) * z))) :=
    hrhs_cont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
        (Eventually.of_forall hseq_closed))
  have heq_seq : ∀ n,
      modelSpaceEval u as (boundaryModelKernel u as ζ) (seq n) =
        (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
          blaschkeProductEval u as (seq n)) / (1 - starRingEnd ℂ (ζ : ℂ) * seq n) :=
    fun n ↦ modelSpaceEval_boundaryModelKernel_ball u as ζ (hseq_ball n)
  exact tendsto_nhds_unique hlhs (by simpa only [← heq_seq] using hrhs)

/-- Diagonal evaluation of the boundary reproducing kernel:
$k_\zeta^\theta(\zeta) = \|k_\zeta^\theta\|^2$. -/
theorem modelSpaceEval_boundaryModelKernel_self (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    modelSpaceEval u as (boundaryModelKernel u as ζ) (ζ : ℂ) =
      (‖boundaryModelKernel u as ζ‖ ^ 2 : ℂ) := by
  rw [← inner_boundaryModelKernel, inner_self_eq_norm_sq_to_K]
  simp

/-- Angular-derivative norm identity for the boundary reproducing kernel:
$\|k_\zeta^\theta\|^2 = \sum_{a \in as} \frac{1 - |a|^2}{|\zeta - a|^2}$. -/
theorem norm_sq_boundaryModelKernel_eq_sum (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    ‖boundaryModelKernel u as ζ‖ ^ 2 =
      (as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← modelSpaceEval_boundaryModelKernel_self u as ζ]
  let seq : ℕ → ℂ := fun n ↦ (radialSeq n : ℂ) * (ζ : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (ζ : ℂ)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq).mul_const (ζ : ℂ)
    rwa [Complex.ofReal_one, one_mul] at h1
  have hseq_ball : ∀ n, seq n ∈ Metric.ball (0 : ℂ) 1 := by
    intro n
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialSeq_pos n).le,
      Circle.norm_coe, mul_one]
    exact radialSeq_lt_one n
  have hseq_ne : ∀ n, seq n ≠ (ζ : ℂ) := by
    intro n h
    have hnorm := congrArg norm h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialSeq_pos n).le, Circle.norm_coe,
      mul_one] at hnorm
    exact (radialSeq_lt_one n).ne hnorm
  have hlhs : Tendsto (fun n ↦ modelSpaceEval u as (boundaryModelKernel u as ζ) (seq n))
      atTop (𝓝 (modelSpaceEval u as (boundaryModelKernel u as ζ) (ζ : ℂ))) :=
    ((continuousOn_modelSpaceEval_closedBall u as _).continuousWithinAt
      (by simp [Metric.mem_closedBall, Circle.norm_coe])).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
        (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hseq_ball n)))
  have hB1 : starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
      blaschkeProductEval u as (ζ : ℂ) = 1 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow,
      norm_blaschkeProductEval_eq_one u as (by simp [Circle.norm_coe]), one_pow,
      Complex.ofReal_one]
  have hd := hasDerivAt_blaschkeProductEval_circle u as ζ
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
      (Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr (hseq_ne n)))
  have hrhs := hslope.const_mul ((ζ : ℂ) * starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)))
  have hlim_eq :
      (ζ : ℂ) * starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        (blaschkeProductEval u as (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) *
          (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ)) =
        (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ) := by
    calc (ζ : ℂ) * starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
          (blaschkeProductEval u as (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) *
            (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ))
        = ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) *
            (starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
              blaschkeProductEval u as (ζ : ℂ)) *
            (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ) := by ring
      _ = (((as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum : ℝ) : ℂ) := by
          rw [circle_mul_conj, hB1, one_mul, one_mul]
  rw [hlim_eq] at hrhs
  have heq_seq : ∀ n,
      modelSpaceEval u as (boundaryModelKernel u as ζ) (seq n) =
        (ζ : ℂ) * starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
          slope (blaschkeProductEval u as) (ζ : ℂ) (seq n) := by
    intro n
    rw [modelSpaceEval_boundaryModelKernel_ball u as ζ (hseq_ball n), slope_def_field]
    have hsub_ne : seq n - (ζ : ℂ) ≠ 0 := sub_ne_zero.mpr (hseq_ne n)
    have hden_eq : 1 - starRingEnd ℂ (ζ : ℂ) * seq n =
        -(starRingEnd ℂ (ζ : ℂ) * (seq n - (ζ : ℂ))) := by
      calc 1 - starRingEnd ℂ (ζ : ℂ) * seq n
          = starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) - starRingEnd ℂ (ζ : ℂ) * seq n := by
            rw [circle_conj_mul]
        _ = -(starRingEnd ℂ (ζ : ℂ) * (seq n - (ζ : ℂ))) := by ring
    have hnum_eq : 1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
          blaschkeProductEval u as (seq n) =
        -(starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
          (blaschkeProductEval u as (seq n) - blaschkeProductEval u as (ζ : ℂ))) := by
      calc 1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
            blaschkeProductEval u as (seq n)
          = starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
              blaschkeProductEval u as (ζ : ℂ) -
            starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
              blaschkeProductEval u as (seq n) := by rw [hB1]
        _ = -(starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
              (blaschkeProductEval u as (seq n) - blaschkeProductEval u as (ζ : ℂ))) := by ring
    have hζc_ne : starRingEnd ℂ (ζ : ℂ) ≠ 0 := by
      intro h0
      have := circle_conj_mul ζ
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    rw [hden_eq, hnum_eq, neg_div_neg_eq]
    field_simp [hsub_ne, hζc_ne]
    linear_combination
      (blaschkeProductEval u as (seq n) - blaschkeProductEval u as (ζ : ℂ)) *
      starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) * (circle_mul_conj ζ).symm
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (heq_seq n).symm)

private lemma sum_poisson_pos (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) (ζ : Circle) :
    0 < (as.map fun a ↦ (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2).sum := by
  cases as with
  | nil => exact absurd rfl has
  | cons a as' =>
    simp only [List.map_cons, List.sum_cons]
    have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
    have hnum : 0 < 1 - ‖a.1‖ ^ 2 := by nlinarith [norm_nonneg a.1]
    have hden : 0 < ‖(ζ : ℂ) - a.1‖ ^ 2 := by
      have hne : (ζ : ℂ) - a.1 ≠ 0 := by
        intro h0
        have heq : (ζ : ℂ) = a.1 := sub_eq_zero.mp h0
        rw [← heq, Circle.norm_coe] at ha
        exact lt_irrefl 1 ha
      exact pow_pos (norm_pos_iff.mpr hne) 2
    have hfirst : 0 < (1 - ‖a.1‖ ^ 2) / ‖(ζ : ℂ) - a.1‖ ^ 2 := div_pos hnum hden
    have hrest : 0 ≤ (as'.map fun b ↦ (1 - ‖b.1‖ ^ 2) / ‖(ζ : ℂ) - b.1‖ ^ 2).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨b, -, rfl⟩
      have hb : ‖b.1‖ < 1 := mem_ball_zero_iff.mp b.2
      exact div_nonneg (by nlinarith [norm_nonneg b.1]) (sq_nonneg _)
    linarith

/-- For any nonconstant finite Blaschke product, every boundary reproducing kernel $k_\zeta^\theta$
has strictly positive norm. -/
theorem norm_boundaryModelKernel_pos (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (ζ : Circle) :
    0 < ‖boundaryModelKernel u as ζ‖ := by
  have hsq : 0 < ‖boundaryModelKernel u as ζ‖ ^ 2 := by
    rw [norm_sq_boundaryModelKernel_eq_sum u as ζ]
    exact sum_poisson_pos as has ζ
  nlinarith [norm_nonneg (boundaryModelKernel u as ζ)]

/-- Boundary reproducing kernels at distinct points in the same fiber of $\theta$ are
orthogonal. -/
theorem inner_boundaryModelKernel_eq_zero_of_eq (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    {ζ₁ ζ₂ : Circle} (hne : ζ₁ ≠ ζ₂)
    (heq : blaschkeProductEval u as (ζ₁ : ℂ) = blaschkeProductEval u as (ζ₂ : ℂ)) :
    ⟪boundaryModelKernel u as ζ₁, boundaryModelKernel u as ζ₂⟫_ℂ = 0 := by
  rw [inner_boundaryModelKernel,
    modelSpaceEval_boundaryModelKernel_of_ne u as ζ₂
      (by simp [Metric.mem_closedBall, Circle.norm_coe]) (Subtype.coe_ne_coe.mpr hne),
    heq]
  have hB1 : starRingEnd ℂ (blaschkeProductEval u as (ζ₂ : ℂ)) *
      blaschkeProductEval u as (ζ₂ : ℂ) = 1 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow,
      norm_blaschkeProductEval_eq_one u as (by simp [Circle.norm_coe]), one_pow,
      Complex.ofReal_one]
  rw [hB1, sub_self, zero_div]

/-- Eigen-identity of the model conjugation on boundary reproducing kernels:
$C_\theta k_\zeta^\theta = \theta(\zeta)\bar{\zeta}\,k_\zeta^\theta$. -/
theorem modelConjugation_boundaryModelKernel (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) :
    modelConjugation _ (isInnerMultiplier_blaschkeProductMultiplier u as)
        (boundaryModelKernel u as ζ) =
      (blaschkeProductEval u as (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) •
        boundaryModelKernel u as ζ := by
  let θ := blaschkeProductMultiplier u as
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  refine ext_inner_right ℂ fun f ↦ ?_
  have h1 : ⟪modelConjugation θ hθ (boundaryModelKernel u as ζ), f⟫_ℂ =
      ⟪modelConjugation θ hθ f, boundaryModelKernel u as ζ⟫_ℂ := by
    have h := inner_modelConjugation hθ (boundaryModelKernel u as ζ) (modelConjugation θ hθ f)
    rwa [modelConjugation_modelConjugation] at h
  rw [h1, ← inner_conj_symm, inner_boundaryModelKernel, modelSpaceEval_modelConjugation,
    inner_smul_left, inner_boundaryModelKernel]
  simp only [map_mul, Complex.conj_conj]
  ring

end BoundaryKernel

/-! ### Section 4: Exact $n$ Distinct Boundary Preimages -/

section BoundaryPreimages

private lemma natDegree_blaschkeNumPoly (as : List (Metric.ball (0 : ℂ) 1)) :
    (blaschkeNumPoly as).natDegree = as.length ∧ (blaschkeNumPoly as).Monic := by
  induction as with
  | nil =>
    simp [blaschkeNumPoly_def]
  | cons a as ih =>
    rcases ih with ⟨hdeg, hmon⟩
    rw [blaschkeNumPoly_def, List.map_cons, List.prod_cons, ← blaschkeNumPoly_def,
      List.length_cons]
    have hlin : (Polynomial.X - Polynomial.C a.1).Monic := Polynomial.monic_X_sub_C a.1
    refine ⟨?_, hlin.mul hmon⟩
    rw [hlin.natDegree_mul hmon, Polynomial.natDegree_X_sub_C, hdeg, Nat.add_comm]

private lemma blaschkeDenomPoly_degree_and_coeff (as : List (Metric.ball (0 : ℂ) 1)) :
    (blaschkeDenomPoly as).natDegree ≤ as.length ∧
      (blaschkeDenomPoly as).coeff as.length =
        (as.map fun a ↦ -(starRingEnd ℂ a.1)).prod := by
  induction as with
  | nil =>
    simp [blaschkeDenomPoly_def]
  | cons a as ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    rw [blaschkeDenomPoly_def, List.map_cons, List.prod_cons, ← blaschkeDenomPoly_def,
      List.length_cons, List.map_cons, List.prod_cons]
    let p := (1 : Polynomial ℂ) - Polynomial.C (starRingEnd ℂ a.1) * Polynomial.X
    have hp_deg : p.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hp_c1 : p.coeff 1 = -(starRingEnd ℂ a.1) := by
      simp [p, Polynomial.coeff_one]
    have hmul_deg : (p * blaschkeDenomPoly as).natDegree ≤ as.length + 1 :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    refine ⟨hmul_deg, ?_⟩
    change (p * blaschkeDenomPoly as).coeff (as.length + 1) = _
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (1, as.length)]
    · rw [hp_c1, hcoeff]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : 1 < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg hx1), zero_mul]
      · have hx2 : as.length < x.2 := by
          by_contra hle
          apply hne
          ext <;> dsimp <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hx2), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      omega

private lemma norm_prod_neg_conj_le_one (bs : List (Metric.ball (0 : ℂ) 1)) :
    ‖(bs.map fun b ↦ -(starRingEnd ℂ b.1)).prod‖ ≤ 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, norm_neg, Complex.norm_conj]
    have hb : ‖b.1‖ ≤ 1 := (mem_ball_zero_iff.mp b.2).le
    calc ‖b.1‖ * ‖(bs.map fun b ↦ -(starRingEnd ℂ b.1)).prod‖
        ≤ 1 * 1 := mul_le_mul hb ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Every nonconstant finite Blaschke product of degree $n \ge 1$ takes each unimodular value
$\gamma \in S^1$ at exactly $n$ distinct points of $S^1$. -/
theorem exists_bijective_preimages_blaschkeProductEval (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) (γ : Circle) :
    ∃ η : Fin as.length → Circle,
      Function.Injective η ∧
      (∀ i, blaschkeProductEval u as (η i : ℂ) = (γ : ℂ)) ∧
      (∀ z : Circle, blaschkeProductEval u as (z : ℂ) = (γ : ℂ) → z ∈ Set.range η) := by
  let R : Polynomial ℂ :=
    Polynomial.C (u : ℂ) * blaschkeNumPoly as - Polynomial.C (γ : ℂ) * blaschkeDenomPoly as
  have hN := natDegree_blaschkeNumPoly as
  have hQ := blaschkeDenomPoly_degree_and_coeff as
  have hR_deg_le : R.natDegree ≤ as.length := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hN.1.le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hQ.1
  have hprod_lt_one : ‖(as.map fun a ↦ -(starRingEnd ℂ a.1)).prod‖ < 1 := by
    cases as with
    | nil => exact absurd rfl has
    | cons a as' =>
      simp only [List.map_cons, List.prod_cons, norm_mul, norm_neg, Complex.norm_conj]
      have ha : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
      calc ‖a.1‖ * ‖(as'.map fun b ↦ -(starRingEnd ℂ b.1)).prod‖
          ≤ ‖a.1‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_prod_neg_conj_le_one as') (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact ha
  have hR_coeff_ne : R.coeff as.length ≠ 0 := by
    have hcoeff : R.coeff as.length =
        (u : ℂ) - (γ : ℂ) * (as.map fun a ↦ -(starRingEnd ℂ a.1)).prod := by
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQ.2]
      have hNc : (blaschkeNumPoly as).coeff as.length = 1 := by
        rw [← hN.1, ← Polynomial.leadingCoeff]
        exact hN.2
      rw [hNc, mul_one]
    rw [hcoeff]
    intro h0
    have heq : (u : ℂ) = (γ : ℂ) * (as.map fun a ↦ -(starRingEnd ℂ a.1)).prod :=
      sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [Circle.norm_coe, norm_mul, Circle.norm_coe, one_mul] at hnorm
    linarith
  have hR_ne : R ≠ 0 := fun h0 ↦ hR_coeff_ne (by simp [h0])
  have hR_natDeg : R.natDegree = as.length :=
    le_antisymm hR_deg_le (Polynomial.le_natDegree_of_ne_zero hR_coeff_ne)
  have hroot_sphere : ∀ z : ℂ, R.eval z = 0 → z ∈ Metric.sphere (0 : ℂ) 1 := by
    intro z hz
    have heq : (u : ℂ) * (blaschkeNumPoly as).eval z =
        (γ : ℂ) * (blaschkeDenomPoly as).eval z := by
      have : (u : ℂ) * (blaschkeNumPoly as).eval z -
          (γ : ℂ) * (blaschkeDenomPoly as).eval z = 0 := by
        simpa [R] using hz
      exact sub_eq_zero.mp this
    rw [mem_sphere_zero_iff_norm]
    rcases lt_trichotomy ‖z‖ 1 with hlt | h1 | hgt
    · have hQne : (blaschkeDenomPoly as).eval z ≠ 0 :=
        blaschkeDenomPoly_eval_ne_zero as
          (Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr hlt))
      have hBγ : blaschkeProductEval u as z = (γ : ℂ) := by
        rw [blaschkeProductEval_eq_div, heq, mul_div_cancel_right₀ _ hQne]
      have hlt1 := norm_blaschkeProductEval_lt_one u as has (mem_ball_zero_iff.mpr hlt)
      rw [hBγ, Circle.norm_coe] at hlt1
      exact absurd hlt1 (lt_irrefl 1)
    · exact h1
    · have hden_all : ∀ a ∈ (as.map Subtype.val : Multiset ℂ), starRingEnd ℂ a * z ≠ 1 := by
        intro a ha h1
        rw [Multiset.mem_coe, List.mem_map] at ha
        rcases ha with ⟨b, hb_mem, rfl⟩
        have hQ0 : (blaschkeDenomPoly as).eval z = 0 := by
          rw [blaschkeDenomPoly_eval]
          refine List.prod_eq_zero ?_
          rw [List.mem_map]
          exact ⟨b, hb_mem, by rw [h1, sub_self]⟩
        rw [hQ0, mul_zero] at heq
        have hu_ne : (u : ℂ) ≠ 0 := by
          intro h0; have := Circle.norm_coe u; rw [h0, norm_zero] at this; norm_num at this
        have hN0 : (blaschkeNumPoly as).eval z = 0 := (mul_eq_zero.mp heq).resolve_left hu_ne
        rw [blaschkeNumPoly_eval, List.prod_eq_zero_iff] at hN0
        rw [List.mem_map] at hN0
        rcases hN0 with ⟨c, -, hc⟩
        have hzc : z = c.1 := sub_eq_zero.mp hc
        have hc1 : ‖c.1‖ < 1 := mem_ball_zero_iff.mp c.2
        rw [hzc] at hgt
        linarith
      have hQne : (blaschkeDenomPoly as).eval z ≠ 0 := by
        rw [blaschkeDenomPoly_eval]
        refine List.prod_ne_zero ?_
        intro h0
        rw [List.mem_map] at h0
        rcases h0 with ⟨b, hb_mem, hb0⟩
        exact hden_all b.1 (by rw [Multiset.mem_coe, List.mem_map]; exact ⟨b, hb_mem, rfl⟩)
          (sub_eq_zero.mp hb0).symm
      have hBγ : blaschkeProductEval u as z = (γ : ℂ) := by
        rw [blaschkeProductEval_eq_div, heq, mul_div_cancel_right₀ _ hQne]
      have hne_ms : (as.map Subtype.val : Multiset ℂ) ≠ 0 := by
        cases as with
        | nil => exact absurd rfl has
        | cons _ _ => simp
      have hgt1 := Complex.one_lt_norm_blaschkeProduct u (isUnitDiscBlaschkeZeros_map_val as)
        hne_ms hgt hden_all
      rw [← blaschkeProductEval_eq_blaschkeProduct, hBγ, Circle.norm_coe] at hgt1
      exact absurd hgt1 (lt_irrefl 1)
  have hR_deriv_ne : ∀ z : ℂ, R.eval z = 0 → (Polynomial.derivative R).eval z ≠ 0 := by
    intro z hz
    have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := hroot_sphere z hz
    let ζ : Circle := ⟨z, hzs⟩
    have hQne : (blaschkeDenomPoly as).eval z ≠ 0 :=
      blaschkeDenomPoly_eval_ne_zero as (Metric.sphere_subset_closedBall hzs)
    have hBγ : blaschkeProductEval u as z = (γ : ℂ) := by
      have heq : (u : ℂ) * (blaschkeNumPoly as).eval z =
          (γ : ℂ) * (blaschkeDenomPoly as).eval z := sub_eq_zero.mp (by simpa [R] using hz)
      rw [blaschkeProductEval_eq_div, heq, mul_div_cancel_right₀ _ hQne]
    have hR_eq : ∀ w ∈ {w : ℂ | (blaschkeDenomPoly as).eval w ≠ 0},
        R.eval w = (blaschkeProductEval u as w - (γ : ℂ)) * (blaschkeDenomPoly as).eval w := by
      intro w hw
      rw [blaschkeProductEval_eq_div, sub_mul, div_mul_cancel₀ _ hw]
      simp [R]
    have hopen : IsOpen {w : ℂ | (blaschkeDenomPoly as).eval w ≠ 0} :=
      isOpen_ne.preimage (blaschkeDenomPoly as).continuous
    have hev : (fun w ↦ R.eval w) =ᶠ[𝓝 z]
        (fun w ↦ (blaschkeProductEval u as w - (γ : ℂ)) * (blaschkeDenomPoly as).eval w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hQne, hR_eq⟩
    have hd1 : HasDerivAt (fun w ↦ R.eval w) ((Polynomial.derivative R).eval z) z :=
      R.hasDerivAt z
    have hdB : HasDerivAt (fun w ↦ blaschkeProductEval u as w - (γ : ℂ))
        (deriv (blaschkeProductEval u as) z) z := by
      have h0 := (hasDerivAt_blaschkeProductEval_circle u as ζ).sub_const (γ : ℂ)
      rwa [← deriv_blaschkeProductEval_circle u as ζ] at h0
    have hd2 : HasDerivAt
        (fun w ↦ (blaschkeProductEval u as w - (γ : ℂ)) * (blaschkeDenomPoly as).eval w)
        (deriv (blaschkeProductEval u as) z * (blaschkeDenomPoly as).eval z +
          (blaschkeProductEval u as z - (γ : ℂ)) *
            (Polynomial.derivative (blaschkeDenomPoly as)).eval z) z :=
      hdB.mul ((blaschkeDenomPoly as).hasDerivAt z)
    have hd_eq : (Polynomial.derivative R).eval z =
        deriv (blaschkeProductEval u as) z * (blaschkeDenomPoly as).eval z := by
      have huniq := hd1.unique (hd2.congr_of_eventuallyEq hev)
      rwa [hBγ, sub_self, zero_mul, add_zero] at huniq
    rw [hd_eq]
    have hderiv_ne : deriv (blaschkeProductEval u as) (ζ : ℂ) ≠ 0 := by
      rw [deriv_blaschkeProductEval_circle u as ζ]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h0
        have := norm_blaschkeProductEval_eq_one u as hzs
        rw [h0, norm_zero] at this
        norm_num at this
      · intro h0
        have := circle_conj_mul ζ
        rw [h0, zero_mul] at this
        exact zero_ne_one this
      · exact_mod_cast (sum_poisson_pos as has ζ).ne'
    exact mul_ne_zero hderiv_ne hQne
  have hnodup : R.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_contra hgt
    have h2 : 2 ≤ R.rootMultiplicity z := by
      rw [← Polynomial.count_roots]
      omega
    have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ R :=
      (Polynomial.le_rootMultiplicity_iff hR_ne).mp h2
    rcases hdvd with ⟨S, hS⟩
    have hz0 : R.eval z = 0 := by
      rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_pow two_ne_zero, zero_mul]
    have hd0 : (Polynomial.derivative R).eval z = 0 := by
      rw [hS, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp
    exact hR_deriv_ne z hz0 hd0
  have hcard : R.roots.toFinset.card = as.length := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits R), hR_natDeg]
  let e : Fin as.length ≃ R.roots.toFinset := (R.roots.toFinset.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ ⟨(e i : ℂ), hroot_sphere (e i : ℂ)
      ((Polynomial.mem_roots hR_ne).mp (Multiset.mem_toFinset.mp (e i).2))⟩, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun x : Circle ↦ (x : ℂ)) hij
  · intro i
    have hroot : R.eval (e i : ℂ) = 0 :=
      (Polynomial.mem_roots hR_ne).mp (Multiset.mem_toFinset.mp (e i).2)
    have hzs : (e i : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := hroot_sphere (e i : ℂ) hroot
    have hQne : (blaschkeDenomPoly as).eval (e i : ℂ) ≠ 0 :=
      blaschkeDenomPoly_eval_ne_zero as (Metric.sphere_subset_closedBall hzs)
    have heq : (u : ℂ) * (blaschkeNumPoly as).eval (e i : ℂ) =
        (γ : ℂ) * (blaschkeDenomPoly as).eval (e i : ℂ) :=
      sub_eq_zero.mp (by simpa [R] using hroot)
    change blaschkeProductEval u as (e i : ℂ) = (γ : ℂ)
    rw [blaschkeProductEval_eq_div, heq, mul_div_cancel_right₀ _ hQne]
  · intro z hz
    have hQne : (blaschkeDenomPoly as).eval (z : ℂ) ≠ 0 :=
      blaschkeDenomPoly_eval_ne_zero as (by simp [Metric.mem_closedBall, Circle.norm_coe])
    have hroot : R.eval (z : ℂ) = 0 := by
      rw [blaschkeProductEval_eq_div] at hz
      have hmul : (u : ℂ) * (blaschkeNumPoly as).eval (z : ℂ) =
          (γ : ℂ) * (blaschkeDenomPoly as).eval (z : ℂ) := (div_eq_iff hQne).mp hz
      simp [R, hmul]
    have hmem : (z : ℂ) ∈ R.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hroot)
    refine ⟨e.symm ⟨(z : ℂ), hmem⟩, ?_⟩
    apply Subtype.ext
    change (e (e.symm ⟨(z : ℂ), hmem⟩) : ℂ) = (z : ℂ)
    rw [Equiv.apply_symm_apply]

end BoundaryPreimages

end HardyModelSpace
