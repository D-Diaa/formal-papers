module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Implicit Sensitivity Differentiation and Midpoint Linearization Error

Banach-space implicit function sensitivity differentiation, finite-dimensional coordinate Jacobian
formulas, second-order midpoint Taylor linearization remainder bounds on closed intervals, and
concrete nonlinear and coordinate witnesses under standard Lean axioms.

## Main declarations

* `Analysis.implicitSolution`, `Analysis.implicitSolution_def`,
  `Analysis.implicitSolution_apply_self`, `Analysis.eventually_implicitSolution_eq`,
  `Analysis.eventually_eq_implicitSolution_iff`,
  `Analysis.hasStrictFDerivAt_implicitSolution`, `Analysis.fderiv_implicitSolution_eq`,
  `Analysis.contDiffAt_implicitSolution`, `Analysis.implicitSolution_firstOrder_isLittleO`:
  Banach-space implicit solution map, local identity and uniqueness, strict Fréchet sensitivity
  formula $D\psi(p_0) = -(F'_X)^{-1} \circ (F' \circ \mathrm{inl}_{P, X})$, $C^n$ regularity
  preservation for $n \ge 1$, and first-order Taylor expansion remainder bound.
* `Analysis.isInvertible_inr_of_isUnit_det`, `Analysis.fderiv_implicitSolution_coord_eq`:
  invertibility of the state partial derivative from $\det(J_X) \in \mathbb{R}^\times$ and the
  coordinate Jacobian matrix identity $D\psi(p_0) = -J_X^{-1} J_P$.
* `Analysis.norm_sub_midpoint_taylor_le`, `Analysis.norm_sub_midpoint_taylor_le_eighth`,
  `Analysis.norm_sub_midpoint_taylor_le_of_contDiff`,
  `Analysis.norm_sub_midpoint_taylor_le_eighth_of_contDiff`:
  quadratic and eighth-diameter midpoint Taylor linearization remainder bounds on $[a, b]$.
* `Analysis.sqrtImplicit_witness`, `Analysis.linearSystem_coord_witness`,
  `Analysis.sq_midpoint_taylor_bound`, `Analysis.sq_midpoint_taylor_eighth_bound`:
  concrete implicit square root, $2 \times 1$ coordinate linear system, and quadratic midpoint
  Taylor witnesses.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Analysis

/-! ### 1. Banach-Space Implicit Solution and Sensitivity -/

section BanachImplicitSensitivity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Implicit solution map $\psi : P \to X$ associated with a map $F : P \times X \to Y$ strictly
differentiable at $(p_0, x_0)$ whose state partial derivative $F' \circ \mathrm{inr}_{P, X}$ is
invertible. -/
def implicitSolution
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) : P → X :=
  hF.implicitFunctionOfProdDomain hJ

theorem implicitSolution_def
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    implicitSolution hF hJ = hF.implicitFunctionOfProdDomain hJ :=
  by rfl

/-- At the base parameter $p_0$, `Analysis.implicitSolution` evaluates to $x_0$. -/
@[simp]
theorem implicitSolution_apply_self
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    implicitSolution hF hJ p₀ = x₀ :=
  eq_of_tendsto_nhds (hF.tendsto_implicitFunctionOfProdDomain hJ)

/-- On a neighborhood of $p_0$, `Analysis.implicitSolution` solves $F(p, \psi(p)) = F(p_0, x_0)$. -/
theorem eventually_implicitSolution_eq
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    ∀ᶠ p in nhds p₀, F (p, implicitSolution hF hJ p) = F (p₀, x₀) :=
  hF.eventually_apply_implicitFunctionOfProdDomain hJ

/-- Local uniqueness of `Analysis.implicitSolution`: on a neighborhood of $(p_0, x_0)$,
$F(p, x) = F(p_0, x_0)$ holds if and only if $\psi(p) = x$. -/
theorem eventually_eq_implicitSolution_iff
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    ∀ᶠ q : P × X in nhds (p₀, x₀),
      F q = F (p₀, x₀) ↔ implicitSolution hF hJ q.1 = q.2 :=
  hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hJ

/-- Strict Fréchet differentiability of `Analysis.implicitSolution` at $p_0$ with sensitivity
operator $-(F' \circ \mathrm{inr}_{P, X})^{-1} \circ (F' \circ \mathrm{inl}_{P, X})$. -/
theorem hasStrictFDerivAt_implicitSolution
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    HasStrictFDerivAt (implicitSolution hF hJ)
      (-(F' ∘L ContinuousLinearMap.inr ℝ P X).inverse ∘L
        (F' ∘L ContinuousLinearMap.inl ℝ P X)) p₀ :=
  hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hJ

/-- Implicit sensitivity formula for the Fréchet derivative of `Analysis.implicitSolution` at
$p_0$. -/
theorem fderiv_implicitSolution_eq
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    fderiv ℝ (implicitSolution hF hJ) p₀ =
      -(F' ∘L ContinuousLinearMap.inr ℝ P X).inverse ∘L
        (F' ∘L ContinuousLinearMap.inl ℝ P X) :=
  (hasStrictFDerivAt_implicitSolution hF hJ).hasFDerivAt.fderiv

/-- Preservation of $C^n$ regularity ($n \ge 1$) for `Analysis.implicitSolution` at $p_0$. -/
theorem contDiffAt_implicitSolution
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X} {n : WithTop ℕ∞}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible)
    (hC : ContDiffAt ℝ n F (p₀, x₀)) (hn : 1 ≤ n) :
    ContDiffAt ℝ n (implicitSolution hF hJ) p₀ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hfderiv : fderiv ℝ F (p₀, x₀) = F' := hF.hasFDerivAt.fderiv
  have hJ' : (fderiv ℝ F (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible := by
    rw [hfderiv]
    exact hJ
  let ψ : P → X := hC.implicitFunction hn0 hJ'
  have hψ_tendsto : Tendsto (fun p ↦ (p, ψ p)) (nhds p₀) (nhds (p₀, x₀)) := by
    have htend := (hC.hasStrictFDerivAt_fderiv hn0).tendsto_implicitFunctionOfProdDomain hJ'
    rw [← hC.implicitFunction_def hn0 hJ'] at htend
    exact tendsto_id.prodMk_nhds htend
  have heq : implicitSolution hF hJ =ᶠ[nhds p₀] ψ := by
    have hiff : ∀ᶠ p in nhds p₀, F (p, ψ p) = F (p₀, x₀) ↔ implicitSolution hF hJ p = ψ p :=
      hψ_tendsto.eventually (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hJ)
    filter_upwards [hiff, hC.eventually_apply_implicitFunction hn0 hJ'] with p hp_iff hp_eq
    exact hp_iff.mp hp_eq
  exact (hC.contDiffAt_implicitFunction hn0 hJ').congr_of_eventuallyEq heq

/-- First-order Taylor approximation remainder estimate for `Analysis.implicitSolution` around
$p_0$. -/
theorem implicitSolution_firstOrder_isLittleO
    {F : P × X → Y} {F' : P × X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJ : (F' ∘L ContinuousLinearMap.inr ℝ P X).IsInvertible) :
    (fun p ↦ implicitSolution hF hJ p -
      (x₀ + fderiv ℝ (implicitSolution hF hJ) p₀ (p - p₀))) =o[nhds p₀]
      (fun p ↦ p - p₀) := by
  have hderiv :
      HasFDerivAt (implicitSolution hF hJ) (fderiv ℝ (implicitSolution hF hJ) p₀) p₀ := by
    rw [fderiv_implicitSolution_eq hF hJ]
    exact (hasStrictFDerivAt_implicitSolution hF hJ).hasFDerivAt
  simpa only [implicitSolution_apply_self hF hJ, sub_add_eq_sub_sub] using hderiv.isLittleO

end BanachImplicitSensitivity

/-! ### 2. Finite-Dimensional Coordinate Jacobian Formula -/

section CoordinateJacobianSensitivity

private lemma toLin'_stateJacobian_eq
    {π σ : Type*} [Fintype σ] [DecidableEq σ]
    (F' : (π → ℝ) × (σ → ℝ) →L[ℝ] (σ → ℝ)) :
    Matrix.toLin' (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i) =
      ((F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) := by
  rw [← Matrix.toLin'_toMatrix'
    ((F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ))]
  rfl

private lemma inr_comp_toLin'_inv_eq_id
    {π σ : Type*} [Fintype σ] [DecidableEq σ]
    {F' : (π → ℝ) × (σ → ℝ) →L[ℝ] (σ → ℝ)}
    (hJx : IsUnit (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i).det) :
    (F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)) ∘L
      (Matrix.toLin' (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i)⁻¹).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (σ → ℝ) := by
  let Jx : Matrix σ σ ℝ := Matrix.of fun i j ↦ F' (0, Pi.single j 1) i
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap']
  change (((F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ))
    (Matrix.toLin' Jx⁻¹ v)) i = v i
  rw [← toLin'_stateJacobian_eq F', ← Matrix.toLin'_mul_apply,
    Matrix.mul_nonsing_inv Jx hJx, Matrix.toLin'_one, LinearMap.id_apply]

private lemma toLin'_inv_comp_inr_eq_id
    {π σ : Type*} [Fintype σ] [DecidableEq σ]
    {F' : (π → ℝ) × (σ → ℝ) →L[ℝ] (σ → ℝ)}
    (hJx : IsUnit (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i).det) :
    (Matrix.toLin' (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i)⁻¹).toContinuousLinearMap ∘L
      (F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)) =
      ContinuousLinearMap.id ℝ (σ → ℝ) := by
  let Jx : Matrix σ σ ℝ := Matrix.of fun i j ↦ F' (0, Pi.single j 1) i
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap']
  change (Matrix.toLin' Jx⁻¹
    (((F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) v)) i = v i
  rw [← toLin'_stateJacobian_eq F', ← Matrix.toLin'_mul_apply,
    Matrix.nonsing_inv_mul Jx hJx, Matrix.toLin'_one, LinearMap.id_apply]

/-- Invertibility of the state partial derivative $F' \circ \mathrm{inr}$ in finite-dimensional
coordinates when the state Jacobian matrix has unit determinant. -/
theorem isInvertible_inr_of_isUnit_det
    {π σ : Type*} [Fintype σ] [DecidableEq σ]
    {F' : (π → ℝ) × (σ → ℝ) →L[ℝ] (σ → ℝ)}
    (hJx : IsUnit (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i).det) :
    (F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (inr_comp_toLin'_inv_eq_id hJx) (toLin'_inv_comp_inr_eq_id hJx)

private lemma inverse_inr_eq_toContinuousLinearMap
    {π σ : Type*} [Fintype σ] [DecidableEq σ]
    {F' : (π → ℝ) × (σ → ℝ) →L[ℝ] (σ → ℝ)}
    (hJx : IsUnit (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i).det) :
    (F' ∘L ContinuousLinearMap.inr ℝ (π → ℝ) (σ → ℝ)).inverse =
      (Matrix.toLin' (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i)⁻¹).toContinuousLinearMap :=
  ContinuousLinearMap.inverse_eq
    (inr_comp_toLin'_inv_eq_id hJx) (toLin'_inv_comp_inr_eq_id hJx)

/-- Coordinate Jacobian matrix identity $D\psi(p_0) = -J_X^{-1} J_P$ for the implicit solution map
in finite-dimensional Euclidean coordinates. -/
theorem fderiv_implicitSolution_coord_eq
    {π σ : Type*} [Fintype π] [Fintype σ] [DecidableEq π] [DecidableEq σ]
    {F : (π → ℝ) × (σ → ℝ) → (σ → ℝ)}
    {F' : (π → ℝ) × (σ → ℝ) →L[ℝ] (σ → ℝ)}
    {p₀ : π → ℝ} {x₀ : σ → ℝ}
    (hF : HasStrictFDerivAt F F' (p₀, x₀))
    (hJx : IsUnit (Matrix.of fun i j : σ ↦ F' (0, Pi.single j 1) i).det)
    (i : σ) (k : π) :
    fderiv ℝ (implicitSolution hF (isInvertible_inr_of_isUnit_det hJx)) p₀
      (Pi.single k 1) i =
      (-((Matrix.of fun r c : σ ↦ F' (0, Pi.single c 1) r)⁻¹ *
        (Matrix.of fun (r : σ) (c : π) ↦ F' (Pi.single c 1, 0) r))) i k := by
  rw [fderiv_implicitSolution_eq hF (isInvertible_inr_of_isUnit_det hJx),
    inverse_inr_eq_toContinuousLinearMap hJx]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    Pi.neg_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]

end CoordinateJacobianSensitivity

/-! ### 3. Midpoint Taylor Linearization Remainder Bounds -/

section MidpointTaylorError

private lemma abs_integral_abs_sub_eq (m t : ℝ) :
    |(∫ y in m..t, |t - y|)| = |t - m| ^ 2 / 2 := by
  rcases le_total m t with hmt | htm
  · have hcongr : ∫ y in m..t, |t - y| = ∫ y in m..t, (t - y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hmt] at hy
      exact abs_of_nonneg (sub_nonneg.mpr hy.2)
    have hid_int : IntervalIntegrable (fun y : ℝ ↦ y) MeasureTheory.volume m t :=
      continuous_id.intervalIntegrable m t
    have hid : ∫ y in m..t, y = (t ^ 2 - m ^ 2) / 2 := integral_id
    have hint : ∫ y in m..t, (t - y) = (t - m) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid_int,
        intervalIntegral.integral_const, smul_eq_mul, hid]
      ring
    rw [hcongr, hint, abs_of_nonneg (by positivity), sq_abs]
  · have hcongr : ∫ y in t..m, |t - y| = ∫ y in t..m, (y - t) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le htm] at hy
      exact (abs_of_nonpos (sub_nonpos.mpr hy.1)).trans (neg_sub t y)
    have hid_int : IntervalIntegrable (fun y : ℝ ↦ y) MeasureTheory.volume t m :=
      continuous_id.intervalIntegrable t m
    have hid : ∫ y in t..m, y = (m ^ 2 - t ^ 2) / 2 := integral_id
    have hint : ∫ y in t..m, (y - t) = (m - t) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub hid_int intervalIntegrable_const,
        hid, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_symm t m, hcongr, hint, abs_neg,
      abs_of_nonneg (by positivity), ← sq_abs, abs_sub_comm]

/-- Second-order midpoint Taylor remainder bound on a closed interval $[a, b]$:
for any $C^2$ curve $\phi : \mathbb{R} \to E$ on $[a, b]$ with $\lVert \phi''(t) \rVert \le M$,
$\lVert \phi(t) - (\phi(m) + (t - m)\phi'(m)) \rVert \le \frac{M}{2}|t - m|^2$ for all
$t \in [a, b]$, where $m = (a + b)/2$. -/
theorem norm_sub_midpoint_taylor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDeriv 2 φ t‖ ≤ M) :
    ∀ t ∈ Set.Icc a b,
      ‖φ t - (φ ((a + b) / 2) + (t - (a + b) / 2) • deriv φ ((a + b) / 2))‖ ≤
        (M / 2) * |t - (a + b) / 2| ^ 2 := by
  intro t ht
  set m : ℝ := (a + b) / 2
  have hm_eq : m = (a + b) / 2 := rfl
  have hm_Icc : m ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM m hm_Icc)
  rcases eq_or_ne t m with rfl | htm
  · simp
  have hab_lt : a < b := lt_of_le_of_ne hab (fun h ↦ htm (by subst h; linarith [ht.1, ht.2]))
  have hm_Ioo : m ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hs_sub : Set.uIcc m t ⊆ Set.Icc a b := Set.uIcc_subset_Icc hm_Icc ht
  have hφ_uIcc : ContDiffOn ℝ (1 + 1 : ℕ) φ (Set.uIcc m t) := hφ.mono hs_sub
  have htay := taylor_integral_remainder (f := φ) (x := t) (x₀ := m) (n := 1) hφ_uIcc
  have hφ_at_m : ContDiffAt ℝ 2 φ m := hφ.contDiffAt (Icc_mem_nhds hm_Ioo.1 hm_Ioo.2)
  have hdiff_m : DifferentiableAt ℝ φ m := hφ_at_m.differentiableAt (by decide)
  have hu_m : UniqueDiffWithinAt ℝ (Set.uIcc m t) m :=
    uniqueDiffOn_uIcc htm.symm m Set.left_mem_uIcc
  have hderiv_eq : derivWithin φ (Set.uIcc m t) m = deriv φ m :=
    hdiff_m.hasDerivAt.hasDerivWithinAt.derivWithin hu_m
  have htay_eval : taylorWithinEval φ 1 (Set.uIcc m t) m t = φ m + (t - m) • deriv φ m := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hderiv_eq]
  rw [htay_eval] at htay
  rw [htay]
  have hae : ∀ᵐ y ∂MeasureTheory.volume.restrict (Set.uIoc m t),
      ‖((t - y) ^ 1 / (Nat.factorial 1 : ℝ)) • iteratedDerivWithin 2 φ (Set.uIcc m t) y‖ ≤
        |t - y| * M := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [MeasureTheory.volume.ae_ne m, MeasureTheory.volume.ae_ne t]
      with y hym hyt hy_uIoc
    have hy_lt : y < max m t := by
      refine lt_of_le_of_ne hy_uIoc.2 ?_
      rcases max_choice m t with hmax | hmax <;> rw [hmax] <;> assumption
    have hy_uIoo : y ∈ Set.uIoo m t := ⟨hy_uIoc.1, hy_lt⟩
    have hy_Ioo : y ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt (le_min hm_Ioo.1.le ht.1) hy_uIoo.1,
       lt_of_lt_of_le hy_uIoo.2 (max_le hm_Ioo.2.le ht.2)⟩
    have hφ_at_y : ContDiffAt ℝ 2 φ y := hφ.contDiffAt (Icc_mem_nhds hy_Ioo.1 hy_Ioo.2)
    have hid : iteratedDerivWithin 2 φ (Set.uIcc m t) y = iteratedDeriv 2 φ y :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc htm.symm) hφ_at_y
        (Set.Ioo_subset_Icc_self hy_uIoo)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, hid, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM y (Set.Ioo_subset_Icc_self hy_Ioo)) (abs_nonneg _)
  have hg_int : IntervalIntegrable (fun y ↦ |t - y| * M) MeasureTheory.volume m t :=
    (by fun_prop : Continuous fun y : ℝ ↦ |t - y| * M).intervalIntegrable m t
  calc ‖∫ y in m..t,
          ((t - y) ^ 1 / (Nat.factorial 1 : ℝ)) • iteratedDerivWithin 2 φ (Set.uIcc m t) y‖
      ≤ |(∫ y in m..t, |t - y| * M)| :=
        intervalIntegral.norm_integral_le_abs_of_norm_le hae hg_int
    _ = |(∫ y in m..t, |t - y|)| * |M| := by
        rw [intervalIntegral.integral_mul_const, abs_mul]
    _ = (M / 2) * |t - m| ^ 2 := by
        rw [abs_integral_abs_sub_eq, abs_of_nonneg hM_nonneg]
        ring

/-- Eighth-diameter midpoint Taylor remainder bound on $[a, b]$:
for any $C^2$ curve $\phi : \mathbb{R} \to E$ on $[a, b]$ with $\lVert \phi''(t) \rVert \le M$,
$\lVert \phi(t) - (\phi(m) + (t - m)\phi'(m)) \rVert \le \frac{M}{8}(b - a)^2$ for all
$t \in [a, b]$, where $m = (a + b)/2$. -/
theorem norm_sub_midpoint_taylor_le_eighth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDeriv 2 φ t‖ ≤ M) :
    ∀ t ∈ Set.Icc a b,
      ‖φ t - (φ ((a + b) / 2) + (t - (a + b) / 2) • deriv φ ((a + b) / 2))‖ ≤
        (M / 8) * (b - a) ^ 2 := by
  intro t ht
  set m : ℝ := (a + b) / 2
  have hm_eq : m = (a + b) / 2 := rfl
  have hm_Icc : m ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM m hm_Icc)
  have habs_le : |t - m| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsq_le : |t - m| ^ 2 ≤ ((b - a) / 2) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (t - m)]) habs_le
  calc ‖φ t - (φ m + (t - m) • deriv φ m)‖
      ≤ (M / 2) * |t - m| ^ 2 := norm_sub_midpoint_taylor_le hab hφ hM t ht
    _ ≤ (M / 2) * ((b - a) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (M / 8) * (b - a) ^ 2 := by ring

/-- Global-$C^2$ specialization of `Analysis.norm_sub_midpoint_taylor_le`. -/
theorem norm_sub_midpoint_taylor_le_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hφ : ContDiff ℝ 2 φ)
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDeriv 2 φ t‖ ≤ M) :
    ∀ t ∈ Set.Icc a b,
      ‖φ t - (φ ((a + b) / 2) + (t - (a + b) / 2) • deriv φ ((a + b) / 2))‖ ≤
        (M / 2) * |t - (a + b) / 2| ^ 2 :=
  norm_sub_midpoint_taylor_le hab hφ.contDiffOn hM

/-- Global-$C^2$ specialization of `Analysis.norm_sub_midpoint_taylor_le_eighth`. -/
theorem norm_sub_midpoint_taylor_le_eighth_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hφ : ContDiff ℝ 2 φ)
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDeriv 2 φ t‖ ≤ M) :
    ∀ t ∈ Set.Icc a b,
      ‖φ t - (φ ((a + b) / 2) + (t - (a + b) / 2) • deriv φ ((a + b) / 2))‖ ≤
        (M / 8) * (b - a) ^ 2 :=
  norm_sub_midpoint_taylor_le_eighth hab hφ.contDiffOn hM

end MidpointTaylorError

/-! ### 4. Concrete Non-Trivial Witnesses -/

section Witnesses

private def sqrtImplicitF (q : ℝ × ℝ) : ℝ := q.1 - q.2 ^ 2

private lemma hasStrictFDerivAt_sqrtImplicitF :
    HasStrictFDerivAt sqrtImplicitF
      (ContinuousLinearMap.fst ℝ ℝ ℝ - (4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (4, 2) := by
  have hsnd :
      HasStrictFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (4, 2) :=
    hasStrictFDerivAt_snd
  have hsq : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
      ((4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (4, 2) := by
    have h := hsnd.pow 2
    rwa [show ((2 : ℕ) • (2 : ℝ) ^ (2 - 1) : ℝ) = 4 by norm_num] at h
  exact (hasStrictFDerivAt_fst (𝕜 := ℝ)).sub hsq

private lemma isInvertible_inr_sqrtImplicitF :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ - (4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (-1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext; simp
  · ext; simp; ring

/-- Nonlinear implicit square-root witness around $(p_0, x_0) = (4, 2)$ for $F(p, x) = p - x^2$,
exhibiting a smooth local solution $\psi$ with $\psi(4) = 2$, $p - \psi(p)^2 = 0$ near $4$, and
$\psi'(4) = 1/4$. -/
theorem sqrtImplicit_witness :
    ∃ ψ : ℝ → ℝ, ψ 4 = 2 ∧
      (∀ᶠ p in nhds (4 : ℝ), p - ψ p ^ 2 = 0) ∧
      fderiv ℝ ψ 4 1 = 1 / 4 := by
  refine ⟨implicitSolution hasStrictFDerivAt_sqrtImplicitF isInvertible_inr_sqrtImplicitF,
    implicitSolution_apply_self hasStrictFDerivAt_sqrtImplicitF isInvertible_inr_sqrtImplicitF,
    ?_, ?_⟩
  · have hev :=
      eventually_implicitSolution_eq hasStrictFDerivAt_sqrtImplicitF isInvertible_inr_sqrtImplicitF
    simp only [sqrtImplicitF] at hev
    norm_num at hev
    exact hev
  · have hinv :
        ((ContinuousLinearMap.fst ℝ ℝ ℝ - (4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
          ContinuousLinearMap.inr ℝ ℝ ℝ).inverse =
          (-1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.inverse_eq (by ext; simp) (by ext; simp; ring)
    rw [fderiv_implicitSolution_eq hasStrictFDerivAt_sqrtImplicitF isInvertible_inr_sqrtImplicitF,
      hinv]
    simp
    norm_num

private def linearSystemF (q : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![q.2 0 + q.2 1 - q.1 0, q.2 0 - q.2 1]

private def linearSystemCLM : (Fin 1 → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  { toFun := linearSystemF
    map_add' := fun a b ↦ by
      ext i
      fin_cases i <;> simp [linearSystemF] <;> ring
    map_smul' := fun c a ↦ by
      ext i
      fin_cases i <;> simp [linearSystemF] <;> ring
    cont := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · change Continuous fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ q.2 0 + q.2 1 - q.1 0
        fun_prop
      · change Continuous fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ q.2 0 - q.2 1
        fun_prop }

private lemma isUnit_det_stateJacobian_linearSystemF :
    IsUnit (Matrix.of fun i j : Fin 2 ↦ linearSystemCLM (0, Pi.single j 1) i).det := by
  have hdet :
      (Matrix.of fun i j : Fin 2 ↦ linearSystemCLM (0, Pi.single j 1) i).det = -2 := by
    rw [Matrix.det_fin_two]
    simp [linearSystemCLM, linearSystemF]
    norm_num
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Coordinate sensitivity witness on a $2 \times 2$ state system with determinant $-2$, verifying
`Analysis.fderiv_implicitSolution_coord_eq` evaluates to $(1/2, 1/2)$. -/
theorem linearSystem_coord_witness :
    ∃ ψ : (Fin 1 → ℝ) → (Fin 2 → ℝ),
      ψ (fun _ ↦ 2) = (fun _ ↦ 1) ∧
      ∀ i : Fin 2, fderiv ℝ ψ (fun _ ↦ 2) (Pi.single 0 1) i = 1 / 2 := by
  have hF : HasStrictFDerivAt linearSystemF linearSystemCLM (fun _ ↦ 2, fun _ ↦ 1) :=
    linearSystemCLM.hasStrictFDerivAt
  refine ⟨implicitSolution hF (isInvertible_inr_of_isUnit_det
      isUnit_det_stateJacobian_linearSystemF),
    implicitSolution_apply_self hF _, fun i ↦ ?_⟩
  rw [fderiv_implicitSolution_coord_eq hF isUnit_det_stateJacobian_linearSystemF i 0]
  let Jx : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c : Fin 2 ↦ linearSystemCLM (0, Pi.single c 1) r
  let Jp : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (r : Fin 2) (c : Fin 1) ↦ linearSystemCLM (Pi.single c 1, 0) r
  have hJx_eq : Jx = Matrix.of ![![1, 1], ![1, -1]] := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Jx, linearSystemCLM, linearSystemF]
  have hJp_eq : Jp = Matrix.of ![![-1], ![0]] := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Jp, linearSystemCLM, linearSystemF]
  have hJx_inv : Jx⁻¹ = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]] := by
    rw [hJx_eq, Matrix.inv_eq_right_inv]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply] <;> norm_num
  change (-(Jx⁻¹ * Jp)) i 0 = 1 / 2
  rw [hJx_inv, hJp_eq]
  fin_cases i <;> simp

private lemma iteratedDeriv_two_sq (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t = 2 := by
  have hd1 : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by
    ext s
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  simp

/-- Midpoint Taylor quadratic error bound $|t^2 - (1 + 2(t - 1))| \le |t - 1|^2$ on $[0, 2]$. -/
theorem sq_midpoint_taylor_bound :
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      |t ^ 2 - (1 + (t - 1) * 2)| ≤ |t - 1| ^ 2 := by
  have hφ : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Set.Icc (0 : ℝ) 2) := by fun_prop
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 2, ‖iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t‖ ≤ 2 := by
    intro t _
    rw [iteratedDeriv_two_sq]
    norm_num
  have hbound := norm_sub_midpoint_taylor_le (by norm_num : (0 : ℝ) ≤ 2) hφ hM
  have hd_one : deriv (fun s : ℝ ↦ s ^ 2) 1 = 2 := by simp
  intro t ht
  have ht' := hbound t ht
  have hm_eq : ((0 : ℝ) + 2) / 2 = 1 := by norm_num
  rw [hm_eq, hd_one, smul_eq_mul, Real.norm_eq_abs] at ht'
  norm_num at ht' ⊢
  exact ht'

/-- Midpoint Taylor eighth-diameter bound $|t^2 - (1 + 2(t - 1))| \le 1$ on $[0, 2]$. -/
theorem sq_midpoint_taylor_eighth_bound :
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      |t ^ 2 - (1 + (t - 1) * 2)| ≤ 1 := by
  have hφ : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Set.Icc (0 : ℝ) 2) := by fun_prop
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 2, ‖iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t‖ ≤ 2 := by
    intro t _
    rw [iteratedDeriv_two_sq]
    norm_num
  have hbound := norm_sub_midpoint_taylor_le_eighth (by norm_num : (0 : ℝ) ≤ 2) hφ hM
  have hd_one : deriv (fun s : ℝ ↦ s ^ 2) 1 = 2 := by simp
  intro t ht
  have ht' := hbound t ht
  have hm_eq : ((0 : ℝ) + 2) / 2 = 1 := by norm_num
  rw [hm_eq, hd_one, smul_eq_mul, Real.norm_eq_abs] at ht'
  norm_num at ht' ⊢
  exact ht'

end Witnesses

end Analysis
