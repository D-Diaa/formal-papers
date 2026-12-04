/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Generalized Poincaré Inequalities, Partial-Boundary Trace Coercivity, and Simplicial Trace Bounds

In Lean with standard axioms, this module develops generalized Poincaré inequalities on Sobolev
Hilbert spaces `W^{1,2}(Ω)` and discrete $H^1$-scaled polynomial trace estimates on shape-regular
simplices:

1. **Peetre--Tartar Generalized Poincaré Inequality for Continuous Linear Functionals**:
   on a preconnected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), any continuous linear functional
   `ℓ : StrongDual ℝ (W1p volume Ω 2)` satisfying `ℓ (constW1p hfin 1) ≠ 0` yields linear and
   squared Poincaré bounds `‖u‖ ≤ C * (‖W1p.gradient u‖ + |ℓ u|)` and
   `‖u‖² ≤ C * (‖W1p.gradient u‖² + (ℓ u)²)`, as well as coercivity of the rank-one augmented
   Dirichlet form `dirichletEnergyForm Ω + ℓ.smulRight ℓ`.
2. **Partial-Boundary Trace Poincaré Inequality & Scaled Boundary Trace Form**:
   bounds `|boundaryIntegralL hd hΩ Γ u|` by `√(σ_∂(Γ)) * ‖partialBoundaryTraceL hd hΩ Γ u‖` via
   Hilbertian Cauchy--Schwarz, deduces linear and squared partial-boundary trace Poincaré estimates
   with arbitrary nonzero weight `c ≠ 0` whenever `0 < σ_∂(Γ)`, and establishes coercivity of the
   Robin-type `scaledBoundaryTraceForm`.
3. **Simplicial Polynomial Element Trace Inequality ($H^1$-Scaled Form)**:
   derives the scale-invariant $H^1$-scaled trace estimate on arbitrary boundary subsets
   `S ⊆ frontier T.closedInterior` and on the full simplex boundary `frontier T.closedInterior`
   for degree-`≤ k` polynomials on shape-regular `d`-simplices (`[NeZero d]`).
4. **Non-Vacuity Witnesses & Discontinuous Functional Sharpness Counterexample**:
   verifies positivity of the 1D Hausdorff surface measure of the open upper semicircle on the 2D
   unit disk by reflection symmetry, instantiates partial-boundary trace Poincaré and simplicial
   $H^1$ trace bounds on concrete domains, and constructs an explicit discontinuous `ℝ`-linear
   functional `f : W1p volume Ω 2 →ₗ[ℝ] ℝ` with `f (constW1p hfin 1) = 1 ≠ 0` for which the
   generalized Poincaré inequality fails.

## Main declarations

* `Sobolev.eq_zero_of_gradient_eq_zero_of_continuousLinearMap_const_ne_zero`,
  `Sobolev.exists_norm_w1p_le_grad_add_abs_of_isCompactOperator`,
  `Sobolev.exists_norm_sq_w1p_le_grad_sq_add_sq_of_isCompactOperator`,
  `Sobolev.exists_norm_w1p_le_grad_add_mul_trace_of_isCompactOperator`,
  `Sobolev.exists_norm_w1p_le_grad_add_abs_continuousLinearMap`,
  `Sobolev.exists_norm_sq_w1p_le_grad_sq_add_sq_continuousLinearMap`,
  `Sobolev.functionalAugmentedEnergyForm`,
  `Sobolev.isCoercive_functionalAugmentedEnergyForm`.
* `Sobolev.abs_boundaryIntegralL_le_sqrt_measure_mul_partialBoundaryTrace`,
  `Sobolev.exists_norm_w1p_le_grad_add_mul_partialBoundaryTrace`,
  `Sobolev.exists_norm_w1p_le_grad_add_partialBoundaryTrace`,
  `Sobolev.exists_norm_sq_w1p_le_grad_sq_add_partialBoundaryTrace_sq`,
  `Sobolev.partialBoundaryTraceEnergyForm`,
  `Sobolev.scaledBoundaryTraceForm`, `Sobolev.scaledBoundaryTraceForm_apply`,
  `Sobolev.scaledBoundaryTraceForm_symm`, `Sobolev.scaledBoundaryTraceForm_self`,
  `Sobolev.isCoercive_scaledBoundaryTraceForm`.
* `Sobolev.simplex_poly_trace_sq_le_inv_diam_add_diam_grad`,
  `Sobolev.simplex_poly_frontier_trace_sq_le`.
* `Sobolev.surfaceMeasure_upperSemicircle_unitBall_pos`,
  `Sobolev.exists_norm_w1p_le_grad_add_partialBoundaryTrace_unitBall_upper`,
  `Sobolev.refTriangle2D_poly_frontier_trace_sq_le`,
  `Sobolev.not_exists_generalized_poincare_without_continuity`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace Sobolev

/-! ### Section 1: Peetre--Tartar Generalized Poincaré Inequality for Continuous Functionals -/

section PeetreTartarFunctional

/-- On a preconnected finite-measure open set `Ω ⊆ ℝ^d`, if a continuous linear functional
`ℓ : StrongDual ℝ (W1p volume Ω 2)` does not vanish on `constW1p hfin 1`, then any
`u ∈ W^{1,2}(Ω)` satisfying `W1p.gradient u = 0` and `ℓ u = 0` vanishes identically. -/
theorem eq_zero_of_gradient_eq_zero_of_continuousLinearMap_const_ne_zero
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (hℓ : ℓ (constW1p hfin 1) ≠ 0)
    {u : W1p volume Ω 2} (hgrad : W1p.gradient u = 0) (hu : ℓ u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have hu_eq : u = c • constW1p hfin 1 := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [hc, W1p.value_smul_ae c (constW1p hfin 1), value_constW1p_ae hfin 1]
      with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, mul_one]
  have hmul : c * ℓ (constW1p hfin 1) = 0 := by
    simpa only [hu_eq, map_smul, smul_eq_mul] using hu
  have hc0 : c = 0 := (mul_eq_zero.mp hmul).resolve_right hℓ
  rw [hu_eq, hc0, zero_smul]

/-- **Compact-embedding Peetre--Tartar generalized Poincaré inequality (norm form)**: on a
preconnected finite-measure open set `Ω ⊆ ℝ^d` for which `W1p.valueL` is a compact operator
into `L²(Ω)`, any `ℓ : StrongDual ℝ (W1p volume Ω 2)` with `ℓ (constW1p hfin 1) ≠ 0` admits
`C > 0` such that `‖u‖ ≤ C * (‖W1p.gradient u‖ + |ℓ u|)` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_w1p_le_grad_add_abs_of_isCompactOperator
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (hℓ : ℓ (constW1p hfin 1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + |ℓ u|) := by
  let T : W1p volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × ℝ :=
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).prod ℓ
  have hbound : ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ (1 : ℝ) * ‖T u‖ + ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
    have hgrad : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply] using
        norm_fst_le (W1p.gradient u, ℓ u)
    rw [one_mul, W1p.valueL_apply]
    linarith [W1p.norm_le_norm_value_add_norm_gradient u]
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω 2)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have hgrad : W1p.gradient u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.fst_zero] using
        congrArg Prod.fst hu
    have hlu : ℓ u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, Prod.snd_zero] using congrArg Prod.snd hu
    exact eq_zero_of_gradient_eq_zero_of_continuousLinearMap_const_ne_zero hconn ℓ hℓ hgrad hlu
  obtain ⟨c, hc, hce⟩ := T.exists_pos_mul_norm_le_of_compact_estimate (C := 1) hK hbound
    isClosed_univ hdisj
  refine ⟨c⁻¹, inv_pos.mpr hc, fun u ↦ ?_⟩
  rw [le_inv_mul_iff₀ hc]
  have hTu : ‖T u‖ ≤ ‖W1p.gradient u‖ + |ℓ u| := by
    rw [show T u = (W1p.gradient u, ℓ u) by
      simp only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply], Prod.norm_def,
      Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (hce u Submodule.mem_top).trans hTu

/-- **Compact-embedding Peetre--Tartar generalized Poincaré inequality (squared form)**: on a
preconnected finite-measure open set `Ω ⊆ ℝ^d` with `IsCompactOperator W1p.valueL`, any
`ℓ : StrongDual ℝ (W1p volume Ω 2)` with `ℓ (constW1p hfin 1) ≠ 0` admits `C > 0` such that
`‖u‖² ≤ C * (‖W1p.gradient u‖² + (ℓ u)²)` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_sq_w1p_le_grad_sq_add_sq_of_isCompactOperator
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (hℓ : ℓ (constW1p hfin 1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ^ 2 ≤ C * (‖W1p.gradient u‖ ^ 2 + (ℓ u) ^ 2) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_norm_w1p_le_grad_add_abs_of_isCompactOperator hK hconn ℓ hℓ
  refine ⟨2 * C₀ ^ 2, by positivity, fun u ↦ ?_⟩
  have h1 : ‖u‖ ^ 2 ≤ (C₀ * (‖W1p.gradient u‖ + |ℓ u|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) (hle u) 2
  have h2 : (‖W1p.gradient u‖ + |ℓ u|) ^ 2 ≤ 2 * (‖W1p.gradient u‖ ^ 2 + (ℓ u) ^ 2) := by
    nlinarith [sq_nonneg (‖W1p.gradient u‖ - |ℓ u|), sq_abs (ℓ u)]
  calc ‖u‖ ^ 2
      ≤ C₀ ^ 2 * (‖W1p.gradient u‖ + |ℓ u|) ^ 2 := by simpa only [mul_pow] using h1
    _ ≤ C₀ ^ 2 * (2 * (‖W1p.gradient u‖ ^ 2 + (ℓ u) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg C₀)
    _ = 2 * C₀ ^ 2 * (‖W1p.gradient u‖ ^ 2 + (ℓ u) ^ 2) := by ring

/-- **Abstract trace-operator Poincaré inequality**: on a preconnected finite-measure open set
`Ω ⊆ ℝ^d` with `IsCompactOperator W1p.valueL`, if `T_Γ : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 μ_Γ` maps
into a finite measure space `(X, μ_Γ)` of strictly positive total measure `0 < μ_Γ univ` and sends
`constW1p hfin 1` a.e. to `1`, then for every `c ≠ 0` there exists `C > 0` such that
`‖u‖ ≤ C * (‖W1p.gradient u‖ + |c| * ‖T_Γ u‖)` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_w1p_le_grad_add_mul_trace_of_isCompactOperator
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    {X : Type*} [MeasurableSpace X] {μ_Γ : Measure X} [IsFiniteMeasure μ_Γ]
    (hμ_pos : 0 < μ_Γ univ) (T_Γ : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 μ_Γ)
    (hT_const : (T_Γ (constW1p hfin 1) : X → ℝ) =ᵐ[μ_Γ] fun _ ↦ (1 : ℝ))
    {c : ℝ} (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + |c| * ‖T_Γ u‖) := by
  let oneLp : Lp ℝ 2 μ_Γ := Lp.const 2 μ_Γ (1 : ℝ)
  let ℓ : StrongDual ℝ (W1p volume Ω 2) := (innerSL ℝ oneLp).comp T_Γ
  have hm_pos : 0 < (μ_Γ univ).toReal := ENNReal.toReal_pos hμ_pos.ne' (measure_lt_top μ_Γ univ).ne
  have hℓ_const : ℓ (constW1p hfin 1) ≠ 0 := by
    change ⟪oneLp, T_Γ (constW1p hfin 1)⟫_ℝ ≠ 0
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪oneLp x, T_Γ (constW1p hfin 1) x⟫_ℝ) =ᵐ[μ_Γ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ_Γ (1 : ℝ), hT_const] with x hx1 hx2
      rw [hx1, hx2, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact hm_pos.ne'
  obtain ⟨C₀, hC₀, hle⟩ := exists_norm_w1p_le_grad_add_abs_of_isCompactOperator hK hconn ℓ hℓ_const
  let M : ℝ := max 1 (‖oneLp‖ * |c|⁻¹)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C₀ * M, mul_pos hC₀ hM_pos, fun u ↦ ?_⟩
  have hlu : |ℓ u| ≤ M * (|c| * ‖T_Γ u‖) := by
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hcs : |ℓ u| ≤ ‖oneLp‖ * ‖T_Γ u‖ := abs_real_inner_le_norm oneLp (T_Γ u)
    have hrew : ‖oneLp‖ * ‖T_Γ u‖ = (‖oneLp‖ * |c|⁻¹) * (|c| * ‖T_Γ u‖) := by
      field_simp [hc_pos.ne']
    exact (hrew ▸ hcs).trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (mul_nonneg (abs_nonneg c) (norm_nonneg _)))
  have h1 : ‖W1p.gradient u‖ ≤ M * ‖W1p.gradient u‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _)
  calc ‖u‖
      ≤ C₀ * (‖W1p.gradient u‖ + |ℓ u|) := hle u
    _ ≤ C₀ * (M * ‖W1p.gradient u‖ + M * (|c| * ‖T_Γ u‖)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    _ = C₀ * M * (‖W1p.gradient u‖ + |c| * ‖T_Γ u‖) := by ring

/-- **Peetre--Tartar generalized Poincaré inequality (norm form)**: on a preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), for any `ℓ : StrongDual ℝ (W1p volume Ω 2)` with
`ℓ (constW1p hfin 1) ≠ 0`, there exists `C > 0` such that
`‖u‖ ≤ C * (‖W1p.gradient u‖ + |ℓ u|)` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_w1p_le_grad_add_abs_continuousLinearMap
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (hℓ : ℓ (constW1p hfin 1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + |ℓ u|) :=
  exists_norm_w1p_le_grad_add_abs_of_isCompactOperator
    (isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ) hconn ℓ hℓ

/-- **Peetre--Tartar generalized Poincaré inequality (squared form)**: on a preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), for any `ℓ : StrongDual ℝ (W1p volume Ω 2)` with
`ℓ (constW1p hfin 1) ≠ 0`, there exists `C > 0` such that
`‖u‖² ≤ C * (‖W1p.gradient u‖² + (ℓ u)²)` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_sq_w1p_le_grad_sq_add_sq_continuousLinearMap
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (hℓ : ℓ (constW1p hfin 1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ^ 2 ≤ C * (‖W1p.gradient u‖ ^ 2 + (ℓ u) ^ 2) :=
  exists_norm_sq_w1p_le_grad_sq_add_sq_of_isCompactOperator
    (isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ) hconn ℓ hℓ

/-- Rank-one functional-augmented Dirichlet energy form
`a_ℓ(u, v) = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ℓ u * ℓ v` on `W^{1,2}(Ω)`. -/
def functionalAugmentedEnergyForm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  dirichletEnergyForm Ω +
    ContinuousLinearMap.smulRight (ℓ : W1p volume Ω 2 →L[ℝ] ℝ)
      (ℓ : W1p volume Ω 2 →L[ℝ] ℝ)

/-- Definitional unfolding of `functionalAugmentedEnergyForm`. -/
theorem functionalAugmentedEnergyForm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    functionalAugmentedEnergyForm Ω ℓ =
      dirichletEnergyForm Ω +
        ContinuousLinearMap.smulRight (ℓ : W1p volume Ω 2 →L[ℝ] ℝ)
          (ℓ : W1p volume Ω 2 →L[ℝ] ℝ) := rfl

/-- Pointwise evaluation of `functionalAugmentedEnergyForm`. -/
@[simp, grind =]
theorem functionalAugmentedEnergyForm_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (u v : W1p volume Ω 2) :
    functionalAugmentedEnergyForm Ω ℓ u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ℓ u * ℓ v := by
  rw [functionalAugmentedEnergyForm_def, add_apply, add_apply, dirichletEnergyForm_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

/-- Symmetry of `functionalAugmentedEnergyForm`. -/
theorem functionalAugmentedEnergyForm_symm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (u v : W1p volume Ω 2) :
    functionalAugmentedEnergyForm Ω ℓ u v = functionalAugmentedEnergyForm Ω ℓ v u := by
  rw [functionalAugmentedEnergyForm_apply, functionalAugmentedEnergyForm_apply,
    real_inner_comm (W1p.gradient v), mul_comm (ℓ v)]

/-- Diagonal evaluation `functionalAugmentedEnergyForm Ω ℓ u u = ‖W1p.gradient u‖² + (ℓ u)²`. -/
theorem functionalAugmentedEnergyForm_self {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (u : W1p volume Ω 2) :
    functionalAugmentedEnergyForm Ω ℓ u u = ‖W1p.gradient u‖ ^ 2 + (ℓ u) ^ 2 := by
  rw [functionalAugmentedEnergyForm_apply, real_inner_self_eq_norm_sq, ← sq]

/-- Global coercivity of `functionalAugmentedEnergyForm Ω ℓ` on `W^{1,2}(Ω)` whenever
`ℓ (constW1p hfin 1) ≠ 0`. -/
theorem isCoercive_functionalAugmentedEnergyForm
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) (hℓ : ℓ (constW1p hfin 1) ≠ 0) :
    IsCoercive (functionalAugmentedEnergyForm Ω ℓ) := by
  obtain ⟨C, hC, hsq⟩ := exists_norm_sq_w1p_le_grad_sq_add_sq_continuousLinearMap hd hΩ hconn ℓ hℓ
  refine ⟨C⁻¹, inv_pos.mpr hC, fun u ↦ ?_⟩
  have hle : ‖u‖ ^ 2 ≤ C * functionalAugmentedEnergyForm Ω ℓ u u := by
    rw [functionalAugmentedEnergyForm_self]
    exact hsq u
  rwa [mul_assoc, ← sq, inv_mul_le_iff₀ hC]

end PeetreTartarFunctional

/-! ### Section 2: Partial-Boundary Trace Poincaré Inequality and Scaled Trace Form -/

section PartialBoundaryTracePoincare

/-- Cauchy--Schwarz bound on the boundary integral functional: for any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`) and boundary subset `Γ ⊆ ℝ^d`,
`|boundaryIntegralL hd hΩ Γ u| ≤ √(σ_∂(Γ)) * ‖partialBoundaryTraceL hd hΩ Γ u‖`. -/
theorem abs_boundaryIntegralL_le_sqrt_measure_mul_partialBoundaryTrace
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    |boundaryIntegralL hd hΩ Γ u| ≤
      Real.sqrt ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal) *
        ‖partialBoundaryTraceL hd hΩ Γ u‖ := by
  let σ : Measure (EuclideanSpace ℝ (Fin d)) :=
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hσ_fin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := σ.restrict Γ
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top σ Γ⟩
  let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  let g : Lp ℝ 2 μ := partialBoundaryTraceL hd hΩ Γ u
  have hinner : ⟪oneLp, g⟫_ℝ = boundaryIntegralL hd hΩ Γ u := by
    rw [L2.inner_def, boundaryIntegralL_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
    rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
  have hone_norm : ‖oneLp‖ = Real.sqrt ((σ Γ).toReal) := by
    have hsq : ‖oneLp‖ ^ 2 = (σ Γ).toReal := by
      rw [← Lp.integral_norm_sq_eq_norm_sq oneLp]
      have hae : (fun x ↦ ‖(oneLp : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) =ᵐ[μ]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
        rw [hx, Function.const_apply, norm_one, one_pow]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.restrict_apply_univ]
    rw [← hsq, Real.sqrt_sq (norm_nonneg oneLp)]
  calc |boundaryIntegralL hd hΩ Γ u|
      = |⟪oneLp, g⟫_ℝ| := by rw [hinner]
    _ ≤ ‖oneLp‖ * ‖g‖ := abs_real_inner_le_norm oneLp g
    _ = Real.sqrt ((σ Γ).toReal) * ‖g‖ := by rw [hone_norm]

/-- **Weighted partial-boundary trace Poincaré inequality**: on a preconnected bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`), whenever `0 < σ_∂(Γ)` and `c ≠ 0`, there exists `C > 0` such that
`‖u‖ ≤ C * (‖W1p.gradient u‖ + |c| * ‖partialBoundaryTraceL hd hΩ Γ u‖)` for all
`u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_w1p_le_grad_add_mul_partialBoundaryTrace
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + |c| * ‖partialBoundaryTraceL hd hΩ Γ u‖) := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hsurf : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let m : ℝ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ).toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hΓ.ne' (measure_lt_top _ Γ).ne
  have hmean1 : boundaryMeanL hd hΩ Γ (constW1p hfin 1) ≠ 0 := by
    rw [boundaryMeanL_constW1p hd hΩ Γ hΓ hfin 1]
    exact one_ne_zero
  obtain ⟨C₀, hC₀, hle⟩ :=
    exists_norm_w1p_le_grad_add_abs_continuousLinearMap hd hΩ hconn (boundaryMeanL hd hΩ Γ) hmean1
  let M : ℝ := max 1 ((Real.sqrt m)⁻¹ * |c|⁻¹)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C₀ * M, mul_pos hC₀ hM_pos, fun u ↦ ?_⟩
  have hmean_le : |boundaryMeanL hd hΩ Γ u| ≤
      ((Real.sqrt m)⁻¹ * |c|⁻¹) * (|c| * ‖partialBoundaryTraceL hd hΩ Γ u‖) := by
    have hbi := abs_boundaryIntegralL_le_sqrt_measure_mul_partialBoundaryTrace hd hΩ Γ u
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    rw [boundaryMeanL_def, smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc m⁻¹ * |boundaryIntegralL hd hΩ Γ u|
        ≤ m⁻¹ * (Real.sqrt m * ‖partialBoundaryTraceL hd hΩ Γ u‖) :=
          mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr hm_pos.le)
      _ = ((Real.sqrt m)⁻¹ * |c|⁻¹) * (|c| * ‖partialBoundaryTraceL hd hΩ Γ u‖) := by
          have hm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
          field_simp [hm_pos.ne', hsqrt_pos.ne', hc_pos.ne']
          rw [hm_sq]
  have hsum : ‖W1p.gradient u‖ + |boundaryMeanL hd hΩ Γ u| ≤
      M * (‖W1p.gradient u‖ + |c| * ‖partialBoundaryTraceL hd hΩ Γ u‖) := by
    have h1 : ‖W1p.gradient u‖ ≤ M * ‖W1p.gradient u‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _)
    have h2 : |boundaryMeanL hd hΩ Γ u| ≤ M * (|c| * ‖partialBoundaryTraceL hd hΩ Γ u‖) :=
      hmean_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
        (mul_nonneg (abs_nonneg c) (norm_nonneg _)))
    linarith
  calc ‖u‖
      ≤ C₀ * (‖W1p.gradient u‖ + |boundaryMeanL hd hΩ Γ u|) := hle u
    _ ≤ C₀ * (M * (‖W1p.gradient u‖ + |c| * ‖partialBoundaryTraceL hd hΩ Γ u‖)) :=
        mul_le_mul_of_nonneg_left hsum hC₀.le
    _ = C₀ * M * (‖W1p.gradient u‖ + |c| * ‖partialBoundaryTraceL hd hΩ Γ u‖) := by ring

/-- **Partial-boundary trace Poincaré inequality (norm form)**: on a preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), whenever `0 < σ_∂(Γ)`, there exists `C > 0` such that
`‖u‖ ≤ C * (‖W1p.gradient u‖ + ‖partialBoundaryTraceL hd hΩ Γ u‖)` for all `u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_w1p_le_grad_add_partialBoundaryTrace
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + ‖partialBoundaryTraceL hd hΩ Γ u‖) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_norm_w1p_le_grad_add_mul_partialBoundaryTrace hd hΩ hconn hΓ one_ne_zero
  refine ⟨C, hC, fun u ↦ ?_⟩
  simpa only [abs_one, one_mul] using hle u

/-- **Partial-boundary trace Poincaré inequality (squared form)**: on a preconnected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), whenever `0 < σ_∂(Γ)`, there exists `C > 0` such that
`‖u‖² ≤ C * (‖W1p.gradient u‖² + ‖partialBoundaryTraceL hd hΩ Γ u‖²)` for all
`u ∈ W^{1,2}(Ω)`. -/
theorem exists_norm_sq_w1p_le_grad_sq_add_partialBoundaryTrace_sq
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ^ 2 ≤ C * (‖W1p.gradient u‖ ^ 2 + ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_norm_w1p_le_grad_add_partialBoundaryTrace hd hΩ hconn hΓ
  refine ⟨2 * C₀ ^ 2, by positivity, fun u ↦ ?_⟩
  have h1 : ‖u‖ ^ 2 ≤ (C₀ * (‖W1p.gradient u‖ + ‖partialBoundaryTraceL hd hΩ Γ u‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) (hle u) 2
  have h2 : (‖W1p.gradient u‖ + ‖partialBoundaryTraceL hd hΩ Γ u‖) ^ 2 ≤
      2 * (‖W1p.gradient u‖ ^ 2 + ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by
    nlinarith [sq_nonneg (‖W1p.gradient u‖ - ‖partialBoundaryTraceL hd hΩ Γ u‖)]
  calc ‖u‖ ^ 2
      ≤ C₀ ^ 2 * (‖W1p.gradient u‖ + ‖partialBoundaryTraceL hd hΩ Γ u‖) ^ 2 := by
        simpa only [mul_pow] using h1
    _ ≤ C₀ ^ 2 * (2 * (‖W1p.gradient u‖ ^ 2 + ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg C₀)
    _ = 2 * C₀ ^ 2 * (‖W1p.gradient u‖ ^ 2 + ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by ring

/-- Partial-boundary $L^2(\Gamma)$ trace inner-product bilinear form
`(u, v) ↦ ⟪γ_Γ u, γ_Γ v⟫_{L²(Γ)}` on `W^{1,2}(Ω)`. -/
def partialBoundaryTraceEnergyForm {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (partialBoundaryTraceL hd hΩ Γ) (partialBoundaryTraceL hd hΩ Γ)

/-- Definitional unfolding of `partialBoundaryTraceEnergyForm`. -/
theorem partialBoundaryTraceEnergyForm_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    partialBoundaryTraceEnergyForm hd hΩ Γ =
      (innerSL ℝ).bilinearComp (partialBoundaryTraceL hd hΩ Γ) (partialBoundaryTraceL hd hΩ Γ) :=
  rfl

/-- Pointwise evaluation of `partialBoundaryTraceEnergyForm`. -/
@[simp, grind =]
theorem partialBoundaryTraceEnergyForm_apply {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    partialBoundaryTraceEnergyForm hd hΩ Γ u v =
      ⟪partialBoundaryTraceL hd hΩ Γ u, partialBoundaryTraceL hd hΩ Γ v⟫_ℝ := by
  rw [partialBoundaryTraceEnergyForm_def, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply]

/-- Robin-type scaled partial-boundary trace bilinear form
`a_{Γ, α}(u, v) = ⟪∇u, ∇v⟫_{L²(Ω)} + α ⟪γ_Γ u, γ_Γ v⟫_{L²(Γ)}` on `W^{1,2}(Ω)`. -/
def scaledBoundaryTraceForm {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  dirichletEnergyForm Ω + α • partialBoundaryTraceEnergyForm hd hΩ Γ

/-- Definitional unfolding of `scaledBoundaryTraceForm`. -/
theorem scaledBoundaryTraceForm_def {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    scaledBoundaryTraceForm hd hΩ Γ α =
      dirichletEnergyForm Ω + α • partialBoundaryTraceEnergyForm hd hΩ Γ := rfl

/-- Pointwise evaluation of `scaledBoundaryTraceForm`. -/
@[simp, grind =]
theorem scaledBoundaryTraceForm_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) (u v : W1p volume Ω 2) :
    scaledBoundaryTraceForm hd hΩ Γ α u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        α * ⟪partialBoundaryTraceL hd hΩ Γ u, partialBoundaryTraceL hd hΩ Γ v⟫_ℝ := by
  change dirichletEnergyForm Ω u v + α * partialBoundaryTraceEnergyForm hd hΩ Γ u v =
    ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
      α * ⟪partialBoundaryTraceL hd hΩ Γ u, partialBoundaryTraceL hd hΩ Γ v⟫_ℝ
  rw [dirichletEnergyForm_apply, partialBoundaryTraceEnergyForm_apply]

/-- Symmetry of `scaledBoundaryTraceForm`. -/
theorem scaledBoundaryTraceForm_symm {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) (u v : W1p volume Ω 2) :
    scaledBoundaryTraceForm hd hΩ Γ α u v = scaledBoundaryTraceForm hd hΩ Γ α v u := by
  rw [scaledBoundaryTraceForm_apply, scaledBoundaryTraceForm_apply,
    real_inner_comm (W1p.gradient v), real_inner_comm (partialBoundaryTraceL hd hΩ Γ v)]

/-- Diagonal evaluation `scaledBoundaryTraceForm hd hΩ Γ α u u = ‖∇u‖² + α ‖γ_Γ u‖²`. -/
theorem scaledBoundaryTraceForm_self {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) (u : W1p volume Ω 2) :
    scaledBoundaryTraceForm hd hΩ Γ α u u =
      ‖W1p.gradient u‖ ^ 2 + α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2 := by
  rw [scaledBoundaryTraceForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **Coercivity of `scaledBoundaryTraceForm`**: on a preconnected bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), whenever `0 < σ_∂(Γ)` and `0 < α`, `scaledBoundaryTraceForm hd hΩ Γ α`
is globally coercive on `W^{1,2}(Ω)`. -/
theorem isCoercive_scaledBoundaryTraceForm
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ)
    {α : ℝ} (hα : 0 < α) :
    IsCoercive (scaledBoundaryTraceForm hd hΩ Γ α) := by
  obtain ⟨C, hC, hsq⟩ := exists_norm_sq_w1p_le_grad_sq_add_partialBoundaryTrace_sq hd hΩ hconn hΓ
  let M : ℝ := max 1 α⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨(C * M)⁻¹, inv_pos.mpr (mul_pos hC hM_pos), fun u ↦ ?_⟩
  have h1 : ‖W1p.gradient u‖ ^ 2 ≤ M * ‖W1p.gradient u‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (le_max_left 1 _)
  have h2 : ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2 ≤
      M * (α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by
    calc ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2
        = α⁻¹ * (α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ M * (α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _)
            (mul_nonneg hα.le (sq_nonneg _))
  have hsum : ‖W1p.gradient u‖ ^ 2 + ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2 ≤
      M * (‖W1p.gradient u‖ ^ 2 + α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by
    linarith
  have hle : ‖u‖ ^ 2 ≤ (C * M) * scaledBoundaryTraceForm hd hΩ Γ α u u := by
    rw [scaledBoundaryTraceForm_self]
    calc ‖u‖ ^ 2
        ≤ C * (‖W1p.gradient u‖ ^ 2 + ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := hsq u
      _ ≤ C * (M * (‖W1p.gradient u‖ ^ 2 + α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hC.le
      _ = (C * M) * (‖W1p.gradient u‖ ^ 2 + α * ‖partialBoundaryTraceL hd hΩ Γ u‖ ^ 2) := by ring
  rwa [mul_assoc, ← sq, inv_mul_le_iff₀ (mul_pos hC hM_pos)]

end PartialBoundaryTracePoincare

/-! ### Section 3: Simplicial Polynomial Element Trace Inequality ($H^1$-Scaled Form) -/

section SimplicialH1Trace

/-- **$H^1$-scaled simplicial polynomial element trace inequality**: for any shape-regular
`d`-simplex `T` (`[NeZero d]`, `IsShapeRegularSimplex T σ`), any boundary subset
`S ⊆ frontier T.closedInterior`, and any degree-`≤ k` polynomial `p`,
`∫_{S} p² dμHE[d - 1] ≤ discreteTraceConst d k σ ^ 2 * (h_T⁻¹ ∫_T p² + h_T ∫_T ‖∇p‖²)`. -/
theorem simplex_poly_trace_sq_le_inv_diam_add_diam_grad {d : ℕ} [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : FiniteElement.IsShapeRegularSimplex T σ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ frontier T.closedInterior) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∫ x in S, (p x) ^ 2 ∂μHE[d - 1] ≤
      FiniteElement.discreteTraceConst d k σ ^ 2 *
        ((Metric.diam T.closedInterior)⁻¹ * (∫ x in T.closedInterior, (p x) ^ 2) +
          Metric.diam T.closedInterior * (∫ x in T.closedInterior, ‖gradient p x‖ ^ 2)) := by
  have hdiam : 0 < Metric.diam T.closedInterior := FiniteElement.diam_closedInterior_pos T
  have hmul : Metric.diam T.closedInterior * ∫ x in S, (p x) ^ 2 ∂μHE[d - 1] ≤
      FiniteElement.discreteTraceConst d k σ ^ 2 * ∫ x in T.closedInterior, (p x) ^ 2 :=
    FiniteElement.diam_mul_setIntegral_frontier_subset_sq_le hσ hS hp
  have hL2 : ∫ x in S, (p x) ^ 2 ∂μHE[d - 1] ≤
      FiniteElement.discreteTraceConst d k σ ^ 2 *
        ((Metric.diam T.closedInterior)⁻¹ * (∫ x in T.closedInterior, (p x) ^ 2)) := by
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hdiam.le)
    rw [← mul_assoc, inv_mul_cancel₀ hdiam.ne', one_mul] at hinv
    calc ∫ x in S, (p x) ^ 2 ∂μHE[d - 1]
        ≤ (Metric.diam T.closedInterior)⁻¹ *
            (FiniteElement.discreteTraceConst d k σ ^ 2 *
              (∫ x in T.closedInterior, (p x) ^ 2)) := hinv
      _ = FiniteElement.discreteTraceConst d k σ ^ 2 *
            ((Metric.diam T.closedInterior)⁻¹ * (∫ x in T.closedInterior, (p x) ^ 2)) := by ring
  have hgrad_nn : 0 ≤ Metric.diam T.closedInterior *
      (∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) :=
    mul_nonneg hdiam.le (integral_nonneg fun _ ↦ sq_nonneg _)
  exact hL2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hgrad_nn) (sq_nonneg _))

/-- **$H^1$-scaled simplicial polynomial frontier trace inequality**: specialization of
`simplex_poly_trace_sq_le_inv_diam_add_diam_grad` to the full simplex boundary
`S = frontier T.closedInterior`. -/
theorem simplex_poly_frontier_trace_sq_le {d : ℕ} [NeZero d] {k : ℕ}
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : FiniteElement.IsShapeRegularSimplex T σ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∫ x in frontier T.closedInterior, (p x) ^ 2 ∂μHE[d - 1] ≤
      FiniteElement.discreteTraceConst d k σ ^ 2 *
        ((Metric.diam T.closedInterior)⁻¹ * (∫ x in T.closedInterior, (p x) ^ 2) +
          Metric.diam T.closedInterior * (∫ x in T.closedInterior, ‖gradient p x‖ ^ 2)) :=
  simplex_poly_trace_sq_le_inv_diam_add_diam_grad hσ Subset.rfl hp

end SimplicialH1Trace

/-! ### Section 4: Non-Vacuity Witnesses and Discontinuous Functional Sharpness Counterexample -/

section WitnessesAndSharpness

/-- **Positive partial-boundary measure witness**: on the 2D unit disk `B(0, 1) ⊆ ℝ²`, the open
upper semicircle `Γ = {x | 0 < x 1}` has strictly positive 1D Euclidean surface measure. -/
theorem surfaceMeasure_upperSemicircle_unitBall_pos :
    0 < euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
  let Γneg : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 < 0}
  let Γzero : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then -x i else x i)
  have hR_iso : Isometry R := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖R x - R y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [R, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      ring
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hR_norm : ∀ x, ‖R x‖ = ‖x‖ := fun x ↦ by
    have hdist := hR_iso.dist_eq x 0
    have hR0 : R 0 = 0 := by ext i; fin_cases i <;> simp [R]
    rwa [hR0, dist_zero_right, dist_zero_right] at hdist
  have hR_img : R '' (Γ ∩ frontier B) = Γneg ∩ frontier B := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxΓ, hxfr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change -x 1 < 0; exact neg_lt_zero.mpr hxΓ
      · rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hxfr ⊢
        exact (hR_norm x).trans hxfr
    · rintro ⟨hyneg, hyfr⟩
      refine ⟨R y, ⟨?_, ?_⟩, ?_⟩
      · change 0 < -y 1; exact neg_pos.mpr hyneg
      · rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hyfr ⊢
        exact (hR_norm y).trans hyfr
      · ext i; fin_cases i <;> simp [R]
  have heq_neg : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (Γneg ∩ frontier B) =
      μHE[1] (Γ ∩ frontier B) := by
    rw [← hR_img, hR_iso.euclideanHausdorffMeasure_image]
  have hnull_zero : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (Γzero ∩ frontier B) = 0 := by
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    have hsub : Γzero ∩ frontier B ⊆ ({p₁} : Set _) ∪ {p₂} := by
      rintro x ⟨hx0, hxfr⟩
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hxfr
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hxfr, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      have hx1 : x 1 = 0 := hx0
      simp only [Real.norm_eq_abs, sq_abs, hx1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, sq_eq_one_iff] at hsq
      rcases hsq with hpos | hneg
      · left; rw [mem_singleton_iff]; ext i; fin_cases i <;> simp [p₁, hpos, hx1]
      · right; rw [mem_singleton_iff]; ext i; fin_cases i <;> simp [p₂, hneg, hx1]
    have hnull_sing : ∀ p : EuclideanSpace ℝ (Fin 2),
        (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {p} = 0 := fun p ↦ by
      have : NullSingletonClass (μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))) :=
        Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) (by simp)
      rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
      exact measure_singleton p
    exact measure_mono_null hsub (measure_union_null (hnull_sing p₁) (hnull_sing p₂))
  have hcov : frontier B ⊆ (Γ ∩ frontier B) ∪ (Γneg ∩ frontier B) ∪ (Γzero ∩ frontier B) := by
    intro x hxfr
    rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
    · exact Or.inl (Or.inr ⟨hneg, hxfr⟩)
    · exact Or.inr ⟨hzero, hxfr⟩
    · exact Or.inl (Or.inl ⟨hpos, hxfr⟩)
  have hfr_le : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (frontier B) ≤
      2 * μHE[1] (Γ ∩ frontier B) := by
    calc (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (frontier B)
        ≤ μHE[1] ((Γ ∩ frontier B) ∪ (Γneg ∩ frontier B) ∪ (Γzero ∩ frontier B)) :=
          measure_mono hcov
      _ ≤ μHE[1] ((Γ ∩ frontier B) ∪ (Γneg ∩ frontier B)) + μHE[1] (Γzero ∩ frontier B) :=
          measure_union_le _ _
      _ ≤ (μHE[1] (Γ ∩ frontier B) + μHE[1] (Γneg ∩ frontier B)) + 0 := by
          rw [hnull_zero]; exact add_le_add (measure_union_le _ _) le_rfl
      _ = 2 * μHE[1] (Γ ∩ frontier B) := by rw [heq_neg, add_zero, two_mul]
  have hLip : IsBoundedLipschitzDomain B :=
    (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
      0).isBoundedLipschitzDomain
  have hfr_pos : 0 < euclideanSurfaceMeasure B (frontier B) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip ⟨0, mem_ball_self one_pos⟩
  rw [euclideanSurfaceMeasure_apply B isClosed_frontier.measurableSet, inter_self] at hfr_pos
  have hΓ_meas : MeasurableSet Γ :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1) |>.measurableSet
  rw [euclideanSurfaceMeasure_apply B hΓ_meas]
  change 0 < (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (Γ ∩ frontier B)
  by_contra hle
  have h0 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (Γ ∩ frontier B) = 0 :=
    le_antisymm (not_lt.mp hle) zero_le
  rw [h0, mul_zero] at hfr_le
  exact hfr_pos.ne' (le_antisymm hfr_le zero_le)

/-- **Positive partial-boundary trace Poincaré and Robin coercivity witness**: on the 2D unit disk
`Ω = B(0, 1) ⊆ ℝ²` with upper semicircle `Γ = {x | 0 < x 1}`, both the partial-boundary trace
Poincaré inequality and coercivity of `scaledBoundaryTraceForm` hold. -/
theorem exists_norm_w1p_le_grad_add_partialBoundaryTrace_unitBall_upper :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
    (∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖W1p.gradient u‖ + ‖partialBoundaryTraceL zero_lt_two hLip Γ u‖)) ∧
      IsCoercive (scaledBoundaryTraceForm zero_lt_two hLip Γ 1) := by
  intro Ω hLip Γ
  have hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball 0 1).isPreconnected
  have hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Γ :=
    surfaceMeasure_upperSemicircle_unitBall_pos
  exact ⟨exists_norm_w1p_le_grad_add_partialBoundaryTrace zero_lt_two hLip hconn hΓ,
    isCoercive_scaledBoundaryTraceForm zero_lt_two hLip hconn hΓ one_pos⟩

/-- **Positive simplicial $H^1$ trace witness**: on `FiniteElement.refTriangle2D` with sharp
shape-regularity parameter `2 + 2 * √2`, the degree-`1` coordinate polynomial `x ↦ x 0` satisfies
the $H^1$-scaled frontier trace inequality. -/
theorem refTriangle2D_poly_frontier_trace_sq_le :
    let T := FiniteElement.refTriangle2D
    let σ : ℝ := 2 + 2 * Real.sqrt 2
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    ∫ x in frontier T.closedInterior, (p x) ^ 2 ∂μHE[2 - 1] ≤
      FiniteElement.discreteTraceConst 2 1 σ ^ 2 *
        ((Metric.diam T.closedInterior)⁻¹ * (∫ x in T.closedInterior, (p x) ^ 2) +
          Metric.diam T.closedInterior * (∫ x in T.closedInterior, ‖gradient p x‖ ^ 2)) := by
  intro T σ p
  have hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1 := by
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.equivFun
    refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨MvPolynomial.X 0, ?_, fun x ↦ ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
    · simp [p, e]
  exact simplex_poly_frontier_trace_sq_le FiniteElement.isShapeRegularSimplex_refTriangle2D hp

private theorem exists_discontinuous_linear_functional_of_not_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hinf : ¬ FiniteDimensional ℝ E) (T : E →L[ℝ] F) (hT : ∀ x : E, ‖T x‖ ≤ ‖x‖)
    {e₀ : E} (he₀ : e₀ ≠ 0) (hTe₀ : T e₀ = 0) :
    ∃ f : E →ₗ[ℝ] ℝ, ¬ Continuous f ∧ f e₀ ≠ 0 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : E, C * ‖u‖ ≤ ‖T u‖ + |f u| := by
  classical
  obtain ⟨ι, ⟨b⟩⟩ := Module.Basis.exists_basis ℝ E
  have hι_inf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin_ι
    exact hinf (Module.Finite.of_basis b)
  have he₀_norm_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  have hrepr_ne : b.repr e₀ ≠ 0 := fun h0 ↦ he₀ (b.repr.injective (by rw [h0, map_zero]))
  set S₀ : Finset ι := (b.repr e₀).support
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
  set c₀ : ℝ := b.repr e₀ i₀
  have hc₀ : c₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  have hcomp_inf : Infinite {i : ι // i ∉ S₀} := by
    rw [← not_finite_iff_infinite]
    intro hfin_c
    have hfin_s : Finite (S₀ : Set ι) := S₀.finite_toSet
    let equiv_sum : ι ≃ (S₀ : Set ι) ⊕ {i : ι // i ∉ S₀} :=
      { toFun := fun i ↦ if hi : i ∈ S₀ then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i ↦ by by_cases hi : i ∈ S₀ <;> simp [hi]
        right_inv := by
          rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · exact dite_eq_left hi
          · exact dite_eq_right hi }
    exact not_finite_iff_infinite.mpr hι_inf (Finite.of_equiv _ equiv_sum.symm)
  obtain ⟨idx, hidx_inj, hidx_disj⟩ :
      ∃ idx : ℕ → ι, Function.Injective idx ∧ ∀ k : ℕ, idx k ∉ S₀ := by
    let φ : ℕ ↪ {i : ι // i ∉ S₀} := Infinite.natEmbedding {i : ι // i ∉ S₀}
    exact ⟨fun k ↦ (φ k).1, fun j k hjk ↦ φ.injective (Subtype.ext hjk), fun k ↦ (φ k).2⟩
  obtain ⟨f, hf_basis⟩ : ∃ f : E →ₗ[ℝ] ℝ, ∀ i : ι, f (b i) =
      if i = i₀ then c₀⁻¹
      else if h : ∃ k : ℕ, i = idx k then ((h.choose : ℝ) + 1) * ‖b i‖
      else 0 := by
    let g : ι → ℝ := fun i ↦
      if i = i₀ then c₀⁻¹
      else if h : ∃ k : ℕ, i = idx k then ((h.choose : ℝ) + 1) * ‖b i‖
      else 0
    exact ⟨b.constr ℝ g, fun i ↦ b.constr_basis ℝ g i⟩
  have hf_e₀ : f e₀ = 1 := by
    have hsum : e₀ = ∑ i ∈ S₀, b.repr e₀ i • b i := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr e₀).symm
    rw [hsum, map_sum, Finset.sum_eq_single i₀]
    · rw [map_smul, smul_eq_mul, hf_basis i₀, ite_eq_left rfl]
      exact mul_inv_cancel₀ hc₀
    · intro i hi hii₀
      have hno : ¬ ∃ k : ℕ, i = idx k := by
        rintro ⟨k, rfl⟩
        exact hidx_disj k hi
      rw [map_smul, smul_eq_mul, hf_basis i, ite_eq_right hii₀, dite_eq_right hno, mul_zero]
    · intro hi0_not
      exact absurd hi₀ hi0_not
  have hf_idx : ∀ k : ℕ, f (b (idx k)) = ((k : ℝ) + 1) * ‖b (idx k)‖ := fun k ↦ by
    rw [hf_basis (idx k)]
    have hne : idx k ≠ i₀ := fun heq ↦ hidx_disj k (heq ▸ hi₀)
    have hex : ∃ m : ℕ, idx k = idx m := ⟨k, rfl⟩
    have hchoose : hex.choose = k := (hidx_inj hex.choose_spec).symm
    simp only [ite_eq_right hne, dite_eq_left hex, hchoose]
  let v : ℕ → E := fun k ↦ ‖b (idx k)‖⁻¹ • b (idx k)
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
    have hne : ‖b (idx k)‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero (idx k))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]
  have hf_v : ∀ k : ℕ, f (v k) = (k : ℝ) + 1 := fun k ↦ by
    have hne : ‖b (idx k)‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero (idx k))
    dsimp only [v]
    rw [map_smul, smul_eq_mul, hf_idx k, mul_comm ((k : ℝ) + 1), ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  refine ⟨f, ?_, by rw [hf_e₀]; exact one_ne_zero, ?_⟩
  · intro hf_cont
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) 1 zero_lt_one
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
    let x : E := (δ / 2) • v k
    have hx_dist : dist x 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hv_norm k, mul_one]
      linarith
    have hfx : |f x| < 1 := by
      have hb := hball hx_dist
      rwa [Real.dist_eq, map_zero, sub_zero] at hb
    have hfx_gt : (1 : ℝ) < |f x| := by
      dsimp only [x]
      rw [map_smul, smul_eq_mul, hf_v k, abs_of_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hk (by positivity : 0 < δ / 2)
      have heq : (δ / 2) * (2 / δ) = 1 := by field_simp [hδ.ne']
      linarith
    linarith
  · rintro ⟨C, hC, hle⟩
    let w : ℕ → E := fun k ↦ e₀ - ((k : ℝ) + 1)⁻¹ • v k
    have hf_w : ∀ k : ℕ, f (w k) = 0 := fun k ↦ by
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [w]
      rw [map_sub, map_smul, smul_eq_mul, hf_e₀, hf_v k, inv_mul_cancel₀ hk_ne, sub_self]
    have hgrad_w : ∀ k : ℕ, ‖T (w k)‖ ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have hgrad_eq : T (w k) = -(((k : ℝ) + 1)⁻¹ • T (v k)) := by
        dsimp only [w]
        rw [map_sub, map_smul, hTe₀, zero_sub]
      rw [hgrad_eq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((k : ℝ) + 1)⁻¹ * ‖T (v k)‖
          ≤ ((k : ℝ) + 1)⁻¹ * ‖v k‖ := mul_le_mul_of_nonneg_left (hT (v k)) (by positivity)
        _ = ((k : ℝ) + 1)⁻¹ := by rw [hv_norm k, mul_one]
    have hnorm_w : ∀ k : ℕ, ‖e₀‖ - ((k : ℝ) + 1)⁻¹ ≤ ‖w k‖ := fun k ↦ by
      have htri : ‖e₀‖ ≤ ‖w k‖ + ‖((k : ℝ) + 1)⁻¹ • v k‖ := by
        have heq : w k + ((k : ℝ) + 1)⁻¹ • v k = e₀ := sub_add_cancel e₀ (((k : ℝ) + 1)⁻¹ • v k)
        calc ‖e₀‖ = ‖w k + ((k : ℝ) + 1)⁻¹ • v k‖ := by rw [heq]
          _ ≤ ‖w k‖ + ‖((k : ℝ) + 1)⁻¹ • v k‖ := norm_add_le _ _
      have hv_term : ‖((k : ℝ) + 1)⁻¹ • v k‖ = ((k : ℝ) + 1)⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hv_norm k, mul_one]
      linarith
    obtain ⟨k, hk0⟩ := exists_nat_gt (max (2 / ‖e₀‖) (2 / (C * ‖e₀‖)))
    have hk : max (2 / ‖e₀‖) (2 / (C * ‖e₀‖)) < (k : ℝ) + 1 := hk0.trans (lt_add_one (k : ℝ))
    have hk1 : 2 / ‖e₀‖ < (k : ℝ) + 1 := (le_max_left _ _).trans_lt hk
    have hk2 : 2 / (C * ‖e₀‖) < (k : ℝ) + 1 := (le_max_right _ _).trans_lt hk
    have hinv1 : ((k : ℝ) + 1)⁻¹ < ‖e₀‖ / 2 :=
      inv_lt_of_inv_lt₀ (by positivity : 0 < ‖e₀‖ / 2) (by rw [inv_div]; exact hk1)
    have hinv2 : ((k : ℝ) + 1)⁻¹ < C * ‖e₀‖ / 2 :=
      inv_lt_of_inv_lt₀ (by positivity : 0 < C * ‖e₀‖ / 2) (by rw [inv_div]; exact hk2)
    have hlow : C * (‖e₀‖ / 2) ≤ C * ‖w k‖ :=
      mul_le_mul_of_nonneg_left (by linarith [hnorm_w k]) hC.le
    have hup : ‖T (w k)‖ + |f (w k)| < C * (‖e₀‖ / 2) := by
      rw [hf_w k, abs_zero, add_zero]
      exact (hgrad_w k).trans_lt (by linarith)
    linarith [hle (w k)]

/-- **Sharpness counterexample (necessity of continuity of `ℓ`)**: on the 2D unit disk
`Ω = B(0, 1) ⊆ ℝ²`, there exists a discontinuous `ℝ`-linear functional
`f : W1p volume Ω 2 →ₗ[ℝ] ℝ` satisfying `f (constW1p hfin 1) ≠ 0` such that no constant `C > 0`
satisfies `C * ‖u‖ ≤ ‖W1p.gradient u‖ + |f u|` for all `u ∈ W^{1,2}(Ω)`. -/
theorem not_exists_generalized_poincare_without_continuity :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := measure_ball_lt_top
    ∃ f : W1p volume Ω 2 →ₗ[ℝ] ℝ,
      ¬ Continuous f ∧ f (constW1p hfin 1) ≠ 0 ∧
        ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
          C * ‖u‖ ≤ ‖W1p.gradient u‖ + |f u| := by
  intro Ω hfin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp at h0⟩⟩
  have hne_Ω : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hinf_dim : ¬ FiniteDimensional ℝ (W1p volume Ω 2) :=
    TauCeti.W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hne_Ω
  have he₀_ne : constW1p hfin 1 ≠ 0 := by
    intro h0
    have hsq : ‖constW1p hfin 1‖ ^ 2 = (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
      rw [norm_constW1p_sq, one_pow, one_mul]
    have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' hfin.ne
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith
  have hgrad0 : W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) (constW1p hfin 1) = 0 := by
    rw [W1p.gradientL_apply, gradient_constW1p]
  simpa only [W1p.gradientL_apply] using
    exists_discontinuous_linear_functional_of_not_finiteDimensional hinf_dim
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (fun u ↦ by rw [W1p.gradientL_apply]; exact W1p.norm_gradient_le u) he₀_ne hgrad0

end WitnessesAndSharpness

end Sobolev

end
