/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HadamardRayBoundary
public import PaperLib.Geometry.Riemannian.PiecewiseHolonomy
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Order.OrderClosed
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.Geometry.Riemannian.BusemannFunction
import PaperLib.Optimization.RiemannianGradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Holonomy-Invariant Objectives and Generalized Gradients on Hadamard Manifolds

This module formalizes extended-real convex objectives on cotangent bundles of Cartan–Hadamard
manifolds, their ray-boundary extensions, generalized `Q`-gradients, and Euclidean witnesses:

1. **Extended-real convex analysis**: `Optimization.effDom`, `Optimization.extVal`,
   `Optimization.IsRealSmooth`, `Optimization.IsExtSmooth`, `Optimization.realBregmanDiv`,
   `Optimization.extBregmanDiv`, `Optimization.subgradient_le_of_epigraph_convex`, and
   `Optimization.realBregmanDiv_le_of_isRealSmooth`.
2. **Holonomy objectives & boundary**: `Optimization.IsGeodesicallyConvex`,
   `Optimization.HolonomyConvexObjective` (`Q1`–`Q3`), `.IsSmooth`, `.ofFiberAt`,
   `Optimization.q_riesz_rayAsymptotic_eq`, and `Optimization.qObjectiveRay`.
3. **Geodesic convexity, `Q`-gradients & regularity**: `.first_order_le`, `.hessian_nonneg`,
   `Optimization.qDualTangent`, `Optimization.qGradient`,
   `Optimization.contMDiff_hadamardGeodesicParallelTransport`,
   `Optimization.leviCivitaConnection_hadamardGeodesicParallelTransport_self`,
   `Optimization.contMDiff_qGradient`, and
   `Optimization.hasDerivWithinAt_holonomyObjective_mvfderiv`.
4. **Euclidean witnesses (`EuclideanSpace ℝ (Fin 2)`)**:
   `Optimization.euclideanSpace_fin_two_holonomy_witness`,
   `Optimization.not_isGeodesicallyConvex_neg_norm_sq_fin_two`,
   `Optimization.not_isRealSmooth_half_norm_sq_of_lt_one`,
   `Optimization.not_isRealSmooth_zero_half_norm_sq_fin_two`, and
   `Optimization.not_isExtSmooth_half_norm_sq_of_lt_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Extended-real (`WithTop ℝ`) convex objectives and Euclidean Bregman divergences -/

section ExtendedReal

/-- Effective domain `{x | f x ≠ ⊤}` of an extended-real function `E → WithTop ℝ`. -/
def effDom {E : Type*} (f : E → WithTop ℝ) : Set E := {x : E | f x ≠ ⊤}

/-- Unfolding identity for `effDom`. -/
theorem effDom_def {E : Type*} (f : E → WithTop ℝ) : effDom f = {x : E | f x ≠ ⊤} := by rw [effDom]

/-- Membership characterization for `effDom`. -/
@[simp] theorem mem_effDom_iff {E : Type*} (f : E → WithTop ℝ) (x : E) :
    x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

/-- Real value extracted from `WithTop ℝ`, defaulted to `0` at `⊤`. -/
def extVal (z : WithTop ℝ) : ℝ := WithTop.untopD 0 z

/-- Unfolding identity for `extVal`. -/
theorem extVal_def (z : WithTop ℝ) : extVal z = WithTop.untopD 0 z := by rw [extVal]

/-- `extVal` recovers real values on finite elements. -/
@[simp] theorem extVal_coe (r : ℝ) : extVal (r : WithTop ℝ) = r := by simp [extVal]

/-- `extVal` evaluates to `0` at `⊤`. -/
@[simp] theorem extVal_top : extVal (⊤ : WithTop ℝ) = 0 := by simp [extVal]

private lemma coe_extVal_of_ne_top {z : WithTop ℝ} (hz : z ≠ ⊤) : (extVal z : WithTop ℝ) = z := by
  cases z using WithTop.recTopCoe with | top => exact absurd rfl hz | coe r => simp

/-- Characterization of `LowerSemicontinuous` into `WithTop ℝ` via closed real sublevel sets. -/
theorem lowerSemicontinuous_withTop_iff {E : Type*} [TopologicalSpace E] (f : E → WithTop ℝ) :
    LowerSemicontinuous f ↔ ∀ c : ℝ, IsClosed {x : E | f x ≤ (c : WithTop ℝ)} := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun h c ↦ h (c : WithTop ℝ), fun h a ↦ ?_⟩
  cases a using WithTop.recTopCoe with | top => simp | coe c => exact h c

/-- Euclidean `L`-smoothness: differentiable everywhere with `L`-Lipschitz Fréchet derivative. -/
def IsRealSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) (φ : E → ℝ) : Prop :=
  Differentiable ℝ φ ∧ ∀ x y : E, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsRealSmooth`. -/
theorem isRealSmooth_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) (φ : E → ℝ) :
    IsRealSmooth L φ ↔
      Differentiable ℝ φ ∧ ∀ x y : E, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Euclidean `L`-smoothness of a `WithTop ℝ`-valued function: finite everywhere and `L`-smooth. -/
@[expose] def IsExtSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (φ : E → WithTop ℝ) : Prop :=
  (∀ x : E, φ x ≠ ⊤) ∧ IsRealSmooth L (fun x ↦ extVal (φ x))

/-- Definitional unfolding of `IsExtSmooth`. -/
theorem isExtSmooth_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (φ : E → WithTop ℝ) :
    IsExtSmooth L φ ↔ (∀ x : E, φ x ≠ ⊤) ∧ IsRealSmooth L (fun x ↦ extVal (φ x)) := Iff.rfl

/-- Euclidean Bregman divergence `D_h(w ‖ z) = h(w) - (h(z) + Dh(z)[w - z])`. -/
def realBregmanDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (w z : E) : ℝ := h w - (h z + fderiv ℝ h z (w - z))

/-- Definitional unfolding of `realBregmanDiv`. -/
theorem realBregmanDiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (w z : E) :
    realBregmanDiv h w z = h w - (h z + fderiv ℝ h z (w - z)) := by rw [realBregmanDiv]

/-- Diagonal vanishing of `realBregmanDiv`. -/
@[simp] theorem realBregmanDiv_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (z : E) : realBregmanDiv h z z = 0 := by simp [realBregmanDiv_def]

/-- Extended-real Euclidean Bregman divergence guarded to `⊤` outside `effDom × interior`. -/
def extBregmanDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → WithTop ℝ) (w z : E) : WithTop ℝ :=
  @ite (WithTop ℝ) (w ∈ effDom h ∧ z ∈ interior (effDom h)) (Classical.propDecidable _)
    (realBregmanDiv (fun u ↦ extVal (h u)) w z : WithTop ℝ) ⊤

/-- Definitional unfolding of `extBregmanDiv`. -/
theorem extBregmanDiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → WithTop ℝ) (w z : E) :
    extBregmanDiv h w z =
      @ite (WithTop ℝ) (w ∈ effDom h ∧ z ∈ interior (effDom h)) (Classical.propDecidable _)
        (realBregmanDiv (fun u ↦ extVal (h u)) w z : WithTop ℝ) ⊤ := by rw [extBregmanDiv]

/-- Evaluation of `extBregmanDiv` on `w ∈ effDom h` and `z ∈ interior (effDom h)`. -/
@[simp] theorem extBregmanDiv_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → WithTop ℝ} {w z : E} (hw : w ∈ effDom h) (hz : z ∈ interior (effDom h)) :
    extBregmanDiv h w z = (realBregmanDiv (fun u ↦ extVal (h u)) w z : WithTop ℝ) := by
  simp [extBregmanDiv_def, hw, hz]

/-- **Subgradient inequality for epigraph-convex `WithTop ℝ` functions**: if
`α ∈ interior (effDom φ)` and `extVal ∘ φ` is differentiable at `α`, then
`extVal (φ α) + D(extVal ∘ φ)(α)[β - α] ≤ φ β` for every `β`. -/
theorem subgradient_le_of_epigraph_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → WithTop ℝ} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : WithTop ℝ)})
    {α : E} (hα : α ∈ interior (effDom φ))
    (hdiff : DifferentiableAt ℝ (fun γ ↦ extVal (φ γ)) α) (β : E) :
    ((extVal (φ α) + fderiv ℝ (fun γ ↦ extVal (φ γ)) α (β - α) : ℝ) : WithTop ℝ) ≤ φ β := by
  cases hβ : φ β using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    have hα_mem : (α, extVal (φ α)) ∈ {p : E × ℝ | φ p.1 ≤ (p.2 : WithTop ℝ)} := by
      simp [coe_extVal_of_ne_top (interior_subset hα)]
    have hnhds : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t ∈ Ioo (0 : ℝ) 1 ∧ α + t • (β - α) ∈ interior (effDom φ) :=
      Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (nhdsWithin_le_nhds <|
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by simpa using hα)))
    have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] 0,
        slope (fun s : ℝ ↦ extVal (φ (α + s • (β - α)))) 0 t ≤ b - extVal (φ α) := by
      filter_upwards [hnhds] with t ⟨ht01, htin⟩
      have hcomb := hconv hα_mem (by simp [hβ] : (β, b) ∈ _)
        (sub_nonneg.mpr ht01.2.le) ht01.1.le (by ring)
      rw [show (1 - t) • (α, extVal (φ α)) + t • (β, b) =
            (α + t • (β - α), (1 - t) * extVal (φ α) + t * b) from
          Prod.ext (by simp [smul_sub, sub_smul]; abel) (by simp [smul_eq_mul]),
        Set.mem_ofPred_eq, ← coe_extVal_of_ne_top (interior_subset htin),
          WithTop.coe_le_coe] at hcomb
      rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ ht01.1]; linarith
    have hline : HasDerivAt (fun s : ℝ ↦ α + s • (β - α)) (β - α) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (β - α)).const_add α
    have hdiff0 : DifferentiableAt ℝ (fun γ ↦ extVal (φ γ)) (α + (0 : ℝ) • (β - α)) := by
      simpa only [zero_smul, add_zero] using hdiff
    have hderiv : HasDerivAt (fun s : ℝ ↦ extVal (φ (α + s • (β - α))))
        (fderiv ℝ (fun γ ↦ extVal (φ γ)) α (β - α)) 0 := by
      have hc := hdiff0.hasFDerivAt.comp_hasDerivAt 0 hline
      rwa [zero_smul, add_zero] at hc
    rw [WithTop.coe_le_coe]
    linarith [le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) hle_slope]

/-- Nonnegativity of `realBregmanDiv` for an epigraph-convex `WithTop ℝ` function on its domain. -/
theorem realBregmanDiv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → WithTop ℝ} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : WithTop ℝ)})
    {w z : E} (hw : w ∈ effDom φ) (hz : z ∈ interior (effDom φ))
    (hdiff : DifferentiableAt ℝ (fun γ ↦ extVal (φ γ)) z) :
    0 ≤ realBregmanDiv (fun u ↦ extVal (φ u)) w z := by
  have hle := subgradient_le_of_epigraph_convex hconv hz hdiff w
  rw [← coe_extVal_of_ne_top hw, WithTop.coe_le_coe] at hle
  rw [realBregmanDiv_def]; linarith

/-- Nonnegativity of `extBregmanDiv` for an epigraph-convex `WithTop ℝ` function. -/
theorem extBregmanDiv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → WithTop ℝ} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : WithTop ℝ)})
    (w z : E) (hdiff : z ∈ interior (effDom φ) → DifferentiableAt ℝ (fun γ ↦ extVal (φ γ)) z) :
    0 ≤ extBregmanDiv φ w z := by
  by_cases hmem : w ∈ effDom φ ∧ z ∈ interior (effDom φ)
  · rw [extBregmanDiv_of_mem hmem.1 hmem.2, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact realBregmanDiv_nonneg hconv hmem.1 hmem.2 (hdiff hmem.2)
  · rw [extBregmanDiv_def]; split_ifs; exact le_top

/-- Euclidean `L`-smoothness quadratic upper bound for `realBregmanDiv`:
`D_φ(w ‖ z) ≤ (L / 2) * ‖w - z‖ ^ 2`. -/
theorem realBregmanDiv_le_of_isRealSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {φ : E → ℝ} (hφ : IsRealSmooth L φ) (w z : E) :
    realBregmanDiv φ w z ≤ (L / 2) * ‖w - z‖ ^ 2 := by
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (z + t • (w - z)) (w - z)
  have hg'_cont : Continuous g' :=
    ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max L 0)) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right L 0)]
      exact (hφ.2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
      ).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, g' t = φ w - φ z := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      (hφ.1 (z + t • (w - z))).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id' t).smul_const (w - z)).const_add z))
      (hg'_cont.intervalIntegrable 0 1)
    simpa only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel] using hi
  have hdiff_eq : realBregmanDiv φ w z = ∫ t in (0 : ℝ)..1, (g' t - fderiv ℝ φ z (w - z)) := by
    rw [realBregmanDiv_def, intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul, hftc]; ring
  have hmono' : (∫ t in (0 : ℝ)..1, (g' t - fderiv ℝ φ z (w - z))) ≤
      ∫ t in (0 : ℝ)..1, (L * ‖w - z‖ ^ 2) * t :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((hg'_cont.sub continuous_const).intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ by
        rw [show g' t - fderiv ℝ φ z (w - z) =
          (fderiv ℝ φ (z + t • (w - z)) - fderiv ℝ φ z) (w - z) by simp [g']]
        calc (fderiv ℝ φ (z + t • (w - z)) - fderiv ℝ φ z) (w - z)
            ≤ ‖(fderiv ℝ φ (z + t • (w - z)) - fderiv ℝ φ z) (w - z)‖ := Real.le_norm_self _
          _ ≤ ‖fderiv ℝ φ (z + t • (w - z)) - fderiv ℝ φ z‖ * ‖w - z‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (L * ‖(z + t • (w - z)) - z‖) * ‖w - z‖ :=
              mul_le_mul_of_nonneg_right (hφ.2 _ _) (norm_nonneg _)
          _ = (L * ‖w - z‖ ^ 2) * t := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
  rw [← hdiff_eq, intervalIntegral.integral_const_mul, integral_id] at hmono'; linarith

/-- Euclidean `L`-smoothness quadratic upper bound for `extBregmanDiv`. -/
theorem extBregmanDiv_le_of_isExtSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {φ : E → WithTop ℝ} (hφ : IsExtSmooth L φ) (w z : E) :
    extBregmanDiv φ w z ≤ (((L / 2) * ‖w - z‖ ^ 2 : ℝ) : WithTop ℝ) := by
  have hdom : effDom φ = Set.univ := Set.eq_univ_of_forall hφ.1
  rw [extBregmanDiv_of_mem (by rw [hdom]; trivial) (by rw [hdom, interior_univ]; trivial),
    WithTop.coe_le_coe]
  exact realBregmanDiv_le_of_isRealSmooth hφ.2 w z

end ExtendedReal

section TangentCastHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma tangentSpaceCast_self' (x : M) (v : TangentSpace I x) :
    tangentSpaceCast I x x v = v := rfl

private lemma tangentSpaceCast_trans' {x y z : M} (h₁ : x = y) (h₂ : y = z)
    (v : TangentSpace I x) :
    tangentSpaceCast I y z (tangentSpaceCast I x y v) = tangentSpaceCast I x z v := by
  subst h₁; subst h₂; rfl

end TangentCastHelpers

/-! ### 2. Geodesically convex functions, holonomy-invariant objectives, and `Q`-gradients -/

section HadamardObjectives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section CoreDefs

variable (I) in
/-- A real-valued function `f : M → ℝ` on a Hadamard manifold is **geodesically convex** when
`t ↦ f (exp_p (t • v))` is convex on `ℝ` for every geodesic `t ↦ exp_p (t • v)`. -/
def IsGeodesicallyConvex (f : M → ℝ) : Prop :=
  ∀ (p : M) (v : TangentSpace I p),
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ f (riemannianExp I M p (t • v)))

variable (I) in
/-- Definitional unfolding of `IsGeodesicallyConvex`. -/
theorem isGeodesicallyConvex_def (f : M → ℝ) : IsGeodesicallyConvex I f ↔
    ∀ (p : M) (v : TangentSpace I p),
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ f (riemannianExp I M p (t • v))) := Iff.rfl

end CoreDefs

variable (I M) in
/-- A **holonomy-invariant convex objective** `Q : T^* M → WithTop ℝ` satisfying `(Q1)`–`(Q3)`:
- `(Q1)`: lower semicontinuity and epigraph convexity on each cotangent fibre `T_x^* M`;
- `(Q2)`: invariance under dual parallel transport along every piecewise smooth curve;
- `(Q3)`: nonempty interior of `effDom (Q x)` and differentiability on `interior (effDom (Q x))`. -/
structure HolonomyConvexObjective where
  /-- Fibrewise extended-real objective `Q_x : T_x^* M → WithTop ℝ`. -/
  toFun : (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ
  /-- `(Q1)` Lower semicontinuity on each cotangent fibre. -/
  q1_lsc : ∀ x : M, LowerSemicontinuous (toFun x)
  /-- `(Q1)` Euclidean epigraph convexity on each cotangent fibre. -/
  q1_convex : ∀ x : M,
    Convex ℝ {p : StrongDual ℝ (TangentSpace I x) × ℝ | toFun x p.1 ≤ (p.2 : WithTop ℝ)}
  /-- `(Q2)` Parallel-transport invariance along every piecewise smooth curve. -/
  q2_holonomy : ∀ (c : PiecewiseSmoothCurve I M)
    (α : StrongDual ℝ (TangentSpace I c.finish)),
    toFun c.finish α = toFun c.start (piecewiseDualParallelTransport I c α)
  /-- `(Q3)` Nonempty interior of the effective domain on each cotangent fibre. -/
  q3_dom_nonempty : ∀ x : M, (interior (effDom (toFun x))).Nonempty
  /-- `(Q3)` Differentiability of `α ↦ extVal (Q_x α)` on `interior (effDom (Q_x))`. -/
  q3_diff : ∀ (x : M) (α : StrongDual ℝ (TangentSpace I x)),
    α ∈ interior (effDom (toFun x)) → DifferentiableAt ℝ (fun β ↦ extVal (toFun x β)) α

instance : CoeFun (HolonomyConvexObjective I M)
    (fun _ ↦ (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ) where
  coe Q := Q.toFun

/-- Closedness of sublevel sets for `Q x`. -/
theorem HolonomyConvexObjective.isClosed_sublevel (Q : HolonomyConvexObjective I M) (x : M)
    (c : ℝ) : IsClosed {α : StrongDual ℝ (TangentSpace I x) | Q x α ≤ (c : WithTop ℝ)} :=
  (lowerSemicontinuous_withTop_iff (Q x)).mp (Q.q1_lsc x) c

/-- Global Euclidean `L`-smoothness of `Q`: each fibre `Q x` is `IsExtSmooth L`. -/
def HolonomyConvexObjective.IsSmooth (Q : HolonomyConvexObjective I M) (L : ℝ) : Prop :=
  ∀ x : M, IsExtSmooth L (Q x)

/-- Definitional unfolding of `HolonomyConvexObjective.IsSmooth`. -/
theorem HolonomyConvexObjective.isSmooth_def (Q : HolonomyConvexObjective I M) (L : ℝ) :
    Q.IsSmooth L ↔ ∀ x : M, IsExtSmooth L (Q x) := Iff.rfl

section HadamardTransportProps

variable [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]

private lemma contMDiff_riemannianExp_hadamard (x : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I x) I ∞ (riemannianExp I M x) :=
  (hadamardExpDiffeomorph I x).contMDiff.congr fun v ↦ (coe_hadamardExpDiffeomorph I x v).symm

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma q2_cast_eq {Q : (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ}
    (hQ2 : ∀ (c : PiecewiseSmoothCurve I M) (α : StrongDual ℝ (TangentSpace I c.finish)),
      Q c.finish α = Q c.start (piecewiseDualParallelTransport I c α))
    (c : PiecewiseSmoothCurve I M) {x y : M} (hx : x = c.start) (hy : c.finish = y)
    (α : StrongDual ℝ (TangentSpace I y)) :
    Q y α = Q x ((piecewiseDualParallelTransport I c
      (α.comp (tangentSpaceCastIso I hy).toLinearIsometry.toContinuousLinearMap)).comp
        (tangentSpaceCastIso I hx).toLinearIsometry.toContinuousLinearMap) := by
  subst hx; subst hy; rw [hQ2 c α]; congr 1; ext v
  simp only [ContinuousLinearMap.coe_comp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Function.comp_apply,
    piecewiseDualParallelTransport_apply, tangentSpaceCastIso_refl,
    LinearIsometryEquiv.coe_refl, id_eq]

private lemma map_hadamardDualParallelTransport_of_q2
    {Q : (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ}
    (hQ2 : ∀ (c : PiecewiseSmoothCurve I M) (α : StrongDual ℝ (TangentSpace I c.finish)),
      Q c.finish α = Q c.start (piecewiseDualParallelTransport I c α))
    (x y : M) (α : StrongDual ℝ (TangentSpace I y)) :
    Q y α = Q x (hadamardDualParallelTransport I x y α) := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • hadamardLog I x y)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (contMDiff_riemannianExp_hadamard x).comp (contDiff_id.smul contDiff_const).contMDiff
  let c : PiecewiseSmoothCurve I M := PiecewiseSmoothCurve.ofSmooth I γ hγ 0 1 zero_le_one
  have hc_start : x = c.start := by simp [c, γ]
  have hc_finish : c.finish = y := by simp [c, γ, riemannianExp_hadamardLog]
  have hcast := q2_cast_eq hQ2 c hc_start hc_finish α
  rw [hcast]; congr 1; ext v
  rw [hadamardDualParallelTransport_apply,
    hadamardGeodesicParallelTransport_eq_piecewiseParallelTransport I x y hγ]
  simp only [ContinuousLinearMap.coe_comp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, Function.comp_apply,
    piecewiseDualParallelTransport_apply, tangentSpaceCastIso_apply,
    LinearIsometryEquiv.trans_apply]; rfl

/-- Invariance of `HolonomyConvexObjective` under `hadamardDualParallelTransport`. -/
theorem HolonomyConvexObjective.map_hadamardDualParallelTransport
    (Q : HolonomyConvexObjective I M) (x y : M) (α : StrongDual ℝ (TangentSpace I y)) :
    Q y α = Q x (hadamardDualParallelTransport I x y α) :=
  map_hadamardDualParallelTransport_of_q2 Q.q2_holonomy x y α

private lemma opNorm_comp_linearIsometryEquiv {V₁ V₂ W : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V₂ →L[ℝ] W) (e : V₁ ≃ₗᵢ[ℝ] V₂) :
    ‖L.comp e.toLinearIsometry.toContinuousLinearMap‖ = ‖L‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ by
      simpa [e.norm_map] using L.le_opNorm (e v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa [e.norm_map] using
        (L.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm w))

/-- `Q.IsSmooth L` holds everywhere if and only if it holds on a single fibre `Q x₀`. -/
theorem HolonomyConvexObjective.isSmooth_iff_at_point
    (Q : HolonomyConvexObjective I M) (L : ℝ) (x₀ : M) :
    Q.IsSmooth L ↔ IsExtSmooth L (Q x₀) := by
  refine ⟨fun h ↦ h x₀, fun hx₀ x ↦ ?_⟩
  let T := hadamardDualParallelTransport I x₀ x
  have hQ_eq : (fun α ↦ extVal (Q x α)) = (fun β ↦ extVal (Q x₀ β)) ∘ T :=
    funext fun α ↦ congrArg extVal (Q.map_hadamardDualParallelTransport x₀ x α)
  refine ⟨fun α ↦ by rw [Q.map_hadamardDualParallelTransport x₀ x α]; exact hx₀.1 _,
    by rw [hQ_eq]; exact hx₀.2.1.comp T.toLinearIsometry.toContinuousLinearMap.differentiable,
    fun α β ↦ ?_⟩
  have hfd : ∀ γ, fderiv ℝ (fun δ ↦ extVal (Q x δ)) γ =
      (fderiv ℝ (fun δ ↦ extVal (Q x₀ δ)) (T γ)).comp
        T.toLinearIsometry.toContinuousLinearMap := fun γ ↦ by
    rw [hQ_eq]; exact ((hx₀.2.1 (T γ)).hasFDerivAt.comp γ
      T.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hfd α, hfd β, ← ContinuousLinearMap.sub_comp, opNorm_comp_linearIsometryEquiv]
  simpa only [← map_sub, T.norm_map] using hx₀.2.2 (T α) (T β)

variable (I) in
private lemma hadamardGeodesicParallelTransport_cast_piecewise (x y : M) :
    ∃ (c : PiecewiseSmoothCurve I M) (hx : x = c.start) (hy : c.finish = y),
      hadamardGeodesicParallelTransport I x y = (tangentSpaceCastIso I hx).trans
        ((piecewiseParallelTransport I c).trans (tangentSpaceCastIso I hy)) :=
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • hadamardLog I x y)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (contMDiff_riemannianExp_hadamard x).comp (contDiff_id.smul contDiff_const).contMDiff
  ⟨PiecewiseSmoothCurve.ofSmooth I γ hγ 0 1 zero_le_one, by simp [γ],
    by simp [γ, riemannianExp_hadamardLog],
    hadamardGeodesicParallelTransport_eq_piecewiseParallelTransport I x y hγ⟩

private lemma hadamard_loop_mem_holonomyGroup (x₀ : M) (c : PiecewiseSmoothCurve I M) :
    (hadamardGeodesicParallelTransport I x₀ c.start).trans
      ((piecewiseParallelTransport I c).trans
        (hadamardGeodesicParallelTransport I x₀ c.finish).symm) ∈ holonomyGroup I M x₀ := by
  obtain ⟨c₁, hc₁_s, hc₁_f, hc₁_pt⟩ := hadamardGeodesicParallelTransport_cast_piecewise I x₀ c.start
  obtain ⟨c₂, hc₂_s, hc₂_f, hc₂_pt⟩ :=
    hadamardGeodesicParallelTransport_cast_piecewise I x₀ c.finish
  let c₁₂ := c₁.concat c hc₁_f
  have hlink₂ : c₁₂.finish = c₂.reverse.start :=
    (c₁.concat_finish c hc₁_f).trans (hc₂_f.symm.trans c₂.reverse_start.symm)
  let loop := c₁₂.concat c₂.reverse hlink₂
  rw [mem_holonomyGroup_iff]
  refine ⟨loop, (c₁₂.concat_start c₂.reverse hlink₂).trans ((c₁.concat_start c hc₁_f).trans
    hc₁_s.symm), (c₁₂.concat_finish c₂.reverse hlink₂).trans (c₂.reverse_finish.trans hc₂_s.symm),
    ?_⟩
  ext v
  have hcat₂ := DFunLike.congr_fun (piecewiseParallelTransport_concat I c₁₂ c₂.reverse hlink₂)
  have hcat₁ := DFunLike.congr_fun (piecewiseParallelTransport_concat I c₁ c hc₁_f)
  have hrev := DFunLike.congr_fun (piecewiseParallelTransport_reverse I c₂)
  simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at hcat₂ hcat₁ hrev ⊢
  have hstep1 : piecewiseParallelTransport I c₁₂ (tangentSpaceCast I x₀ c₁₂.start v) =
      tangentSpaceCast I c.finish c₁₂.finish
        (piecewiseParallelTransport I c (hadamardGeodesicParallelTransport I x₀ c.start v)) := by
    have hstart : tangentSpaceCast I x₀ c₁₂.start v =
        tangentSpaceCast I c₁.start c₁₂.start (tangentSpaceCast I x₀ c₁.start v) :=
      (tangentSpaceCast_trans' hc₁_s (c₁.concat_start c hc₁_f).symm v).symm
    have hwrap : ∀ u, u = tangentSpaceCast I c.finish c₁₂.finish
        (tangentSpaceCast I c₁₂.finish c.finish u) := fun u ↦ by
      rw [tangentSpaceCast_trans' (c₁.concat_finish c hc₁_f) (c₁.concat_finish c hc₁_f).symm,
        tangentSpaceCast_self']
    rw [hwrap (piecewiseParallelTransport I c₁₂ (tangentSpaceCast I x₀ c₁₂.start v)),
      hstart, hcat₁]
    congr 1; rw [hc₁_pt]; simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply]
  have hs : tangentSpaceCast I x₀ loop.start v =
      tangentSpaceCast I c₁₂.start loop.start (tangentSpaceCast I x₀ c₁₂.start v) :=
    (tangentSpaceCast_trans' (hc₁_s.trans (c₁.concat_start c hc₁_f).symm)
      (c₁₂.concat_start c₂.reverse hlink₂).symm v).symm
  symm
  calc tangentSpaceCast I loop.finish x₀
        (piecewiseParallelTransport I loop (tangentSpaceCast I x₀ loop.start v))
      = tangentSpaceCast I c₂.reverse.finish x₀ (piecewiseParallelTransport I c₂.reverse
          (tangentSpaceCast I c₁₂.finish c₂.reverse.start
            (piecewiseParallelTransport I c₁₂ (tangentSpaceCast I x₀ c₁₂.start v)))) := by
        rw [hs, ← hcat₂, tangentSpaceCast_trans' (c₁₂.concat_finish c₂.reverse hlink₂)
          (c₂.reverse_finish.trans hc₂_s.symm)]
    _ = tangentSpaceCast I c₂.start x₀ ((piecewiseParallelTransport I c₂).symm
          (tangentSpaceCast I c.finish c₂.finish (piecewiseParallelTransport I c
            (hadamardGeodesicParallelTransport I x₀ c.start v)))) := by
        rw [hstep1, tangentSpaceCast_trans' (c₁.concat_finish c hc₁_f).symm hlink₂,
          ← tangentSpaceCast_trans' hc₂_f.symm c₂.reverse_start.symm,
          ← tangentSpaceCast_trans' c₂.reverse_finish hc₂_s.symm, hrev]
    _ = (hadamardGeodesicParallelTransport I x₀ c.finish).symm
          (piecewiseParallelTransport I c (hadamardGeodesicParallelTransport I x₀ c.start v)) := by
        rw [hc₂_pt]; simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
          tangentSpaceCastIso_symm, tangentSpaceCastIso_apply]

variable (I) in
/-- Extending a holonomy-invariant convex objective `Q₀` on a single cotangent fibre `T_{x₀}^* M`
to a global `HolonomyConvexObjective` via dual parallel transport along Hadamard geodesics. -/
@[expose] def HolonomyConvexObjective.ofFiberAt (x₀ : M)
    (Q₀ : StrongDual ℝ (TangentSpace I x₀) → WithTop ℝ)
    (h1_lsc : LowerSemicontinuous Q₀)
    (h1_conv : Convex ℝ {p : StrongDual ℝ (TangentSpace I x₀) × ℝ | Q₀ p.1 ≤ (p.2 : WithTop ℝ)})
    (h2_holo : ∀ g ∈ holonomyGroup I M x₀, ∀ α : StrongDual ℝ (TangentSpace I x₀),
      Q₀ α = Q₀ (α.comp g.toLinearIsometry.toContinuousLinearMap))
    (h3_dom : (interior (effDom Q₀)).Nonempty)
    (h3_diff : ∀ α ∈ interior (effDom Q₀), DifferentiableAt ℝ (fun β ↦ extVal (Q₀ β)) α) :
    HolonomyConvexObjective I M where
  toFun y α := Q₀ (hadamardDualParallelTransport I x₀ y α)
  q1_lsc y := h1_lsc.comp (hadamardDualParallelTransport I x₀ y).continuous
  q1_convex y p hp q hq a b ha hb hab := by
    let T := hadamardDualParallelTransport I x₀ y
    simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      map_add, map_smul] using h1_conv (hp : (T p.1, p.2) ∈ _) (hq : (T q.1, q.2) ∈ _) ha hb hab
  q2_holonomy c α := by
    let g := (hadamardGeodesicParallelTransport I x₀ c.start).trans
      ((piecewiseParallelTransport I c).trans
        (hadamardGeodesicParallelTransport I x₀ c.finish).symm)
    have hα_eq : hadamardDualParallelTransport I x₀ c.start (piecewiseDualParallelTransport I c α) =
        (hadamardDualParallelTransport I x₀ c.finish α).comp
          g.toLinearIsometry.toContinuousLinearMap := by
      ext v
      simp only [g, hadamardDualParallelTransport_apply,
        piecewiseDualParallelTransport_apply, ContinuousLinearMap.coe_comp,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        Function.comp_apply, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hα_eq]; exact h2_holo g (hadamard_loop_mem_holonomyGroup x₀ c) _
  q3_dom_nonempty y := by
    let T := hadamardDualParallelTransport I x₀ y
    rw [show effDom (fun α ↦ Q₀ (T α)) = T.toContinuousLinearEquiv.toHomeomorph ⁻¹' effDom Q₀
        from rfl, ← T.toContinuousLinearEquiv.toHomeomorph.preimage_interior]
    obtain ⟨α₀, hα₀⟩ := h3_dom; exact ⟨T.symm α₀, by simpa using hα₀⟩
  q3_diff y α hα := by
    let T := hadamardDualParallelTransport I x₀ y
    rw [show effDom (fun β ↦ Q₀ (T β)) = T.toContinuousLinearEquiv.toHomeomorph ⁻¹' effDom Q₀
        from rfl, ← T.toContinuousLinearEquiv.toHomeomorph.preimage_interior,
      Set.mem_preimage] at hα
    exact (h3_diff (T α) hα).comp α T.toLinearIsometry.toContinuousLinearMap.differentiableAt

variable (I) in
/-- Unfolding identity for `HolonomyConvexObjective.ofFiberAt`. -/
theorem HolonomyConvexObjective.ofFiberAt_def (x₀ : M)
    (Q₀ : StrongDual ℝ (TangentSpace I x₀) → WithTop ℝ)
    (h1_lsc : LowerSemicontinuous Q₀)
    (h1_conv : Convex ℝ {p : StrongDual ℝ (TangentSpace I x₀) × ℝ | Q₀ p.1 ≤ (p.2 : WithTop ℝ)})
    (h2_holo : ∀ g ∈ holonomyGroup I M x₀, ∀ α : StrongDual ℝ (TangentSpace I x₀),
      Q₀ α = Q₀ (α.comp g.toLinearIsometry.toContinuousLinearMap))
    (h3_dom : (interior (effDom Q₀)).Nonempty)
    (h3_diff : ∀ α ∈ interior (effDom Q₀), DifferentiableAt ℝ (fun β ↦ extVal (Q₀ β)) α) :
    (HolonomyConvexObjective.ofFiberAt I x₀ Q₀ h1_lsc h1_conv h2_holo h3_dom h3_diff :
        (y : M) → StrongDual ℝ (TangentSpace I y) → WithTop ℝ) =
      fun y α ↦ Q₀ (hadamardDualParallelTransport I x₀ y α) := by
  funext y α; rw [HolonomyConvexObjective.ofFiberAt]

variable (I) in
/-- Evaluation of `HolonomyConvexObjective.ofFiberAt` at a fibre `y` and covector `α`. -/
@[simp]
theorem HolonomyConvexObjective.ofFiberAt_apply (x₀ : M)
    (Q₀ : StrongDual ℝ (TangentSpace I x₀) → WithTop ℝ)
    (h1_lsc : LowerSemicontinuous Q₀)
    (h1_conv : Convex ℝ {p : StrongDual ℝ (TangentSpace I x₀) × ℝ | Q₀ p.1 ≤ (p.2 : WithTop ℝ)})
    (h2_holo : ∀ g ∈ holonomyGroup I M x₀, ∀ α : StrongDual ℝ (TangentSpace I x₀),
      Q₀ α = Q₀ (α.comp g.toLinearIsometry.toContinuousLinearMap))
    (h3_dom : (interior (effDom Q₀)).Nonempty)
    (h3_diff : ∀ α ∈ interior (effDom Q₀), DifferentiableAt ℝ (fun β ↦ extVal (Q₀ β)) α)
    (y : M) (α : StrongDual ℝ (TangentSpace I y)) :
    HolonomyConvexObjective.ofFiberAt I x₀ Q₀ h1_lsc h1_conv h2_holo h3_dom h3_diff y α =
      Q₀ (hadamardDualParallelTransport I x₀ y α) := by rw [HolonomyConvexObjective.ofFiberAt]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma rieszDual_symm_apply {x : M} (w v : TangentSpace I x) :
    (Riemannian.Tensor.rieszDual (I := I) x).symm w v = ⟪w, v⟫_ℝ := by
  have h := Riemannian.Tensor.inner_rieszDual (I := I) (x := x)
    ((Riemannian.Tensor.rieszDual (I := I) x).symm w) v
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

private lemma hadamardDualParallelTransport_rieszDual_symm (a b : M) (w : TangentSpace I b) :
    hadamardDualParallelTransport I a b ((Riemannian.Tensor.rieszDual (I := I) b).symm w) =
      (Riemannian.Tensor.rieszDual (I := I) a).symm
        (hadamardGeodesicParallelTransport I b a w) := by
  ext v; rw [hadamardDualParallelTransport_apply, rieszDual_symm_apply, rieszDual_symm_apply]
  calc ⟪w, hadamardGeodesicParallelTransport I a b v⟫_ℝ
      = ⟪(hadamardGeodesicParallelTransport I a b).symm w,
          (hadamardGeodesicParallelTransport I a b).symm
            (hadamardGeodesicParallelTransport I a b v)⟫_ℝ :=
        ((hadamardGeodesicParallelTransport I a b).symm.inner_map_map _ _).symm
    _ = ⟪hadamardGeodesicParallelTransport I b a w, v⟫_ℝ := by
        rw [LinearIsometryEquiv.symm_apply_apply, hadamardGeodesicParallelTransport_symm]

private lemma q_riesz_le_of_rayAsymptotic
    {Q : (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ}
    (hQ1 : ∀ x : M, LowerSemicontinuous (Q x))
    (hQ2 : ∀ (c : PiecewiseSmoothCurve I M) (α : StrongDual ℝ (TangentSpace I c.finish)),
      Q c.finish α = Q c.start (piecewiseDualParallelTransport I c α))
    {r₁ r₂ : RayPoint I M} (h : RayAsymptotic I r₁ r₂) :
    Q r₂.base ((Riemannian.Tensor.rieszDual (I := I) r₂.base).symm r₂.dir) ≤
      Q r₁.base ((Riemannian.Tensor.rieszDual (I := I) r₁.base).symm r₁.dir) := by
  cases h1 : Q r₁.base ((Riemannian.Tensor.rieszDual (I := I) r₁.base).symm r₁.dir)
      using WithTop.recTopCoe with
  | top => exact le_top
  | coe c =>
    let w : ℝ → TangentSpace I r₂.base := fun t ↦
      hadamardGeodesicParallelTransport I (riemannianExp I M r₁.base (t • r₁.dir)) r₂.base
        (hadamardGeodesicParallelTransport I r₁.base
          (riemannianExp I M r₁.base (t • r₁.dir)) r₁.dir)
    have hconst : ∀ t : ℝ,
        Q r₂.base ((Riemannian.Tensor.rieszDual (I := I) r₂.base).symm (w t)) =
          (c : WithTop ℝ) := fun t ↦ by
      let γt := riemannianExp I M r₁.base (t • r₁.dir)
      rw [map_hadamardDualParallelTransport_of_q2 hQ2 γt r₂.base,
        hadamardDualParallelTransport_rieszDual_symm,
        show hadamardGeodesicParallelTransport I r₂.base γt (w t) =
          hadamardGeodesicParallelTransport I r₁.base γt r₁.dir by
            dsimp only [w]; rw [← hadamardGeodesicParallelTransport_symm I γt r₂.base,
              LinearIsometryEquiv.symm_apply_apply],
        map_hadamardDualParallelTransport_of_q2 hQ2 r₁.base γt,
        hadamardDualParallelTransport_rieszDual_symm,
        ← hadamardGeodesicParallelTransport_symm I r₁.base γt,
        LinearIsometryEquiv.symm_apply_apply, h1]
    have htend : Tendsto (fun t ↦ (Riemannian.Tensor.rieszDual (I := I) r₂.base).symm (w t))
        atTop (𝓝 ((Riemannian.Tensor.rieszDual (I := I) r₂.base).symm r₂.dir)) :=
      (Riemannian.Tensor.rieszDual (I := I) r₂.base).symm.continuous.continuousAt.tendsto.comp
        (tendsto_hadamardGeodesicParallelTransport_comp_of_asymptotic I h)
    exact ((lowerSemicontinuous_withTop_iff (Q r₂.base)).mp (hQ1 r₂.base) c).mem_of_tendsto htend
      (Eventually.of_forall fun t ↦ by simp [hconst t])

variable (I) in
/-- **Ray-boundary invariance of `(Q1)`–`(Q2)` objectives**: for asymptotic rays `r₁ ~ r₂`,
`Q(r₁.base, (r₁.dir)^♭) = Q(r₂.base, (r₂.dir)^♭)`. -/
theorem q_riesz_rayAsymptotic_eq {Q : (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ}
    (hQ1 : ∀ x : M, LowerSemicontinuous (Q x))
    (hQ2 : ∀ (c : PiecewiseSmoothCurve I M) (α : StrongDual ℝ (TangentSpace I c.finish)),
      Q c.finish α = Q c.start (piecewiseDualParallelTransport I c α))
    {r₁ r₂ : RayPoint I M} (h : RayAsymptotic I r₁ r₂) :
    Q r₁.base ((Riemannian.Tensor.rieszDual (I := I) r₁.base).symm r₁.dir) =
      Q r₂.base ((Riemannian.Tensor.rieszDual (I := I) r₂.base).symm r₂.dir) :=
  le_antisymm (q_riesz_le_of_rayAsymptotic hQ1 hQ2 ((equivalence_rayAsymptotic I).symm h))
    (q_riesz_le_of_rayAsymptotic hQ1 hQ2 h)

variable (I) in
/-- Canonical extension `Q(ξ)` to the geodesic ray boundary `GeodesicRayBoundary I M`. -/
def qObjectiveRay (Q : HolonomyConvexObjective I M) (ξ : GeodesicRayBoundary I M) : WithTop ℝ :=
  Quotient.liftOn ξ (fun r ↦ Q r.base ((Riemannian.Tensor.rieszDual (I := I) r.base).symm r.dir))
    (fun _ _ h ↦ q_riesz_rayAsymptotic_eq I Q.q1_lsc Q.q2_holonomy h)

variable (I) in
/-- Definitional unfolding of `qObjectiveRay`. -/
theorem qObjectiveRay_def (Q : HolonomyConvexObjective I M) (ξ : GeodesicRayBoundary I M) :
    qObjectiveRay I Q ξ = Quotient.liftOn ξ
      (fun r ↦ Q r.base ((Riemannian.Tensor.rieszDual (I := I) r.base).symm r.dir))
      (fun _ _ h ↦ q_riesz_rayAsymptotic_eq I Q.q1_lsc Q.q2_holonomy h) := by rw [qObjectiveRay]

variable (I) in
/-- Evaluation of `qObjectiveRay` on a ray class `⟦r⟧`. -/
@[simp] theorem qObjectiveRay_mk (Q : HolonomyConvexObjective I M) (r : RayPoint I M) :
    qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) =
      Q r.base ((Riemannian.Tensor.rieszDual (I := I) r.base).symm r.dir) := by
  rw [qObjectiveRay]; rfl

variable (I) in
/-- At any basepoint `x : M`, `qObjectiveRay I Q ξ` equals
`Q x ((rayBoundaryEquivTangentSpace I x ξ)^♭)`. -/
theorem qObjectiveRay_eq_dual_riesz (Q : HolonomyConvexObjective I M)
    (ξ : GeodesicRayBoundary I M) (x : M) : qObjectiveRay I Q ξ =
      Q x ((Riemannian.Tensor.rieszDual (I := I) x).symm (rayBoundaryEquivTangentSpace I x ξ)) := by
  induction ξ using Quotient.inductionOn with
  | h r => exact (q_riesz_rayAsymptotic_eq I Q.q1_lsc Q.q2_holonomy
      (rayAsymptotic_rayBoundaryEquivTangentSpace I x r)).symm

variable (I) in
/-- For any geodesic ray `r` and basepoint `x : M`, `qObjectiveRay I Q ⟦r⟧` equals
`Q x (-d(b^r)_x)`. -/
theorem qObjectiveRay_eq_neg_mvfderiv_unnormBusemann (Q : HolonomyConvexObjective I M)
    (r : RayPoint I M) (x : M) : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) =
      Q x (-mvfderiv I (unnormBusemann I r) x) := by
  rw [qObjectiveRay_eq_dual_riesz I Q ⟦r⟧ x]; congr 1
  have hneg := congrArg Neg.neg (show (Riemannian.Tensor.rieszDual (I := I) x).symm
      (mgradient I (unnormBusemann I r) x) = mvfderiv I (unnormBusemann I r) x by
    rw [mgradient_def, LinearIsometryEquiv.symm_apply_apply])
  rwa [← map_neg, mgradient_unnormBusemann_along_ray I r x, neg_neg] at hneg

end HadamardTransportProps

/-! ### 3. Geodesic convexity, `Q`-gradients, regularity, and chain rule along curves -/

section FirstSecondOrder

variable [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]

omit [ConnectedSpace M] [SimplyConnectedSpace M] [IsHadamardManifold I M] in
private lemma isGeodesicCurve_riemannianExp_smul (p : M) (v : TangentSpace I p) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I M p (t • v)) := by
  rw [show (fun t : ℝ ↦ riemannianExp I M p (t • v)) = maximalGeodesic I M p v from
    funext fun t ↦ riemannianExp_smul p v t, ← isGeodesicCurveOn_univ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic_univ p v).isGeodesicCurveOn

variable (I) in
/-- **First-order convexity inequality**: for a differentiable geodesically convex function `f`,
`f y + df_y(log_y x) ≤ f x`. -/
theorem IsGeodesicallyConvex.first_order_le {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f) (x y : M) :
    f y + mvfderiv I f y (hadamardLog I y x) ≤ f x := by
  let v := hadamardLog I y x; let γ : ℝ → M := fun t ↦ riemannianExp I M y (t • v)
  have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 0 := ((contMDiff_riemannianExp_hadamard y).comp
    (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
  have hγ0 : γ 0 = y := by simp [γ]
  have hcomp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (f ∘ γ) 0
      ((mfderiv I 𝓘(ℝ) f (γ 0)).comp (mfderiv 𝓘(ℝ) I γ 0)) :=
    (hf_diff (γ 0)).hasMFDerivAt.comp 0 hγ_md.hasMFDerivAt
  have hvel : mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) = v := by
    rw [← curveVelocity_apply]; exact TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero y v
  have hderiv : HasDerivAt (f ∘ γ) (mvfderiv I f y v) 0 := by
    refine hasDerivAt_iff_hasFDerivAt.mpr ((hasMFDerivAt_iff_hasFDerivAt.mp hcomp).congr_fderiv ?_)
    apply ContinuousLinearMap.ext_ring
    change mfderiv I 𝓘(ℝ) f (γ 0) (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ)) = (1 : ℝ) • mvfderiv I f y v
    rw [one_smul]
    have hcast : ∀ {q : M} (hq : q = y) (w : TangentSpace I q), HEq w v →
        mfderiv I 𝓘(ℝ) f q w = mvfderiv I f y v := fun hq w hw ↦ by
      subst hq; obtain rfl := eq_of_heq hw; rfl
    exact hcast hγ0 (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ)) (heq_of_eq hvel)
  have hslope := (hf_conv y v).le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hderiv
  rw [slope_def_field, sub_zero, div_one] at hslope
  have h1 : (f ∘ γ) 1 = f x := by simp [γ, v, riemannianExp_hadamardLog]
  have h0 : (f ∘ γ) 0 = f y := by simp [γ]
  dsimp only [Function.comp_def] at h1 h0; linarith

variable (I) in
/-- **Second-order convexity inequality**: at a `C^2` point `p` of a geodesically convex function,
`0 ≤ hessian I f p v v` for every `v ∈ T_p M`. -/
theorem IsGeodesicallyConvex.hessian_nonneg {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) {p : M} (hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (v : TangentSpace I p) :
    0 ≤ TauCeti.Manifold.hessian I f p v v := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v); have hγ0 : γ 0 = p := by simp [γ]
  have h2nd := TauCeti.Manifold.hasDerivAt_deriv_comp_geodesic_eq_hessian hf_c2
    (isGeodesicCurve_riemannianExp_smul p v) hγ0
  have hvel : ∀ {q : M} (hq : q = p) (w : TangentSpace I q),
      HEq w v → hq ▸ w = v := fun hq w hw ↦ by subst hq; exact eq_of_heq hw
  rw [hvel hγ0 (TauCeti.Manifold.curveVelocity I γ 0)
    (heq_of_eq (TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero p v))] at h2nd
  have hg_c2 : ContDiffAt ℝ 2 (f ∘ γ) 0 := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (by simpa [hγ0] using hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f (γ 0)).comp 0
      (((contMDiff_riemannianExp_hadamard p).contMDiffAt.comp 0
        (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).of_le (by simp))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp <| by
    filter_upwards [hg_c2.eventually (by simp)] with t ht
    exact (ht.of_le (by norm_num)).differentiableAt one_ne_zero
  have hmono : MonotoneOn (deriv (f ∘ γ)) (Metric.ball (0 : ℝ) r) :=
    ((hf_conv p v).subset (Set.subset_univ _) (convex_ball 0 r)).monotoneOn_deriv
      fun t ht ↦ hr_sub (by simpa [Real.dist_eq] using ht)
  exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp h2nd).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) <| by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hmono (Metric.mem_ball_self hr_pos)
      (by simpa [Real.norm_of_nonneg ht.1.le] using ht.2) ht.1.le)) ht.1.le

end FirstSecondOrder

end HadamardObjectives

section QGradientDef

/-- Canonical Euclidean dual tangent vector `qDualTangent φ α ∈ V` representing
`D(extVal ∘ φ)(α) ∈ (V^*)^*` on a finite-dimensional real normed space. -/
def qDualTangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (φ : StrongDual ℝ V → WithTop ℝ) (α : StrongDual ℝ V) : V :=
  (Module.evalEquiv ℝ V).symm ((fderiv ℝ (fun γ ↦ extVal (φ γ)) α).toLinearMap.comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V).toLinearMap)

/-- Definitional unfolding of `qDualTangent`. -/
theorem qDualTangent_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : StrongDual ℝ V → WithTop ℝ) (α : StrongDual ℝ V) :
    qDualTangent φ α = (Module.evalEquiv ℝ V).symm
      ((fderiv ℝ (fun γ ↦ extVal (φ γ)) α).toLinearMap.comp (LinearMap.toContinuousLinearMap :
        Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V).toLinearMap) := by rw [qDualTangent]

/-- Evaluating any covector `β` on `qDualTangent φ α` gives `D(extVal ∘ φ)(α)[β]`. -/
@[simp] theorem apply_qDualTangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : StrongDual ℝ V → WithTop ℝ) (α β : StrongDual ℝ V) :
    β (qDualTangent φ α) = fderiv ℝ (fun γ ↦ extVal (φ γ)) α β := by
  rw [qDualTangent_def]
  exact congrArg (fun f : Module.Dual ℝ (Module.Dual ℝ V) ↦ f β.toLinearMap)
    ((Module.evalEquiv ℝ V).apply_symm_apply _)

/-- Characterization of `qDualTangent φ α` by evaluation against all covectors. -/
theorem eq_qDualTangent_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : StrongDual ℝ V → WithTop ℝ) (α : StrongDual ℝ V) (w : V) :
    w = qDualTangent φ α ↔ ∀ β : StrongDual ℝ V, β w = fderiv ℝ (fun γ ↦ extVal (φ γ)) α β := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; simp only [apply_qDualTangent]

end QGradientDef

section HadamardQGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Generalized `Q`-gradient** `(∇^Q f)(x) = qDualTangent (Q x) (df(x)) ∈ T_x M`. -/
def qGradient (Q : HolonomyConvexObjective I M) (f : M → ℝ) (x : M) : TangentSpace I x :=
  qDualTangent (Q x) (mvfderiv I f x)

variable (I) in
/-- Definitional unfolding of `qGradient`. -/
theorem qGradient_def (Q : HolonomyConvexObjective I M) (f : M → ℝ) (x : M) :
    qGradient I Q f x = qDualTangent (Q x) (mvfderiv I f x) := by rw [qGradient]

variable (I) in
/-- Evaluating any covector `β` on `qGradient I Q f x` equals `D(extVal ∘ Q_x)(df(x))[β]`. -/
@[simp] theorem apply_qGradient (Q : HolonomyConvexObjective I M) (f : M → ℝ) (x : M)
    (β : StrongDual ℝ (TangentSpace I x)) :
    β (qGradient I Q f x) = fderiv ℝ (fun γ ↦ extVal (Q x γ)) (mvfderiv I f x) β := by
  rw [qGradient_def, apply_qDualTangent]

variable [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]

/-- Parallel-transport equivariance of `qDualTangent` for a holonomy-invariant objective `Q`. -/
theorem qDualTangent_hadamardDualParallelTransport (Q : HolonomyConvexObjective I M)
    (p x : M) (α : StrongDual ℝ (TangentSpace I x)) (hα : α ∈ interior (effDom (Q x))) :
    qDualTangent (Q x) α = hadamardGeodesicParallelTransport I p x
      (qDualTangent (Q p) (hadamardDualParallelTransport I p x α)) := by
  let T := hadamardDualParallelTransport I p x
  have hQ_eq : (fun γ ↦ extVal (Q x γ)) = (fun δ ↦ extVal (Q p δ)) ∘ T :=
    funext fun γ ↦ congrArg extVal (Q.map_hadamardDualParallelTransport p x γ)
  have hT_int : T α ∈ interior (effDom (Q p)) := by
    have heq : effDom (Q x) = T.toContinuousLinearEquiv.toHomeomorph ⁻¹' effDom (Q p) := by
      ext γ; simp [T, Q.map_hadamardDualParallelTransport p x γ]
    rwa [heq, ← T.toContinuousLinearEquiv.toHomeomorph.preimage_interior, Set.mem_preimage] at hα
  have hfd : fderiv ℝ (fun γ ↦ extVal (Q x γ)) α = (fderiv ℝ (fun δ ↦ extVal (Q p δ)) (T α)).comp
      T.toLinearIsometry.toContinuousLinearMap := by
    rw [hQ_eq]; exact ((Q.q3_diff p (T α) hT_int).hasFDerivAt.comp α
      T.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro β
  rw [apply_qDualTangent, hfd, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ← apply_qDualTangent (Q p) (T α) (T β), hadamardDualParallelTransport_apply]

private lemma hadamardLog_eq_symm (p : M) : hadamardLog I p = (hadamardExpDiffeomorph I p).symm :=
  funext fun x ↦ (hadamardExpDiffeomorph I p).injective <| by
    change (hadamardExpDiffeomorph I p) (hadamardLog I p x) =
      (hadamardExpDiffeomorph I p) ((hadamardExpDiffeomorph I p).symm x)
    rw [coe_hadamardExpDiffeomorph I p, Diffeomorph.apply_symm_apply, riemannianExp_hadamardLog]

private lemma contMDiff_hadamardLog_right (p : M) :
    ContMDiff I 𝓘(ℝ, TangentSpace I p) ∞ (hadamardLog I p) := by
  rw [hadamardLog_eq_symm]; exact (hadamardExpDiffeomorph I p).symm.contMDiff

private lemma range_riemannianExp_univ (p : M) :
    (Set.univ : Set M) = riemannianExp I M p '' Set.univ := by
  ext z; simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
  exact ⟨hadamardLog I p z, riemannianExp_hadamardLog I p z⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma normalFrameConnectionOperator_sum_basis' {p : M} {ι : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p) (q : M) :
    b.normalFrameConnectionOperator (U := Set.univ) v q =
      ∑ k, ⟪b k, v⟫_ℝ • b.normalFrameConnectionOperator (U := Set.univ) (b k) q := by
  classical
  suffices h : ∀ s : Finset ι,
      b.normalFrameConnectionOperator (U := Set.univ) (∑ k ∈ s, ⟪b k, v⟫_ℝ • b k) q =
        ∑ k ∈ s, ⟪b k, v⟫_ℝ • b.normalFrameConnectionOperator (U := Set.univ) (b k) q by
    conv_lhs => rw [← b.sum_repr' v]; exact h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, b.normalFrameConnectionOperator_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, b.normalFrameConnectionOperator_add, ih,
      b.normalFrameConnectionOperator_smul]

private lemma normalFrameConnOp_comp_exp_contDiff (p : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ (TangentSpace I p))
    (k : Fin (Module.finrank ℝ (TangentSpace I p))) : ContDiff ℝ ∞ (fun z : TangentSpace I p ↦
      b.normalFrameConnectionOperator (U := Set.univ) (b k) (riemannianExp I M p z)) := by
  rw [← contMDiff_iff_contDiff]
  have hop : ContMDiffOn I 𝓘(ℝ, TangentSpace I p →L[ℝ] TangentSpace I p) ∞
      (b.normalFrameConnectionOperator (U := Set.univ) (b k)) Set.univ := by
    have h := (isNormalDomain_univ I p).contMDiffOn_normalFrameConnectionOperator b (b k)
    rwa [← range_riemannianExp_univ (I := I) p] at h
  exact (contMDiffOn_univ.mp hop).comp (contMDiff_riemannianExp_hadamard p)

private lemma hadamardGeodesicParallelTransport_eq_dyson (p x : M) (u : TangentSpace I p) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I p)
    hadamardGeodesicParallelTransport I p x u =
      b.normalFrameExpansion (U := Set.univ) x (TauCeti.dysonSeriesLeft
        (fun t ↦ -b.normalFrameConnectionOperator (U := Set.univ) (hadamardLog I p x)
          (riemannianExp I M p (t • hadamardLog I p x))) 1 u) := by
  intro b; let hU := isNormalDomain_univ I p; let v := hadamardLog I p x
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  let A : ℝ → (TangentSpace I p →L[ℝ] TangentSpace I p) :=
    fun t ↦ -b.normalFrameConnectionOperator (U := Set.univ) v (γ t)
  let y : ℝ → TangentSpace I p := fun t ↦ TauCeti.dysonSeriesLeft A t u
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ b.normalFrameExpansion (U := Set.univ) (γ t) (y t)
  have hA_cont : Continuous A := by
    rw [show A = fun t ↦ -∑ k, ⟪b k, v⟫_ℝ •
        b.normalFrameConnectionOperator (U := Set.univ) (b k) (γ t) from
      funext fun t ↦ congrArg Neg.neg (normalFrameConnectionOperator_sum_basis' b v (γ t))]
    exact Continuous.neg (continuous_finsetSum _ fun k _ ↦ Continuous.smul
      (continuous_const : Continuous fun _ : ℝ ↦ ⟪b k, v⟫_ℝ)
      ((normalFrameConnOp_comp_exp_contDiff p b k).continuous.comp
        (continuous_id.smul continuous_const)))
  have hy_deriv : ∀ t : ℝ, HasDerivAt y
      (-b.normalFrameConnectionOperator (U := Set.univ) v (γ t) (y t)) t :=
    TauCeti.hasDerivAt_dysonSeriesLeft_apply hA_cont u
  have hγ_geo : IsGeodesicCurveOn I γ (Icc 0 1) :=
    (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_riemannianExp_smul p v)).mono
      (uniqueDiffOn_Icc zero_lt_one) (Set.subset_univ _)
  have hγ_md : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ) I γ t := fun t ↦
    ((contMDiff_riemannianExp_hadamard p).comp
      (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 1) t = 0 := fun t ht ↦ by
    have hcoord := hU.differentiableAt_sectionCoord_normalFrameExpansion b v
      (hy_deriv t).differentiableAt (Set.mem_univ _)
    rw [alongCurveWithin_subset _ γ W (Set.subset_univ _) (uniqueDiffOn_Icc zero_lt_one t ht)
        hcoord.differentiableWithinAt (((mdifferentiableAt_extChartAt
          (I := I) (mem_chart_source H (γ t))).comp t
            (hγ_md t)).differentiableAt.differentiableWithinAt),
      alongCurveWithin_univ, hU.alongCurve_normalFrameExpansion_eq_zero b v (hy_deriv t)
        (Set.mem_univ _)]
  have hW0 : W 0 = tangentSpaceCast I p (γ 0) u := by
    have h0 : γ 0 = p := by simp [γ]
    dsimp only [W]; rw [show y 0 = u by simp [y]]
    exact eq_of_heq (((heq_of_eq (congrArg (fun q ↦ b.normalFrameExpansion (U := Set.univ) q u)
      h0)).trans (heq_of_eq (hU.normalFrameExpansion_self b u))).trans
        (TauCeti.heq_tangentSpaceCast (I := I) h0 u).symm)
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ_geo zero_le_one
    (fun t _ ↦ (hU.differentiableAt_sectionCoord_normalFrameExpansion b v
      (hy_deriv t).differentiableAt (Set.mem_univ _)).differentiableWithinAt)
    hW_par hW0 ⟨zero_le_one, le_rfl⟩
  rw [hadamardGeodesicParallelTransport_eq_geodesicParallelTransport I p x hγ_geo u,
    geodesicParallelTransport_apply, ← heq]
  have h1 : γ 1 = x := by simp [γ, v, riemannianExp_hadamardLog]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast h1 (W 1)).trans (by dsimp only [W]; rw [h1]))

variable (I) in
/-- **`C^1` regularity of Hadamard geodesic parallel transport**: for fixed `p : M` and
`u : T_p M`, `q ↦ ⟨q, hadamardGeodesicParallelTransport I p q u⟩` is `C^1` as a section `M → TM`. -/
theorem contMDiff_hadamardGeodesicParallelTransport (p : M) (u : TangentSpace I p) :
    ContMDiff I I.tangent 1
      (fun q : M ↦ (TotalSpace.mk' E q (hadamardGeodesicParallelTransport I p q u) :
        TangentBundle I M)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let A : TangentSpace I p → ℝ → (TangentSpace I p →L[ℝ] TangentSpace I p) := fun w t ↦
    -b.normalFrameConnectionOperator (U := Set.univ) w (riemannianExp I M p (t • w))
  have hA_smooth : ContDiff ℝ ∞ (Function.uncurry A) := by
    rw [show Function.uncurry A = fun q : TangentSpace I p × ℝ ↦
        -∑ k, ⟪b k, q.1⟫_ℝ • b.normalFrameConnectionOperator (U := Set.univ) (b k)
          (riemannianExp I M p (q.2 • q.1)) from
      funext fun ⟨w, t⟩ ↦ congrArg Neg.neg (normalFrameConnectionOperator_sum_basis' b w _)]
    exact ContDiff.neg (ContDiff.sum fun k _ ↦ ((innerSL ℝ (b k)).contDiff.comp contDiff_fst).smul
      ((normalFrameConnOp_comp_exp_contDiff p b k).comp (contDiff_snd.smul contDiff_fst)))
  let DM := fun (w : TangentSpace I p) (t : ℝ) ↦ (fderiv ℝ (Function.uncurry A) (w, t)).comp
    (ContinuousLinearMap.inl ℝ (TangentSpace I p) ℝ)
  have hDyson_m : ContMDiff I 𝓘(ℝ, TangentSpace I p) 1
      (fun q : M ↦ TauCeti.dysonSeriesLeft (A (hadamardLog I p q)) 1 u) :=
    ((contDiffOn_univ.mp (TauCeti.contDiffOn_dysonSeriesLeft isOpen_univ
      hA_smooth.continuous.continuousOn
      ((((ContinuousLinearMap.compL ℝ (TangentSpace I p) (TangentSpace I p × ℝ)
        (TangentSpace I p →L[ℝ] TangentSpace I p)).flip
        (ContinuousLinearMap.inl ℝ (TangentSpace I p) ℝ)).continuous.comp
          ((hA_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_fderiv
            one_ne_zero)).continuousOn)
      (fun w _ t ↦ by
        change HasFDerivAt (fun z ↦ Function.uncurry A (z, t)) (DM w t) w
        exact ((hA_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable
          one_ne_zero (w, t)).hasFDerivAt.comp w
            ((hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const (𝕜 := ℝ) t w)))
      1)).clm_apply contDiff_const).contMDiff.comp ((contMDiff_hadamardLog_right p).of_le (by simp))
  have hsum : ContMDiff I I.tangent 1 (fun q : M ↦ (TotalSpace.mk' E q
      (∑ i, ⟪b i, TauCeti.dysonSeriesLeft (A (hadamardLog I p q)) 1 u⟫_ℝ •
        normalOrthonormalFrame I M p Set.univ b i q) : TangentBundle I M)) := by
    refine ContMDiff.sum_section fun i _ ↦ ?_
    have hon : ContMDiffOn I I.tangent ∞ (fun q ↦ (TotalSpace.mk' E q
        (normalOrthonormalFrame I M p Set.univ b i q) : TangentBundle I M)) Set.univ := by
      have h := (isNormalDomain_univ I p).contMDiffOn_normalOrthonormalFrame b i
      rwa [← range_riemannianExp_univ (I := I) p] at h
    exact ((innerSL ℝ (b i)).contDiff.contMDiff.comp hDyson_m).smul_section
      ((contMDiffOn_univ.mp hon).of_le (by simp))
  exact hsum.congr fun q ↦ congrArg (TotalSpace.mk' E q)
    ((hadamardGeodesicParallelTransport_eq_dyson p q u).trans (b.normalFrameExpansion_apply q _))

omit [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma geodesicParallelTransport_comp_zero_affine {γ : ℝ → M} {t : ℝ} (ht : 0 < t)
    (hγ : IsGeodesicCurveOn I γ (Icc 0 t))
    (hmaps : MapsTo (fun s : ℝ ↦ t * s + 0) (Icc 0 1) (Icc 0 t)) (u : TangentSpace I (γ 0)) :
    geodesicParallelTransport (hγ.comp_affine t 0 (uniqueDiffOn_Icc zero_lt_one) hmaps)
        zero_le_one (tangentSpaceCast I (γ 0) ((γ ∘ fun s ↦ t * s + 0) 0) u) =
      tangentSpaceCast I (γ t) ((γ ∘ fun s ↦ t * s + 0) 1)
        (geodesicParallelTransport hγ ht.le u) := by
  suffices ∀ (c : ℝ) (hc : c = 0 + t) (hγ' : IsGeodesicCurveOn I γ (Icc 0 c))
      (hm' : MapsTo (fun s : ℝ ↦ t * s + 0) (Icc 0 1) (Icc 0 c)),
      geodesicParallelTransport (hγ'.comp_affine t 0 (uniqueDiffOn_Icc zero_lt_one) hm')
          zero_le_one (tangentSpaceCast I (γ 0) ((γ ∘ fun s ↦ t * s + 0) 0) u) =
        tangentSpaceCast I (γ c) ((γ ∘ fun s ↦ t * s + 0) 1)
          (geodesicParallelTransport hγ' (by subst hc; linarith) u) from
    this t (zero_add t).symm hγ hmaps
  rintro c rfl hγ' hm'; exact geodesicParallelTransport_comp_affine ht hγ' u

variable (I) in
/-- At `p`, the Levi-Civita derivative of `q ↦ τ_{p → q}(u)` vanishes in every direction `v`. -/
theorem leviCivitaConnection_hadamardGeodesicParallelTransport_self
    (p : M) (u v : TangentSpace I p) :
    leviCivitaConnection I M (fun q ↦ hadamardGeodesicParallelTransport I p q u) p v = 0 := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  let X : ∀ q : M, TangentSpace I q := fun q ↦ hadamardGeodesicParallelTransport I p q u
  have hγ_on : IsGeodesicCurveOn I γ (Icc 0 1) :=
    (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_riemannianExp_smul p v)).mono
      (uniqueDiffOn_Icc zero_lt_one) (Set.subset_univ _)
  have hγ0 : γ 0 = p := by simp [γ]
  let W := geodesicParallelSection hγ_on zero_le_one (tangentSpaceCast I p (γ 0) u)
  have hpull : alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ X (γ r)) (Icc 0 1) 0 =
      leviCivitaConnection I M X (γ 0) (curveVelocity I γ 0) :=
    CovariantDerivative.alongCurveWithin_pullback (leviCivitaConnection I M) γ X
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
      (hasMFDerivAt_curveVelocity (((contMDiff_riemannianExp_hadamard p).comp (contDiff_id.smul
        contDiff_const).contMDiff).mdifferentiableAt (by simp))).hasMFDerivWithinAt
      ((contMDiff_hadamardGeodesicParallelTransport I p u).mdifferentiable one_ne_zero (γ 0))
  have hcongr_Ico : ∀ t ∈ Ico (0 : ℝ) 1, X (γ t) = W t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp only [W]; rw [geodesicParallelSection_apply_left hγ_on zero_le_one _]
      have hc : ∀ {y : M}, y = p → HEq (X y) u := fun hy ↦ by subst hy; simp [X]
      exact eq_of_heq ((hc hγ0).trans (TauCeti.heq_tangentSpaceCast hγ0.symm u).symm)
    · let σ : ℝ → M := fun s ↦ riemannianExp I M p (s • (t • v))
      have hσ_eq : ∀ s : ℝ, σ s = γ (t * s + 0) := fun s ↦ by simp [σ, γ, smul_smul, mul_comm]
      have hlog : hadamardLog I p (γ t) = t • v := hadamardLog_riemannianExp I p (t • v)
      have hσ_geo : IsGeodesicCurveOn I σ (Icc 0 1) := (isGeodesicCurveOn_univ.mpr
        (isGeodesicCurve_riemannianExp_smul p (t • v))).mono
          (uniqueDiffOn_Icc zero_lt_one) (Set.subset_univ _)
      have hγ_0t : IsGeodesicCurveOn I γ (Icc 0 t) :=
        hγ_on.mono (uniqueDiffOn_Icc ht_pos) (Icc_subset_Icc_right ht.2.le)
      have hmaps : MapsTo (fun s : ℝ ↦ t * s + 0) (Icc 0 1) (Icc 0 t) := fun s hs ↦
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hcongr := geodesicParallelTransport_congr zero_le_one hσ_geo
        (hγ_0t.comp_affine t 0 (uniqueDiffOn_Icc zero_lt_one) hmaps)
        (fun s _ ↦ hσ_eq s) (tangentSpaceCast I p (σ 0) u)
      have haff := geodesicParallelTransport_comp_zero_affine ht_pos hγ_0t hmaps
        (tangentSpaceCast I p (γ 0) u)
      have hW_sub : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableWithinAt ℝ
          (sectionCoord ℝ (F := E) γ W (γ s)) (Icc 0 t) s := fun s hs ↦
        differentiableWithinAt_sectionCoord γ W (((contMDiffOn_geodesicParallelSection hγ_on
          zero_le_one _).mono (Icc_subset_Icc_right ht.2.le) s hs).mdifferentiableWithinAt
            (by simp)) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
      have hpar_0t : ∀ s ∈ Icc (0 : ℝ) t,
          alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 t) s = 0 := fun s hs ↦ by
        have hs1 := Icc_subset_Icc_right ht.2.le hs
        rw [alongCurveWithin_subset _ γ W (Icc_subset_Icc_right ht.2.le)
          (uniqueDiffOn_Icc ht_pos s hs) (differentiableWithinAt_sectionCoord γ W
            ((contMDiffOn_geodesicParallelSection hγ_on zero_le_one _ s hs1).mdifferentiableWithinAt
              (by simp)) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)))
          ((mdifferentiableAt_extChartAt (mem_chart_source H (γ s))).comp_mdifferentiableWithinAt s
            (hγ_on.mdifferentiableOn s hs1)).differentiableWithinAt]
        exact alongCurveWithin_geodesicParallelSection hγ_on zero_le_one _ hs1
      have hWt : W t = geodesicParallelTransport hγ_0t ht_pos.le
          (tangentSpaceCast I p (γ 0) u) := by
        rw [geodesicParallelTransport_apply]
        exact eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ_0t ht_pos.le hW_sub
          hpar_0t (geodesicParallelSection_apply_left hγ_on zero_le_one _) ⟨ht_pos.le, le_rfl⟩
      have hpt_X : X (γ t) = tangentSpaceCast I (σ 1) (γ t)
          (geodesicParallelTransport hσ_geo zero_le_one (tangentSpaceCast I p (σ 0) u)) := by
        have hσ_log : (fun s : ℝ ↦ riemannianExp I M p (s • hadamardLog I p (γ t))) = σ :=
          funext fun s ↦ by simp only [σ, hlog]
        have hσ_log_geo : IsGeodesicCurveOn I
            (fun s ↦ riemannianExp I M p (s • hadamardLog I p (γ t))) (Icc 0 1) :=
          hσ_log ▸ hσ_geo
        rw [show X (γ t) = hadamardGeodesicParallelTransport I p (γ t) u from rfl,
          hadamardGeodesicParallelTransport_eq_geodesicParallelTransport I p (γ t) hσ_log_geo u]
        have heq_c : ∀ {f₁ f₂ : ℝ → M} (hf : f₁ = f₂) (hf₁ : IsGeodesicCurveOn I f₁ (Icc 0 1))
            (hf₂ : IsGeodesicCurveOn I f₂ (Icc 0 1)), tangentSpaceCast I (f₁ 1) (γ t)
              (geodesicParallelTransport hf₁ zero_le_one (tangentSpaceCast I p (f₁ 0) u)) =
            tangentSpaceCast I (f₂ 1) (γ t) (geodesicParallelTransport hf₂ zero_le_one
              (tangentSpaceCast I p (f₂ 0) u)) := fun hf hf₁ hf₂ ↦ by subst hf; rfl
        exact heq_c hσ_log hσ_log_geo hσ_geo
      have hW_cast : tangentSpaceCast I (γ t) ((γ ∘ fun s ↦ t * s + 0) 1) (W t) =
          geodesicParallelTransport (hγ_0t.comp_affine t 0 (uniqueDiffOn_Icc zero_lt_one) hmaps)
            zero_le_one (tangentSpaceCast I (γ 0) ((γ ∘ fun s ↦ t * s + 0) 0)
              (tangentSpaceCast I p (γ 0) u)) := by rw [hWt, ← haff]
      have hc1 : (γ ∘ fun s ↦ t * s + 0) 1 = γ t := by simp
      have hc0 : (γ ∘ fun s ↦ t * s + 0) 0 = γ 0 := by simp
      have hσ1 : σ 1 = (γ ∘ fun s ↦ t * s + 0) 1 := hσ_eq 1
      have hσ0 : σ 0 = (γ ∘ fun s ↦ t * s + 0) 0 := hσ_eq 0
      rw [hpt_X, ← tangentSpaceCast_trans' hσ1 hc1, hcongr, tangentSpaceCast_trans' (by simp [σ])
        hσ0, ← tangentSpaceCast_trans' hγ0.symm hc0.symm, ← hW_cast,
        tangentSpaceCast_trans' hc1.symm hc1, tangentSpaceCast_self']
  have hmem_Ico : Ico (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] 0 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio 1, Iio_mem_nhds zero_lt_one, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2.1, ht1⟩⟩
  have hzero : alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ X (γ r)) (Icc 0 1) 0 = 0 := by
    rw [CovariantDerivative.alongCurveWithin_congr (leviCivitaConnection I M) γ _
      (Filter.eventually_of_mem hmem_Ico hcongr_Ico) (hcongr_Ico 0 ⟨le_rfl, zero_lt_one⟩)]
    exact alongCurveWithin_geodesicParallelSection hγ_on zero_le_one _ ⟨le_rfl, zero_le_one⟩
  rw [hzero, show curveVelocity I γ 0 = tangentSpaceCast I p (γ 0) v from eq_of_heq
    ((heq_of_eq (TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero p v)).trans
      (TauCeti.heq_tangentSpaceCast hγ0.symm v).symm)] at hpull
  have hfinal : ∀ {q : M} (hq : q = p) (w : TangentSpace I q),
      HEq w v → leviCivitaConnection I M X q w = 0 → leviCivitaConnection I M X p v = 0 :=
    fun hq w hw hl ↦ by subst hq; obtain rfl := eq_of_heq hw; exact hl
  exact hfinal hγ0 (tangentSpaceCast I p (γ 0) v) (TauCeti.heq_tangentSpaceCast hγ0.symm v)
    hpull.symm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma dual_sum_repr {p : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (β : StrongDual ℝ (TangentSpace I p)) :
    β = ∑ i, β (b i) • (Riemannian.Tensor.rieszDual (I := I) p).symm (b i) := by
  ext v; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    rieszDual_symm_apply]
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hadamardDualParallelTransport_mvfderiv_basis (p : M) (f : M → ℝ) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I p)
    (fun x : M ↦ hadamardDualParallelTransport I p x (mvfderiv I f x)) = fun x ↦
      ∑ i, (inner ℝ (mgradient I f x) (hadamardGeodesicParallelTransport I p x (b i))) •
        (Riemannian.Tensor.rieszDual (I := I) p).symm (b i) := by
  intro b; funext x; conv_lhs => rw [dual_sum_repr b (hadamardDualParallelTransport I p x _)]
  congr 1; ext i; rw [hadamardDualParallelTransport_apply, ← inner_mgradient]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma contMDiff_mgradient_one {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ContMDiff I I.tangent 1
      (fun x : M ↦ (TotalSpace.mk' E x (mgradient I f x) : TangentBundle I M)) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (m := (1 : ℕ∞ω) + 1) (n := ∞) (by simp)
  exact TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M]
  [SimplyConnectedSpace M] [CompleteSpace M] [IsHadamardManifold I M] in
private lemma contMDiff_inner_bundle_one {V W : Π x : M, TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun x : M ↦ (TotalSpace.mk' E x (V x) : TangentBundle I M)))
    (hW : ContMDiff I I.tangent 1 (fun x : M ↦ (TotalSpace.mk' E x (W x) : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ) 1 (fun x : M ↦ inner ℝ (V x) (W x)) := by
  let _ : IsContMDiffRiemannianBundle I (1 : ℕ∞ω) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ContMDiff.inner_bundle (IB := I) (n := (1 : ℕ∞ω)) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (b := id) hV hW

variable (I) in
/-- **`C^1` `Q`-gradient**: if `f` is `C^2`, `df(x) ∈ interior (effDom (Q x))` everywhere, and
`α ↦ extVal (Q x₀ α)` is `C^2` on `interior (effDom (Q x₀))`, then `qGradient I Q f` is `C^1`. -/
theorem contMDiff_qGradient (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hdom : ∀ x : M, mvfderiv I f x ∈ interior (effDom (Q x)))
    {x₀ : M} (hQ2 : ContDiffOn ℝ 2 (fun α ↦ extVal (Q x₀ α)) (interior (effDom (Q x₀)))) :
    ContMDiff I I.tangent 1
      (fun x : M ↦ (TotalSpace.mk' E x (qGradient I Q f x) : TangentBundle I M)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  let evalLM : StrongDual ℝ (StrongDual ℝ (TangentSpace I x₀)) →ₗ[ℝ] TangentSpace I x₀ :=
    { toFun := fun L ↦ (Module.evalEquiv ℝ (TangentSpace I x₀)).symm (L.toLinearMap.comp
        (LinearMap.toContinuousLinearMap : Module.Dual ℝ _ ≃ₗ[ℝ] StrongDual ℝ _).toLinearMap)
      map_add' := fun _ _ ↦ by simp [LinearMap.add_comp]
      map_smul' := fun _ _ ↦ by simp [LinearMap.smul_comp] }
  have hqdt_c1 : ContDiffOn ℝ 1 (qDualTangent (Q x₀)) (interior (effDom (Q x₀))) := by
    rw [show qDualTangent (Q x₀) = fun α ↦ evalLM.toContinuousLinearMap
        (fderiv ℝ (fun γ ↦ extVal (Q x₀ γ)) α) from funext fun α ↦ qDualTangent_def (Q x₀) α]
    exact evalLM.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hQ2.fderiv_of_isOpen isOpen_interior (by norm_num))
  let β : M → StrongDual ℝ (TangentSpace I x₀) :=
    fun x ↦ hadamardDualParallelTransport I x₀ x (mvfderiv I f x)
  have hE : ∀ i, ContMDiff I I.tangent 1 (fun x : M ↦ (TotalSpace.mk' E x
      (hadamardGeodesicParallelTransport I x₀ x (b i)) : TangentBundle I M)) :=
    fun i ↦ contMDiff_hadamardGeodesicParallelTransport I x₀ (b i)
  have hβ_c1 : ContMDiff I 𝓘(ℝ, StrongDual ℝ (TangentSpace I x₀)) 1 β := by
    dsimp only [β]; rw [hadamardDualParallelTransport_mvfderiv_basis x₀ f]
    exact ContMDiff.sum fun i _ ↦
      (contMDiff_inner_bundle_one (contMDiff_mgradient_one hf) (hE i)).smul contMDiff_const
  have hβ_mem : ∀ x : M, β x ∈ interior (effDom (Q x₀)) := fun x ↦ by
    let T := hadamardDualParallelTransport I x₀ x
    have heq : effDom (Q x) = T.toContinuousLinearEquiv.toHomeomorph ⁻¹' effDom (Q x₀) := by
      ext γ; simp [T, Q.map_hadamardDualParallelTransport x₀ x γ]
    have hx := hdom x
    rwa [heq, ← T.toContinuousLinearEquiv.toHomeomorph.preimage_interior, Set.mem_preimage] at hx
  have hw_c1 := hqdt_c1.contMDiffOn.comp_contMDiff hβ_c1 hβ_mem
  have hsum : ContMDiff I I.tangent 1 (fun x : M ↦ (TotalSpace.mk' E x
      (∑ i, ⟪b i, qDualTangent (Q x₀) (β x)⟫_ℝ •
        hadamardGeodesicParallelTransport I x₀ x (b i)) : TangentBundle I M)) :=
    ContMDiff.sum_section (s := Finset.univ) fun i _ ↦
      ((innerSL ℝ (b i)).contDiff.contMDiff.comp hw_c1).smul_section (hE i)
  refine hsum.congr fun x ↦ congrArg (TotalSpace.mk' E x) ?_
  rw [qGradient_def, qDualTangent_hadamardDualParallelTransport Q x₀ x _ (hdom x)]
  conv_lhs => rw [← b.sum_repr' (qDualTangent (Q x₀) _)]
  dsimp only [β]; simp only [map_sum, map_smul]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma hessian_finset_sum_right {ι : Type*} (s : Finset ι) (f : M → ℝ) (p : M)
    (v : TangentSpace I p) (c : ι → ℝ) (w : ι → TangentSpace I p) :
    TauCeti.Manifold.hessian I f p v (∑ i ∈ s, c i • w i) =
      ∑ i ∈ s, c i * TauCeti.Manifold.hessian I f p v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, TauCeti.Manifold.hessian_zero_right]
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk,
      TauCeti.Manifold.hessian_add_right, TauCeti.Manifold.hessian_smul_right, ih]

variable (I) in
/-- **Chain rule along curves within `s` (`lem:dFdf`)**: if `f` is `C^2`, `x` has velocity `v`
within `s` at `t₀`, and `df(x t₀) ∈ interior (effDom (Q (x t₀)))`, then `extVal (Q (x t) (df))`
has derivative within `s` at `t₀` equal to `hessian I f (x t₀) v (qGradient I Q f (x t₀))`. -/
theorem hasDerivWithinAt_holonomyObjective_mvfderiv (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {x : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    {v : TangentSpace I (x t₀)} (hs : UniqueDiffWithinAt ℝ s t₀)
    (hx : HasMFDerivWithinAt 𝓘(ℝ) I x s t₀ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v))
    (hdom : mvfderiv I f (x t₀) ∈ interior (effDom (Q (x t₀)))) :
    HasDerivWithinAt (fun t : ℝ ↦ extVal (Q (x t) (mvfderiv I f (x t))))
      (TauCeti.Manifold.hessian I f (x t₀) v (qGradient I Q f (x t₀))) s t₀ := by
  let p := x t₀; let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let β : ℝ → StrongDual ℝ (TangentSpace I p) :=
    fun t ↦ hadamardDualParallelTransport I p (x t) (mvfderiv I f (x t))
  have hQ_eq : (fun t : ℝ ↦ extVal (Q (x t) (mvfderiv I f (x t)))) = fun t ↦ extVal (Q p (β t)) :=
    funext fun t ↦ congrArg extVal
      (Q.map_hadamardDualParallelTransport p (x t) (mvfderiv I f (x t)))
  have hβ_t0 : β t₀ = mvfderiv I f p := by simp [β, p]
  have hgrad_md := (contMDiff_mgradient_one hf).mdifferentiable one_ne_zero p
  have hx_md := hx.mdifferentiableWithinAt
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hV_coord := differentiableWithinAt_sectionCoord x (fun t ↦ mgradient I f (x t))
    (hgrad_md.comp_mdifferentiableWithinAt t₀ hx_md) hbase
  have hcomp_deriv : ∀ i, HasDerivWithinAt
      (fun t ↦ inner ℝ (mgradient I f (x t)) (hadamardGeodesicParallelTransport I p (x t) (b i)))
      (TauCeti.Manifold.hessian I f p v (b i)) s t₀ := fun i ↦ by
    let Ei : ∀ q : M, TangentSpace I q := fun q ↦ hadamardGeodesicParallelTransport I p q (b i)
    have hE_md := (contMDiff_hadamardGeodesicParallelTransport I p (b i)).mdifferentiable
      one_ne_zero p
    have hinner :=
      (isMetricCompatible_leviCivitaConnection I).hasDerivWithinAt_inner_alongCurveWithin
        hx_md hV_coord (differentiableWithinAt_sectionCoord x (fun t ↦ Ei (x t))
          (hE_md.comp_mdifferentiableWithinAt t₀ hx_md) hbase)
    rw [CovariantDerivative.alongCurveWithin_pullback _ x (mgradient I f) hs hx hgrad_md,
      CovariantDerivative.alongCurveWithin_pullback _ x Ei hs hx hE_md,
      leviCivitaConnection_hadamardGeodesicParallelTransport_self I p (b i) v,
      inner_zero_right, add_zero] at hinner
    change HasDerivWithinAt (fun t ↦ inner ℝ (mgradient I f (x t)) (Ei (x t)))
      (TauCeti.Manifold.hessian I f p v (b i)) s t₀
    rwa [show Ei (x t₀) = b i by simp [Ei, p], ← TauCeti.Manifold.hessian_def] at hinner
  let β' : StrongDual ℝ (TangentSpace I p) :=
    ∑ i, TauCeti.Manifold.hessian I f p v (b i) •
      (Riemannian.Tensor.rieszDual (I := I) p).symm (b i)
  have hβ_deriv : HasDerivWithinAt β β' s t₀ := by
    have hβ_eq : β = fun t ↦ ∑ i,
        (inner ℝ (mgradient I f (x t)) (hadamardGeodesicParallelTransport I p (x t) (b i))) •
          (Riemannian.Tensor.rieszDual (I := I) p).symm (b i) :=
      congrArg (fun g ↦ g ∘ x) (hadamardDualParallelTransport_mvfderiv_basis p f)
    rw [hβ_eq]; exact HasDerivWithinAt.fun_sum fun i _ ↦ (hcomp_deriv i).smul_const _
  have hQ_diff : DifferentiableAt ℝ (fun γ ↦ extVal (Q p γ)) (β t₀) := by
    rw [hβ_t0]; exact Q.q3_diff p (mvfderiv I f p) hdom
  have hchain := hQ_diff.hasFDerivAt.comp_hasDerivWithinAt t₀ hβ_deriv
  rw [hβ_t0] at hchain
  have hval_eq : fderiv ℝ (fun γ ↦ extVal (Q p γ)) (mvfderiv I f p) β' =
      TauCeti.Manifold.hessian I f p v (qGradient I Q f p) := by
    rw [← apply_qDualTangent (Q p) (mvfderiv I f p) β', ← qGradient_def I Q f p]
    simp only [β', FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, rieszDual_symm_apply]
    conv_rhs => rw [← b.sum_repr' (qGradient I Q f p), hessian_finset_sum_right]
    simp only [mul_comm]
  rw [hval_eq] at hchain; rwa [hQ_eq]

variable (I) in
/-- **Chain rule along curves (`lem:dFdf`)**: full-derivative specialization of
`hasDerivWithinAt_holonomyObjective_mvfderiv`. -/
theorem hasDerivAt_holonomyObjective_mvfderiv (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {x : ℝ → M} {t₀ : ℝ} {v : TangentSpace I (x t₀)}
    (hx : HasMFDerivAt 𝓘(ℝ) I x t₀ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v))
    (hdom : mvfderiv I f (x t₀) ∈ interior (effDom (Q (x t₀)))) :
    HasDerivAt (fun t : ℝ ↦ extVal (Q (x t) (mvfderiv I f (x t))))
      (TauCeti.Manifold.hessian I f (x t₀) v (qGradient I Q f (x t₀))) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_holonomyObjective_mvfderiv I Q hf
    uniqueDiffWithinAt_univ hx.hasMFDerivWithinAt hdom)

end HadamardQGradient

/-! ### 4. Concrete Euclidean witnesses and sharpness -/

section Witnesses

private lemma norm_sq_convex_comb_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : V) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm v u, show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

private lemma hasFDerivAt_halfNormSq_real {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : V) :
    HasFDerivAt (fun y : V ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
  convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)) using 1
  ext v; simp [smul_eq_mul]

private lemma hasFDerivAt_halfNormSq_iso {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (e : W ≃ₗᵢ[ℝ] V) (α : W) :
    HasFDerivAt (fun β : W ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2)
      ((innerSL ℝ (e α)).comp e.toLinearIsometry.toContinuousLinearMap) α := by
  convert (hasFDerivAt_halfNormSq_real (e α)).comp α
    e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt using 1; ext β; simp [e.norm_map]

private lemma isRealSmooth_halfNormSq_iso {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (e : W ≃ₗᵢ[ℝ] V) :
    IsRealSmooth 1 (fun β : W ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) := by
  refine ⟨fun α ↦ (hasFDerivAt_halfNormSq_iso e α).differentiableAt, fun α β ↦ ?_⟩
  rw [(hasFDerivAt_halfNormSq_iso e α).fderiv, (hasFDerivAt_halfNormSq_iso e β).fderiv,
    ← ContinuousLinearMap.sub_comp, opNorm_comp_linearIsometryEquiv, ← map_sub, one_mul,
    ← e.norm_map (α - β)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [innerSL_apply_apply, Real.norm_eq_abs, ← map_sub]
  exact norm_inner_le_norm (𝕜 := ℝ) (e (α - β)) v

private lemma mgradient_half_norm_sq_model_space' {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (x : V) :
    mgradient 𝓘(ℝ, V) (fun y : V ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  rw [mgradient_eq_gradient_of_eq rfl]
  change (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fun y : V ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x) = x
  rw [(hasFDerivAt_halfNormSq_real x).fderiv, show innerSL ℝ x = InnerProductSpace.toDual ℝ V x from
    by ext y; simp [InnerProductSpace.toDual_apply_apply],
    (InnerProductSpace.toDual ℝ V).symm_apply_apply]

/-- Non-degenerate positive witness on `EuclideanSpace ℝ (Fin 2)` for `IsRealSmooth`, `IsExtSmooth`,
`IsGeodesicallyConvex`, `HolonomyConvexObjective`, `IsSmooth`, `contMDiff_qGradient`,
`qObjectiveRay`, and `hasDerivAt_holonomyObjective_mvfderiv` at a nonzero point. -/
theorem euclideanSpace_fin_two_holonomy_witness :
    let E := EuclideanSpace ℝ (Fin 2); let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let fext : E → WithTop ℝ := fun x ↦ (f x : WithTop ℝ)
    let x₀ : E := EuclideanSpace.single 0 (1 : ℝ); let γ : ℝ → E := fun t ↦ (1 - t) • x₀
    IsRealSmooth 1 f ∧ IsExtSmooth 1 fext ∧ IsGeodesicallyConvex 𝓘(ℝ, E) f ∧
      realBregmanDiv f x₀ 0 = 1 / 2 ∧ ∃ Q : HolonomyConvexObjective 𝓘(ℝ, E) E,
        (∀ y α, Q y α = (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) : WithTop ℝ)) ∧ Q.IsSmooth 1 ∧
        (∀ y, mvfderiv 𝓘(ℝ, E) f y ∈ interior (effDom (Q y))) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun y : E ↦
          (TotalSpace.mk' E y (qGradient 𝓘(ℝ, E) Q f y) : TangentBundle 𝓘(ℝ, E) E)) ∧
        (∀ y, qGradient 𝓘(ℝ, E) Q f y = y) ∧
        qObjectiveRay 𝓘(ℝ, E) Q ⟦⟨0, x₀⟩⟧ = ((1 / 2 : ℝ) : WithTop ℝ) ∧
        HasDerivAt (fun t : ℝ ↦ extVal (Q (γ t) (mvfderiv 𝓘(ℝ, E) f (γ t)))) (-1) 0 := by
  intro E f fext x₀ γ
  have hx₀ : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hf_real : IsRealSmooth 1 f := isRealSmooth_halfNormSq_iso (LinearIsometryEquiv.refl ℝ E)
  have hf_ext : IsExtSmooth 1 fext := ⟨fun _ ↦ WithTop.coe_ne_top, by simpa [fext] using hf_real⟩
  have hf_conv : IsGeodesicallyConvex 𝓘(ℝ, E) f := fun p v ↦ ⟨convex_univ, fun s _ t _ a b ha hb
    hab ↦ by
      dsimp only [f]; simp only [smul_eq_mul, TauCeti.Manifold.riemannianExp_model_space, map_smul]
      rw [show p + (a * s + b * t) • NormedSpace.fromTangentSpace p v =
          a • (p + s • NormedSpace.fromTangentSpace p v) +
            b • (p + t • NormedSpace.fromTangentSpace p v) by
        rw [smul_add, smul_add, smul_smul, smul_smul]; module_nf; rw [hab, one_smul]]
      linarith [norm_sq_convex_comb_le ha hb hab
        (p + s • NormedSpace.fromTangentSpace p v) (p + t • NormedSpace.fromTangentSpace p v)]⟩
  have hbreg : realBregmanDiv f x₀ 0 = 1 / 2 := by
    rw [realBregmanDiv_def, (hasFDerivAt_halfNormSq_real (0 : E)).fderiv]; simp [f, hx₀]
  let Q : HolonomyConvexObjective 𝓘(ℝ, E) E :=
    { toFun := fun _ α ↦ (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) : WithTop ℝ)
      q1_lsc := fun _ ↦ (lowerSemicontinuous_withTop_iff _).mpr fun c ↦ by
        convert isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const using 1
        · ext α; exact WithTop.coe_le_coe
      q1_convex := fun x p hp q hq a b ha hb hab ↦ by
        let R := Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) x
        simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
        rw [← R.norm_map, map_add, map_smul, map_smul]
        rw [← R.norm_map p.1] at hp; rw [← R.norm_map q.1] at hq
        linarith [norm_sq_convex_comb_le ha hb hab (R p.1) (R q.1),
          mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
      q2_holonomy := fun c α ↦ by rw [(piecewiseDualParallelTransport 𝓘(ℝ, E) c).norm_map]
      q3_dom_nonempty := fun x ↦ by
        rw [show effDom _ = Set.univ from Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top,
          interior_univ]; exact ⟨0, trivial⟩
      q3_diff := fun x α _ ↦ (hasFDerivAt_halfNormSq_iso
        (Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) x) α).differentiableAt.congr_of_eventuallyEq
          (Eventually.of_forall fun β ↦ extVal_coe _) }
  have hQ0 : (fun α : StrongDual ℝ (TangentSpace 𝓘(ℝ, E) (0 : E)) ↦ extVal (Q (0 : E) α)) =
      fun α ↦ (1 / 2 : ℝ) * ‖α‖ ^ 2 := funext fun α ↦ extVal_coe _
  have hQ_smooth : Q.IsSmooth 1 := (Q.isSmooth_iff_at_point 1 (0 : E)).mpr
    ⟨fun _ ↦ WithTop.coe_ne_top, by
      rw [hQ0]; exact isRealSmooth_halfNormSq_iso (Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) _)⟩
  have hdom : ∀ y, mvfderiv 𝓘(ℝ, E) f y ∈ interior (effDom (Q y)) := fun y ↦ by
    rw [show effDom _ = Set.univ from Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top]; simp
  have hf_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))).of_le le_top
  have hQ2 : ContDiffOn ℝ 2 (fun α ↦ extVal (Q (0 : E) α)) (interior (effDom (Q (0 : E)))) := by
    let R := Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) (0 : E)
    rw [hQ0, show (fun α ↦ (1 / 2 : ℝ) * ‖α‖ ^ 2) = (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∘ R from
      funext fun α ↦ by simp [R.norm_map]]
    exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).comp
      R.toLinearIsometry.toContinuousLinearMap.contDiff).contDiffOn
  have hqgrad_eq : ∀ y, qGradient 𝓘(ℝ, E) Q f y = y := fun y ↦ by
    change qGradient 𝓘(ℝ, E) Q f y = (NormedSpace.fromTangentSpace y).symm y
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro β
    rw [apply_qGradient, show (fun δ ↦ extVal (Q y δ)) = fun δ ↦ (1 / 2 : ℝ) * ‖δ‖ ^ 2 from
        funext fun δ ↦ extVal_coe _, (hasFDerivAt_halfNormSq_iso
        (Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) y) (mvfderiv 𝓘(ℝ, E) f y)).fderiv,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Riemannian.Tensor.inner_rieszDual, ← mgradient_def, show mgradient 𝓘(ℝ, E) f y =
        (NormedSpace.fromTangentSpace y).symm y from mgradient_half_norm_sq_model_space' y]
  have hray : qObjectiveRay 𝓘(ℝ, E) Q ⟦⟨(0 : E), x₀⟩⟧ = ((1 / 2 : ℝ) : WithTop ℝ) := by
    rw [qObjectiveRay_mk]
    have h0 : ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm x₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; change inner ℝ x₀ x₀ = 1
      rw [real_inner_self_eq_norm_sq, hx₀, one_pow]
    change (((1 / 2 : ℝ) * ‖(Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) (0 : E)).symm
      ((NormedSpace.fromTangentSpace (0 : E)).symm x₀)‖ ^ 2 : ℝ) : WithTop ℝ) = _
    rw [(Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) (0 : E)).symm.norm_map, h0]; norm_num
  have hγ_mf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((NormedSpace.fromTangentSpace (γ 0)).symm (-x₀))) := by
    have hγ_d : HasDerivAt γ (-x₀) 0 := by
      simpa [γ] using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const x₀
    exact (hasMFDerivAt_iff_hasFDerivAt).mpr hγ_d.hasFDerivAt
  have hchain := hasDerivAt_holonomyObjective_mvfderiv 𝓘(ℝ, E) Q hf_c2 hγ_mf (hdom (γ 0))
  have hhess : TauCeti.Manifold.hessian 𝓘(ℝ, E) f (γ 0)
      ((NormedSpace.fromTangentSpace (γ 0)).symm (-x₀)) (qGradient 𝓘(ℝ, E) Q f (γ 0)) = -1 := by
    rw [TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space (by
        rw [show gradient f = id from funext fun y ↦
          (mgradient_eq_gradient_of_eq rfl f y).symm.trans (mgradient_half_norm_sq_model_space' y)]
        exact differentiableAt_id),
      iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ f) (γ 0)
      (NormedSpace.fromTangentSpace (γ 0) ((NormedSpace.fromTangentSpace (γ 0)).symm (-x₀)))
      (NormedSpace.fromTangentSpace (γ 0) (qGradient 𝓘(ℝ, E) Q f (γ 0))) = -1
    rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply, hqgrad_eq,
      show γ 0 = x₀ by simp [γ], show fderiv ℝ f = innerSL ℝ from funext fun y ↦
        (hasFDerivAt_halfNormSq_real y).fderiv, ContinuousLinearMap.fderiv, innerSL_apply_apply,
      inner_neg_left, real_inner_self_eq_norm_sq, hx₀]; norm_num
  rw [hhess] at hchain
  exact ⟨hf_real, hf_ext, hf_conv, hbreg, Q, fun _ _ ↦ rfl, hQ_smooth, hdom,
    contMDiff_qGradient 𝓘(ℝ, E) Q hf_c2 hdom hQ2, hqgrad_eq, hray, hchain⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `-‖x‖^2` is not geodesically convex. -/
theorem not_isGeodesicallyConvex_neg_norm_sq_fin_two :
    ¬ IsGeodesicallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2) := by
  intro h; let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hx₀ : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hineq := (h (0 : EuclideanSpace ℝ (Fin 2)) ((NormedSpace.fromTangentSpace (0 :
      EuclideanSpace ℝ (Fin 2))).symm x₀)).2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hineq
  rw [TauCeti.Manifold.riemannianExp_model_space, TauCeti.Manifold.riemannianExp_model_space,
    TauCeti.Manifold.riemannianExp_model_space,
    show ((1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) = 0 by norm_num, zero_smul] at hineq
  change -‖(0 : EuclideanSpace ℝ (Fin 2)) + 0‖ ^ 2 ≤
    1 / 2 * -‖(0 : EuclideanSpace ℝ (Fin 2)) + ((-1 : ℝ) • x₀)‖ ^ 2 +
      1 / 2 * -‖(0 : EuclideanSpace ℝ (Fin 2)) + ((1 : ℝ) • x₀)‖ ^ 2 at hineq
  rw [add_zero, zero_add, zero_add, norm_zero, neg_one_smul, norm_neg, one_smul, hx₀] at hineq
  norm_num at hineq

/-- Sharpness of `L = 1` for `IsRealSmooth`: `(1 / 2) * ‖x‖^2` fails for `L < 1`. -/
theorem not_isRealSmooth_half_norm_sq_of_lt_one {L : ℝ} (hL : L < 1) :
    ¬ IsRealSmooth L (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro h; let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hx₀ : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hbound := h.2 x₀ 0
  rw [(hasFDerivAt_halfNormSq_real x₀).fderiv, (hasFDerivAt_halfNormSq_real (0 : _)).fderiv,
    map_zero, sub_zero, sub_zero, hx₀, mul_one] at hbound
  linarith [show (1 : ℝ) ≤ ‖innerSL ℝ x₀‖ by simp [hx₀]]

/-- Concrete non-smoothness witness at `L = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isRealSmooth_zero_half_norm_sq_fin_two :
    ¬ IsRealSmooth (0 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
  not_isRealSmooth_half_norm_sq_of_lt_one zero_lt_one

/-- Sharpness of `L = 1` for `IsExtSmooth` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isExtSmooth_half_norm_sq_of_lt_one {L : ℝ} (hL : L < 1) : ¬ IsExtSmooth L
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : WithTop ℝ)) :=
  fun h ↦ not_isRealSmooth_half_norm_sq_of_lt_one hL (by simpa only [extVal_coe] using h.2)
end Witnesses
end Optimization
