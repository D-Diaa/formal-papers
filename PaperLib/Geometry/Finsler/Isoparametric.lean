module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Weighted Divergence, Mean-Curvature Comparison, and Isoparametric Calculus

Manifold-level differential-geometric infrastructure for Finsler and weighted-volume isoparametric
hypersurfaces on smooth Riemannian manifolds `(M, I, g)`.

## Main declarations

- Weighted divergence & mean curvature: `TauCeti.Manifold.densityDivergence`,
  `TauCeti.Manifold.densityDivergence_eq_div_smul`, `TauCeti.Manifold.riemannianMeanCurvature`,
  `TauCeti.Manifold.weightedMeanCurvature`,
  `TauCeti.Manifold.riemannianMeanCurvature_eq_of_eq_on_orth`.
- Tangential divergence & comparison formulas: `TauCeti.Manifold.tangentialDivergence`,
  `TauCeti.Manifold.tangentialDivergence_eq_sum_orthonormalBasis`,
  `TauCeti.Manifold.inner_leviCivitaConnection_self_eq_zero_of_norm_eq_one`,
  `TauCeti.Manifold.divergence_eq_tangentialDivergence_sub_of_orthogonal`,
  `TauCeti.Manifold.tangentialDivergence_eq_divergence_of_geodesicNormal_of_orthogonal`,
  `TauCeti.Manifold.reducedMeanCurvatureCorrection`,
  `TauCeti.Manifold.weightedMeanCurvature_eq_reduced`,
  `TauCeti.Manifold.generalMeanCurvatureCorrection`,
  `TauCeti.Manifold.mul_weightedMeanCurvature_eq_general`,
  `TauCeti.Manifold.generalMeanCurvatureCorrection_eq_mul_reduced`,
  `TauCeti.Manifold.integral_firstVariation_meanCurvature_eq`.
- Transnormal & isoparametric calculus: `TauCeti.Manifold.finslerLaplacian`,
  `TauCeti.Manifold.IsFinslerTransnormalOn`, `TauCeti.Manifold.IsFinslerIsoparametricOn`,
  `TauCeti.Manifold.IsRiemannianTransnormalOn`, `TauCeti.Manifold.IsRiemannianIsoparametricOn`,
  `TauCeti.Manifold.mvfderiv_eq_zero_of_const_on_levelSet`,
  `TauCeti.Manifold.finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature`,
  `TauCeti.Manifold.isFinslerIsoparametricOn_iff_const_meanCurvature`,
  `TauCeti.Manifold.finslerLaplacian_comp`, `TauCeti.Manifold.IsFinslerIsoparametricOn.comp`,
  `TauCeti.Manifold.leviCivitaConnection_unitNormal_self_eq_zero_of_isRiemannianTransnormalOn`.
- Witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `TauCeti.Manifold.isRiemannianIsoparametricOn_norm_sq_euclideanTwo`,
  `TauCeti.Manifold.not_isRiemannianTransnormalOn_anisotropic_euclideanTwo`,
  `TauCeti.Manifold.mul_weightedMeanCurvature_eq_general_nonGeodesic_euclideanTwo`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter MeasureTheory Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Weighted Divergence and Weighted Mean Curvature -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Chain rule for a scalar composition `g ∘ f` along a tangent vector `v`. -/
theorem mvfderiv_comp_real {g : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hg : DifferentiableAt ℝ g (f x)) (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I (g ∘ f) x v = deriv g (f x) * mvfderiv I f x v := by
  rw [mvfderiv_comp_apply_of_differentiableAt (I := I) hg hf v, hg.hasDerivAt.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

private theorem inner_tangentialPart_eq_zero [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : M} {u v : TangentSpace I x} (hv : ‖v‖ = 1) :
    inner ℝ (u - inner ℝ u v • v) v = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
    sub_self]

/-- Directional derivative of `log ∘ ρ` when `ρ` is differentiable and nonzero at `x`. -/
theorem mvfderiv_log_apply {ρ : M → ℝ} {x : M} (hρ0 : ρ x ≠ 0)
    (hρ : MDiffAt ρ x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.log (ρ y)) x v = (ρ x)⁻¹ * mvfderiv I ρ x v := by
  simpa only [Function.comp_def, Real.deriv_log] using
    mvfderiv_comp_real (Real.differentiableAt_log hρ0) hρ v
end Helpers

section WeightedDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivitaConnection_congr_of_eventuallyEq
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (heq : ∀ᶠ y in 𝓝 x, X y = Y y) :
    leviCivitaConnection I M X x = leviCivitaConnection I M Y x := by
  have hT : (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      fun y ↦ (⟨y, X y⟩ : TangentBundle I M) :=
    heq.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy.symm
  exact (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hX (hX.congr_of_eventuallyEq hT) Filter.univ_mem heq

private theorem divergence_congr_of_eventuallyEq {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (heq : ∀ᶠ y in 𝓝 x, X y = Y y) :
    divergence I X x = divergence I Y x := by
  rw [divergence_def, divergence_def, leviCivitaConnection_congr_of_eventuallyEq hX heq]

variable (I) in
/-- **Weighted divergence** of `X` with respect to ambient density ratio `ρ`:
`div_ρ X = div X + X(log ρ)`. -/
def densityDivergence (ρ : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  divergence I X x + mvfderiv I (fun y ↦ Real.log (ρ y)) x (X x)

theorem densityDivergence_def (ρ : M → ℝ) (X : Π x : M, TangentSpace I x) :
    densityDivergence I ρ X =
      fun x ↦ divergence I X x + mvfderiv I (fun y ↦ Real.log (ρ y)) x (X x) := by
  funext x; rw [densityDivergence]

@[grind =]
theorem densityDivergence_apply (ρ : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) :
    densityDivergence I ρ X x =
      divergence I X x + mvfderiv I (fun y ↦ Real.log (ρ y)) x (X x) := by
  rw [densityDivergence]

@[simp, grind =]
theorem densityDivergence_zero (ρ : M → ℝ) (x : M) : densityDivergence I ρ 0 x = 0 := by
  rw [densityDivergence_apply, divergence_zero, Pi.zero_apply, map_zero, add_zero]

@[simp, grind =]
theorem densityDivergence_one (X : Π x : M, TangentSpace I x) (x : M) :
    densityDivergence I (fun _ ↦ 1) X x = divergence I X x := by
  rw [densityDivergence_apply, show (fun _ : M ↦ Real.log (1 : ℝ)) = fun _ ↦ (0 : ℝ) by
    funext _; simp, mvfderiv_const, zero_apply, add_zero]

/-- Weighted divergence is determined by the germ of a differentiable vector field at `x`. -/
theorem densityDivergence_congr_of_eventuallyEq {ρ : M → ℝ}
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (heq : ∀ᶠ y in 𝓝 x, X y = Y y) :
    densityDivergence I ρ X x = densityDivergence I ρ Y x := by
  rw [densityDivergence_apply, densityDivergence_apply,
    divergence_congr_of_eventuallyEq hX heq, heq.self_of_nhds]

/-- Explicit quotient formula `div_ρ X = div X + ρ⁻¹ X(ρ)` for positive differentiable `ρ`. -/
theorem densityDivergence_eq_divergence_add_inv_mul {ρ : M → ℝ}
    (X : Π x : M, TangentSpace I x) {x : M} (hρ_pos : 0 < ρ x) (hρ : MDiffAt ρ x) :
    densityDivergence I ρ X x = divergence I X x + (ρ x)⁻¹ * mvfderiv I ρ x (X x) := by
  rw [densityDivergence_apply, mvfderiv_log_apply hρ_pos.ne' hρ]

/-- **Weighted-divergence product identity**: `ρ(x) * div_ρ X(x) = div(ρ • X)(x)`. -/
theorem densityDivergence_eq_div_smul {ρ : M → ℝ} {X : Π x : M, TangentSpace I x} {x : M}
    (hρ_pos : 0 < ρ x) (hρ : MDiffAt ρ x) (hX : MDiffAt (T% X) x) :
    ρ x * densityDivergence I ρ X x = divergence I (ρ • X) x := by
  rw [densityDivergence_eq_divergence_add_inv_mul X hρ_pos hρ,
    divergence_smul_function I ρ X x hρ hX]
  field_simp [hρ_pos.ne']

/-- Weighted divergence is additive on differentiable vector fields. -/
theorem densityDivergence_add (ρ : M → ℝ) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    densityDivergence I ρ (X + Y) x =
      densityDivergence I ρ X x + densityDivergence I ρ Y x := by
  rw [densityDivergence_apply, densityDivergence_apply, densityDivergence_apply,
    divergence_add I X Y x hX hY, Pi.add_apply, map_add]; ring

/-- Weighted divergence commutes with real scalar multiplication on differentiable fields. -/
theorem densityDivergence_const_smul (ρ : M → ℝ) (c : ℝ) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    densityDivergence I ρ (c • X) x = c * densityDivergence I ρ X x := by
  rw [densityDivergence_apply, densityDivergence_apply, divergence_smul I c X x hX,
    Pi.smul_apply, map_smul, smul_eq_mul]; ring

/-- **Product rule for weighted divergence**: `div_ρ(f • X) = f * div_ρ X + df(X)`. -/
theorem densityDivergence_smul_function (ρ : M → ℝ) {f : M → ℝ}
    {X : Π x : M, TangentSpace I x} {x : M} (hf : MDiffAt f x) (hX : MDiffAt (T% X) x) :
    densityDivergence I ρ (f • X) x =
      f x * densityDivergence I ρ X x + mvfderiv I f x (X x) := by
  rw [densityDivergence_apply, densityDivergence_apply,
    divergence_smul_function I f X x hf hX, show (f • X) x = f x • X x from rfl, map_smul,
    smul_eq_mul]; ring

/-- Multiplying a positive differentiable density `ρ` by a positive constant leaves `div_ρ`
unchanged. -/
theorem densityDivergence_const_mul_density {c : ℝ} (hc : 0 < c) {ρ : M → ℝ}
    (X : Π x : M, TangentSpace I x) {x : M} (hρ_pos : 0 < ρ x) (hρ : MDiffAt ρ x) :
    densityDivergence I (fun y ↦ c * ρ y) X x = densityDivergence I ρ X x := by
  have hcρ : MDiffAt (fun y ↦ c * ρ y) x := mdifferentiableAt_const.mul hρ
  rw [densityDivergence_eq_divergence_add_inv_mul X (mul_pos hc hρ_pos) hcρ,
    densityDivergence_eq_divergence_add_inv_mul X hρ_pos hρ,
    show mvfderiv I (fun y ↦ c * ρ y) x (X x) = c * mvfderiv I ρ x (X x) by
      rw [show (fun y ↦ c * ρ y) = c • ρ from rfl, mvfderiv_const_smul_field, smul_apply,
        smul_eq_mul]]
  field_simp [hc.ne', hρ_pos.ne']

variable (I) in
/-- **Riemannian unnormalized mean curvature** of a hypersurface with unit normal `nBar`:
`H_α = -div_α nBar`. -/
def riemannianMeanCurvature (nBar : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  -divergence I nBar x

theorem riemannianMeanCurvature_def (nBar : Π x : M, TangentSpace I x) :
    riemannianMeanCurvature I nBar = fun x ↦ -divergence I nBar x := by
  funext x; rw [riemannianMeanCurvature]

@[grind =]
theorem riemannianMeanCurvature_apply (nBar : Π x : M, TangentSpace I x) (x : M) :
    riemannianMeanCurvature I nBar x = -divergence I nBar x := by
  rw [riemannianMeanCurvature]

@[simp, grind =]
theorem riemannianMeanCurvature_zero (x : M) : riemannianMeanCurvature I 0 x = 0 := by
  rw [riemannianMeanCurvature_apply, divergence_zero, neg_zero]

variable (I) in
/-- **Weighted volume mean curvature** of a hypersurface with unit normal `n` and ambient
density ratio `ρ`: `H_F = -div_ρ n`. -/
def weightedMeanCurvature (ρ : M → ℝ) (n : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  -densityDivergence I ρ n x

theorem weightedMeanCurvature_def (ρ : M → ℝ) (n : Π x : M, TangentSpace I x) :
    weightedMeanCurvature I ρ n = fun x ↦ -densityDivergence I ρ n x := by
  funext x; rw [weightedMeanCurvature]

@[grind =]
theorem weightedMeanCurvature_apply (ρ : M → ℝ) (n : Π x : M, TangentSpace I x) (x : M) :
    weightedMeanCurvature I ρ n x = -densityDivergence I ρ n x := by
  rw [weightedMeanCurvature]

@[simp, grind =]
theorem weightedMeanCurvature_one (n : Π x : M, TangentSpace I x) (x : M) :
    weightedMeanCurvature I (fun _ ↦ 1) n x = riemannianMeanCurvature I n x := by
  rw [weightedMeanCurvature_apply, densityDivergence_one, riemannianMeanCurvature_apply]

/-- For positive differentiable `ρ` and differentiable `n`, `ρ(x) * H_F(x) = -div(ρ • n)(x)`. -/
theorem mul_weightedMeanCurvature_eq_neg_divergence_smul {ρ : M → ℝ}
    {n : Π x : M, TangentSpace I x} {x : M}
    (hρ_pos : 0 < ρ x) (hρ : MDiffAt ρ x) (hn : MDiffAt (T% n) x) :
    ρ x * weightedMeanCurvature I ρ n x = -divergence I (ρ • n) x := by
  rw [weightedMeanCurvature_apply, mul_neg, densityDivergence_eq_div_smul hρ_pos hρ hn]

end WeightedDivergence

/-! ### 2. Tangential Divergence and Volume Mean-Curvature Comparison -/

section MeanCurvatureComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Tangential divergence** of `Y` along `nBar(x)ᗮ`:
`div_M Y(x) = div Y(x) - ⟪∇_{nBar} Y, nBar⟫`. -/
def tangentialDivergence (nBar Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  divergence I Y x - inner ℝ (leviCivitaConnection I M Y x (nBar x)) (nBar x)

theorem tangentialDivergence_def (nBar Y : Π x : M, TangentSpace I x) :
    tangentialDivergence I nBar Y =
      fun x ↦ divergence I Y x - inner ℝ (leviCivitaConnection I M Y x (nBar x)) (nBar x) := by
  funext x; rw [tangentialDivergence]

@[grind =]
theorem tangentialDivergence_apply (nBar Y : Π x : M, TangentSpace I x) (x : M) :
    tangentialDivergence I nBar Y x =
      divergence I Y x - inner ℝ (leviCivitaConnection I M Y x (nBar x)) (nBar x) := by
  rw [tangentialDivergence]

@[simp, grind =]
theorem tangentialDivergence_zero (nBar : Π x : M, TangentSpace I x) (x : M) :
    tangentialDivergence I nBar 0 x = 0 := by
  rw [tangentialDivergence_apply, divergence_zero,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero, zero_apply, inner_zero_left,
    sub_zero]

/-- Tangential divergence is additive on differentiable vector fields. -/
theorem tangentialDivergence_add (nBar : Π x : M, TangentSpace I x)
    {Y Z : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    tangentialDivergence I nBar (Y + Z) x =
      tangentialDivergence I nBar Y x + tangentialDivergence I nBar Z x := by
  rw [tangentialDivergence_apply, tangentialDivergence_apply, tangentialDivergence_apply,
    divergence_add I Y Z x hY hZ,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hY hZ, add_apply,
    inner_add_left]; ring

/-- Tangential divergence commutes with real scalar multiplication on differentiable fields. -/
theorem tangentialDivergence_const_smul (nBar : Π x : M, TangentSpace I x) (c : ℝ)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    tangentialDivergence I nBar (c • Y) x = c * tangentialDivergence I nBar Y x := by
  rw [tangentialDivergence_apply, tangentialDivergence_apply, divergence_smul I c Y x hY,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hY, smul_apply,
    real_inner_smul_left]; ring

/-- Tangential divergence is determined by the germ of a differentiable vector field at `x`. -/
theorem tangentialDivergence_congr_of_eventuallyEq (nBar : Π x : M, TangentSpace I x)
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (heq : ∀ᶠ y in 𝓝 x, Y y = Z y) :
    tangentialDivergence I nBar Y x = tangentialDivergence I nBar Z x := by
  rw [tangentialDivergence_apply, tangentialDivergence_apply,
    divergence_congr_of_eventuallyEq hY heq, leviCivitaConnection_congr_of_eventuallyEq hY heq]

/-- **Orthonormal-basis formula for tangential divergence**: in any orthonormal basis `b` of
`T_x M` with `b i₀ = nBar x`, `tangentialDivergence I nBar Y x = ∑ i ≠ i₀, ⟪∇_{b i} Y, b i⟫`. -/
theorem tangentialDivergence_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nBar Y : Π x : M, TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {i₀ : ι} (hb : b i₀ = nBar x) :
    tangentialDivergence I nBar Y x =
      ∑ i ∈ Finset.univ.erase i₀, inner ℝ (leviCivitaConnection I M Y x (b i)) (b i) := by
  rw [tangentialDivergence_apply, divergence_eq_sum_inner I Y x b,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hb]; ring

/-- For any unit vector field (`‖nBar‖ = 1` near `x`), `⟪∇_v nBar, nBar⟫ = 0`. -/
theorem inner_leviCivitaConnection_self_eq_zero_of_norm_eq_one
    {nBar : Π x : M, TangentSpace I x} {x : M} (hn : MDiffAt (T% nBar) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1) (v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M nBar x v) (nBar x) = 0 := by
  have hev : (fun y ↦ inner ℝ (nBar y) (nBar y)) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hunit] with y hy; rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h0 : mvfderiv I (fun y ↦ inner ℝ (nBar y) (nBar y)) x v = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (fun _ ↦ v) hn hn
  dsimp only at hmc; rw [h0, real_inner_comm (nBar x)] at hmc; rw [real_inner_comm]; linarith

/-- **Intrinsic hypersurface mean-curvature invariance**: two differentiable unit normal fields
`n₁, n₂` agreeing at `x` and having equal covariant derivatives along every tangent vector
`v ⊥ n₁ x` have the same Riemannian mean curvature at `x`, independent of how the unit normal is
extended off the hypersurface. -/
theorem riemannianMeanCurvature_eq_of_eq_on_orth {n₁ n₂ : Π x : M, TangentSpace I x} {x : M}
    (hn₁ : MDiffAt (T% n₁) x) (hn₂ : MDiffAt (T% n₂) x)
    (hu₁ : ∀ᶠ y in 𝓝 x, ‖n₁ y‖ = 1) (hu₂ : ∀ᶠ y in 𝓝 x, ‖n₂ y‖ = 1)
    (hx : n₁ x = n₂ x)
    (htan : ∀ v : TangentSpace I x, inner ℝ v (n₁ x) = 0 →
      leviCivitaConnection I M n₁ x v = leviCivitaConnection I M n₂ x v) :
    riemannianMeanCurvature I n₁ x = riemannianMeanCurvature I n₂ x := by
  have horth_self : Orthonormal ℝ (fun _ : ({n₁ x} : Set (TangentSpace I x)) ↦ n₁ x) := by
    rw [orthonormal_iff_ite]; intro a b
    have : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst this; simp [hu₁.self_of_nhds]
  have hsub : Orthonormal ℝ ((↑) : ({n₁ x} : Set (TangentSpace I x)) → TangentSpace I x) := by
    convert horth_self using 1; ext a; exact a.2
  obtain ⟨w, b, hmem, hb⟩ := hsub.exists_orthonormalBasis_extension
  classical
  have h0_mem : n₁ x ∈ w := hmem (Set.mem_singleton _)
  let i₀ : w := ⟨n₁ x, h0_mem⟩
  have hbi₀ : b i₀ = n₁ x := congrFun hb i₀
  have h1 : divergence I n₁ x = tangentialDivergence I n₁ n₁ x := by
    rw [tangentialDivergence_apply,
      inner_leviCivitaConnection_self_eq_zero_of_norm_eq_one hn₁ hu₁ (n₁ x), sub_zero]
  have h2 : divergence I n₂ x = tangentialDivergence I n₂ n₂ x := by
    rw [tangentialDivergence_apply,
      inner_leviCivitaConnection_self_eq_zero_of_norm_eq_one hn₂ hu₂ (n₂ x), sub_zero]
  rw [riemannianMeanCurvature_apply, riemannianMeanCurvature_apply, h1, h2,
    tangentialDivergence_eq_sum_orthonormalBasis n₁ n₁ x b hbi₀,
    tangentialDivergence_eq_sum_orthonormalBasis n₂ n₂ x b (hbi₀.trans hx)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  have horth_i : inner ℝ (b i) (n₁ x) = 0 := by
    rw [← hbi₀]; exact b.orthonormal.2 hne
  rw [htan (b i) horth_i]

/-- Along a geodesic normal (`∇_{nBar} nBar = 0`), `nBar(⟪B, nBar⟫) = ⟪∇_{nBar} B, nBar⟫`. -/
theorem mvfderiv_inner_eq_of_geodesicNormal {B nBar : Π x : M, TangentSpace I x} {x : M}
    (hB : MDiffAt (T% B) x) (hn : MDiffAt (T% nBar) x)
    (hgeo : leviCivitaConnection I M nBar x (nBar x) = 0) :
    mvfderiv I (fun y ↦ inner ℝ (B y) (nBar y)) x (nBar x) =
      inner ℝ (leviCivitaConnection I M B x (nBar x)) (nBar x) := by
  simpa only [Function.comp_apply, hgeo, inner_zero_right, add_zero] using
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq nBar hB hn

/-- **Ambient vs tangential divergence for an orthogonal field**: if `Y ⟂ nBar` near `x`, then
`divergence I Y x = tangentialDivergence I nBar Y x - ⟪Y x, ∇_{nBar} nBar⟫`. -/
theorem divergence_eq_tangentialDivergence_sub_of_orthogonal
    {nBar Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hn : MDiffAt (T% nBar) x)
    (horth : ∀ᶠ y in 𝓝 x, inner ℝ (Y y) (nBar y) = 0) :
    divergence I Y x = tangentialDivergence I nBar Y x -
      inner ℝ (Y x) (leviCivitaConnection I M nBar x (nBar x)) := by
  have h0 : mvfderiv I (fun y ↦ inner ℝ (Y y) (nBar y)) x (nBar x) = 0 := by
    have hev : (fun y ↦ inner ℝ (Y y) (nBar y)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := horth
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq nBar hY hn
  rw [tangentialDivergence_apply]; linarith

/-- **Ambient vs tangential divergence along a geodesic normal**: if `∇_{nBar} nBar = 0` at `x`
and `Y ⟂ nBar` near `x`, then `tangentialDivergence I nBar Y x = divergence I Y x`. -/
theorem tangentialDivergence_eq_divergence_of_geodesicNormal_of_orthogonal
    {nBar Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hn : MDiffAt (T% nBar) x)
    (hgeo : leviCivitaConnection I M nBar x (nBar x) = 0)
    (horth : ∀ᶠ y in 𝓝 x, inner ℝ (Y y) (nBar y) = 0) :
    tangentialDivergence I nBar Y x = divergence I Y x := by
  rw [divergence_eq_tangentialDivergence_sub_of_orthogonal hY hn horth, hgeo, inner_zero_right,
    sub_zero]

/-- **Product rule for tangential divergence**: if `Y x ⟂ nBar x`, then
`tangentialDivergence I nBar (f • Y) x = f x * tangentialDivergence I nBar Y x + df_x(Y x)`. -/
theorem tangentialDivergence_smul_function {nBar Y : Π x : M, TangentSpace I x} {f : M → ℝ}
    {x : M} (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x) (horth : inner ℝ (Y x) (nBar x) = 0) :
    tangentialDivergence I nBar (f • Y) x =
      f x * tangentialDivergence I nBar Y x + mvfderiv I f x (Y x) := by
  rw [tangentialDivergence_apply, tangentialDivergence_apply,
    divergence_smul_function I f Y x hf hY,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hY hf,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, horth, mul_zero, add_zero]; ring

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_tangentialPart {B nBar : Π x : M, TangentSpace I x} {x : M}
    (hB : MDiffAt (T% B) x) (hnBar : MDiffAt (T% nBar) x) :
    MDiffAt (T% (fun y ↦ B y - inner ℝ (B y) (nBar y) • nBar y)) x :=
  mdifferentiableAt_sub_section hB ((mdifferentiableAt_inner hB hnBar).smul_section hnBar)

variable (I) in
/-- **Reduced mean-curvature correction** `C_M = div_M(ψ_r B^⊤) + n(log ρ)`. -/
def reducedMeanCurvatureCorrection (ρ : M → ℝ) (nBar n B : Π x : M, TangentSpace I x)
    (ψr : M → ℝ) (x : M) : ℝ :=
  tangentialDivergence I nBar
    (fun y ↦ ψr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x +
    mvfderiv I (fun y ↦ Real.log (ρ y)) x (n x)

theorem reducedMeanCurvatureCorrection_def (ρ : M → ℝ) (nBar n B : Π x : M, TangentSpace I x)
    (ψr : M → ℝ) :
    reducedMeanCurvatureCorrection I ρ nBar n B ψr =
      fun x ↦ tangentialDivergence I nBar
        (fun y ↦ ψr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x +
        mvfderiv I (fun y ↦ Real.log (ρ y)) x (n x) := by
  funext x; rw [reducedMeanCurvatureCorrection]

@[grind =]
theorem reducedMeanCurvatureCorrection_apply (ρ : M → ℝ) (nBar n B : Π x : M, TangentSpace I x)
    (ψr : M → ℝ) (x : M) :
    reducedMeanCurvatureCorrection I ρ nBar n B ψr x =
      tangentialDivergence I nBar
        (fun y ↦ ψr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x +
        mvfderiv I (fun y ↦ Real.log (ρ y)) x (n x) := by
  rw [reducedMeanCurvatureCorrection]

/-- **Reduced volume mean-curvature comparison formula**: for a unit normal `nBar` with
`∇_{nBar} nBar = 0` and `n = ψ • nBar + ψ_r • B^⊤` near `x`,
`H_F(x) = ψ(x) H_α(x) - nBar(ψ)(x) - C_M(x)`. -/
theorem weightedMeanCurvature_eq_reduced {ρ ψ ψr : M → ℝ}
    {nBar n B : Π x : M, TangentSpace I x} {x : M}
    (hnBar : MDiffAt (T% nBar) x) (hB : MDiffAt (T% B) x)
    (hψ : MDiffAt ψ x) (hψr : MDiffAt ψr x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1)
    (hgeo : leviCivitaConnection I M nBar x (nBar x) = 0)
    (hn : ∀ᶠ y in 𝓝 x, n y = ψ y • nBar y + ψr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) :
    weightedMeanCurvature I ρ n x =
      ψ x * riemannianMeanCurvature I nBar x - mvfderiv I ψ x (nBar x) -
        reducedMeanCurvatureCorrection I ρ nBar n B ψr x := by
  let Y : Π y : M, TangentSpace I y :=
    fun y ↦ ψr y • (B y - inner ℝ (B y) (nBar y) • nBar y)
  have hY : MDiffAt (T% Y) x := hψr.smul_section (mdifferentiableAt_tangentialPart hB hnBar)
  have hψn : MDiffAt (T% (ψ • nBar)) x := hψ.smul_section hnBar
  have horth : ∀ᶠ y in 𝓝 x, inner ℝ (Y y) (nBar y) = 0 := by
    filter_upwards [hunit] with y hy
    simp only [Y, real_inner_smul_left, inner_tangentialPart_eq_zero hy, mul_zero]
  have hdiv_n : divergence I n x = divergence I (ψ • nBar + Y) x :=
    (divergence_congr_of_eventuallyEq (mdifferentiableAt_add_section hψn hY)
      (hn.mono fun _ hy ↦ hy.symm)).symm
  rw [weightedMeanCurvature_apply, densityDivergence_apply, riemannianMeanCurvature_apply,
    reducedMeanCurvatureCorrection_apply, hdiv_n, divergence_add I (ψ • nBar) Y x hψn hY,
    divergence_smul_function I ψ nBar x hψ hnBar,
    ← tangentialDivergence_eq_divergence_of_geodesicNormal_of_orthogonal hY hnBar hgeo horth]
  ring

variable (I) in
/-- **General mean-curvature correction**
`Q_M = Λ_q nBar(q) + Λ_r ⟪∇_{nBar} B, nBar⟫ + div_M(Λ_r B^⊤)`, where `q`, `Λq`, and `Λr`
represent auxiliary parameter and partial-derivative terms (such as for `(q, r)`-metrics with
`r = ⟪B, nBar⟫`). -/
def generalMeanCurvatureCorrection (q : M → ℝ) (B nBar : Π x : M, TangentSpace I x)
    (Λq Λr : M → ℝ) (x : M) : ℝ :=
  Λq x * mvfderiv I q x (nBar x) +
    Λr x * inner ℝ (leviCivitaConnection I M B x (nBar x)) (nBar x) +
    tangentialDivergence I nBar
      (fun y ↦ Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x

theorem generalMeanCurvatureCorrection_def (q : M → ℝ) (B nBar : Π x : M, TangentSpace I x)
    (Λq Λr : M → ℝ) :
    generalMeanCurvatureCorrection I q B nBar Λq Λr =
      fun x ↦ Λq x * mvfderiv I q x (nBar x) +
        Λr x * inner ℝ (leviCivitaConnection I M B x (nBar x)) (nBar x) +
        tangentialDivergence I nBar
          (fun y ↦ Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x := by
  funext x; rw [generalMeanCurvatureCorrection]

@[grind =]
theorem generalMeanCurvatureCorrection_apply (q : M → ℝ) (B nBar : Π x : M, TangentSpace I x)
    (Λq Λr : M → ℝ) (x : M) :
    generalMeanCurvatureCorrection I q B nBar Λq Λr x =
      Λq x * mvfderiv I q x (nBar x) +
        Λr x * inner ℝ (leviCivitaConnection I M B x (nBar x)) (nBar x) +
        tangentialDivergence I nBar
          (fun y ↦ Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x := by
  rw [generalMeanCurvatureCorrection]

/-- **General volume mean-curvature comparison formula**: for any smooth unit normal field `nBar`
(without assuming `∇_{nBar} nBar = 0`), if `ρ • n = Λ • nBar + Λ_r • B^⊤` near `x` and `nBar(Λ)`
splits via auxiliary parameter-derivative terms `(q, Λq, Λr)` (as in `(q, r)`-metrics with
`r = ⟪B, nBar⟫`) as `nBar(Λ) = Λ_q nBar(q) + Λ_r nBar(⟪B, nBar⟫)`, then
`ρ(x) H_F(x) = Λ(x) H_α(x) - Q_M(x)`. -/
theorem mul_weightedMeanCurvature_eq_general {ρ q Λ Λq Λr : M → ℝ}
    {B nBar n : Π x : M, TangentSpace I x} {x : M}
    (hρ_pos : 0 < ρ x) (hρ : MDiffAt ρ x)
    (hnBar : MDiffAt (T% nBar) x) (hB : MDiffAt (T% B) x)
    (hΛ : MDiffAt Λ x) (hΛr : MDiffAt Λr x) (hn : MDiffAt (T% n) x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖nBar y‖ = 1)
    (hρn : ∀ᶠ y in 𝓝 x,
      ρ y • n y = Λ y • nBar y + Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y))
    (hchain : mvfderiv I Λ x (nBar x) =
      Λq x * mvfderiv I q x (nBar x) +
        Λr x * mvfderiv I (fun y ↦ inner ℝ (B y) (nBar y)) x (nBar x)) :
    ρ x * weightedMeanCurvature I ρ n x =
      Λ x * riemannianMeanCurvature I nBar x -
        generalMeanCurvatureCorrection I q B nBar Λq Λr x := by
  let Y : Π y : M, TangentSpace I y :=
    fun y ↦ Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y)
  have hY : MDiffAt (T% Y) x := hΛr.smul_section (mdifferentiableAt_tangentialPart hB hnBar)
  have hΛn : MDiffAt (T% (Λ • nBar)) x := hΛ.smul_section hnBar
  have horth : ∀ᶠ y in 𝓝 x, inner ℝ (Y y) (nBar y) = 0 := by
    filter_upwards [hunit] with y hy
    simp only [Y, real_inner_smul_left, inner_tangentialPart_eq_zero hy, mul_zero]
  have hdiv_ρn : divergence I (ρ • n) x = divergence I (Λ • nBar + Y) x :=
    divergence_congr_of_eventuallyEq (hρ.smul_section hn) hρn
  have hnn : inner ℝ (nBar x) (leviCivitaConnection I M nBar x (nBar x)) = 0 := by
    rw [real_inner_comm]
    exact inner_leviCivitaConnection_self_eq_zero_of_norm_eq_one hnBar hunit (nBar x)
  have hY_acc : inner ℝ (Y x) (leviCivitaConnection I M nBar x (nBar x)) =
      Λr x * inner ℝ (B x) (leviCivitaConnection I M nBar x (nBar x)) := by
    simp only [Y, real_inner_smul_left, inner_sub_left, hnn, mul_zero, sub_zero]
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq nBar hB hnBar
  rw [mul_weightedMeanCurvature_eq_neg_divergence_smul hρ_pos hρ hn, hdiv_ρn,
    divergence_add I (Λ • nBar) Y x hΛn hY, divergence_smul_function I Λ nBar x hΛ hnBar,
    divergence_eq_tangentialDivergence_sub_of_orthogonal hY hnBar horth, hY_acc, hchain,
    hmc, riemannianMeanCurvature_apply, generalMeanCurvatureCorrection_apply]
  ring

/-- **Equivalence between general and reduced mean-curvature corrections**: when `Λ = ρ * ψ`,
`Λ_r = ρ * ψ_r` near `x`, `n x = ψ x • nBar x + ψ_r x • B^⊤ x`, and `∇_{nBar} nBar = 0`,
`Q_M(x) = ρ(x) * nBar(ψ)(x) + ρ(x) * C_M(x)`. -/
theorem generalMeanCurvatureCorrection_eq_mul_reduced {ρ q ψ ψr Λ Λq Λr : M → ℝ}
    {B nBar n : Π x : M, TangentSpace I x} {x : M}
    (hρ_pos : 0 < ρ x) (hρ : MDiffAt ρ x) (hψ : MDiffAt ψ x) (hψr : MDiffAt ψr x)
    (hnBar : MDiffAt (T% nBar) x) (hB : MDiffAt (T% B) x)
    (hunit : ‖nBar x‖ = 1)
    (hgeo : leviCivitaConnection I M nBar x (nBar x) = 0)
    (hΛ_eq : ∀ᶠ y in 𝓝 x, Λ y = ρ y * ψ y)
    (hΛr_eq : ∀ᶠ y in 𝓝 x, Λr y = ρ y * ψr y)
    (hn_x : n x = ψ x • nBar x + ψr x • (B x - inner ℝ (B x) (nBar x) • nBar x))
    (hchain : mvfderiv I Λ x (nBar x) =
      Λq x * mvfderiv I q x (nBar x) +
        Λr x * mvfderiv I (fun y ↦ inner ℝ (B y) (nBar y)) x (nBar x)) :
    generalMeanCurvatureCorrection I q B nBar Λq Λr x =
      ρ x * mvfderiv I ψ x (nBar x) +
        ρ x * reducedMeanCurvatureCorrection I ρ nBar n B ψr x := by
  let Y : Π y : M, TangentSpace I y :=
    fun y ↦ ψr y • (B y - inner ℝ (B y) (nBar y) • nBar y)
  have hY : MDiffAt (T% Y) x := hψr.smul_section (mdifferentiableAt_tangentialPart hB hnBar)
  have horth : inner ℝ (Y x) (nBar x) = 0 := by
    simp only [Y, real_inner_smul_left, inner_tangentialPart_eq_zero hunit, mul_zero]
  have hΛ_deriv : mvfderiv I Λ x (nBar x) =
      ρ x * mvfderiv I ψ x (nBar x) + ψ x * mvfderiv I ρ x (nBar x) := by
    have hev : Λ =ᶠ[𝓝 x] (ρ * ψ) := hΛ_eq
    rw [hev.mvfderiv_eq, mvfderiv_mul hρ hψ, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
  have hdiv_Λr :
      tangentialDivergence I nBar
        (fun y ↦ Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y)) x =
      ρ x * tangentialDivergence I nBar Y x + mvfderiv I ρ x (Y x) := by
    have hev : ∀ᶠ y in 𝓝 x,
        (ρ • Y) y = Λr y • (B y - inner ℝ (B y) (nBar y) • nBar y) := by
      filter_upwards [hΛr_eq] with y hy
      change ρ y • Y y = _; simp only [Y, hy, mul_smul]
    rw [← tangentialDivergence_congr_of_eventuallyEq nBar (hρ.smul_section hY) hev,
      tangentialDivergence_smul_function hρ hY horth]
  have hn_log : ρ x * mvfderiv I (fun y ↦ Real.log (ρ y)) x (n x) =
      ψ x * mvfderiv I ρ x (nBar x) + mvfderiv I ρ x (Y x) := by
    rw [mvfderiv_log_apply hρ_pos.ne' hρ, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul,
      hn_x, map_add, map_smul, smul_eq_mul]
  rw [generalMeanCurvatureCorrection_apply, ← mvfderiv_inner_eq_of_geodesicNormal hB hnBar hgeo,
    ← hchain, hΛ_deriv, hdiv_Λr, reducedMeanCurvatureCorrection_apply, mul_add, hn_log]
  ring

end MeanCurvatureComparison

section FirstVariationIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **First-variation integration-by-parts identity** on a smooth manifold without boundary:
`∫ ((a + div Y) - b) η dV = ∫ ((a - b) η - ⟪Y, grad η⟫) dV`. -/
theorem integral_firstVariation_meanCurvature_eq {a b η : M → ℝ}
    {Y : Π x : M, TangentSpace I x}
    (ha : Continuous a) (hb : Continuous b)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η)
    (hY : ContMDiff I I.tangent 1 (T% Y)) :
    ∫ x, ((a x + divergence I Y x) - b x) * η x ∂riemannianVolume I M =
      ∫ x, ((a x - b x) * η x - inner ℝ (Y x) (mgradient I η x)) ∂riemannianVolume I M := by
  have hdiv_cont : Continuous (divergence I Y) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hY)).continuous
  have habη : Integrable (fun x ↦ (a x - b x) * η x) (riemannianVolume I M) :=
    ((ha.sub hb).mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  have hdivη : Integrable (fun x ↦ η x * divergence I Y x) (riemannianVolume I M) :=
    (hη.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hηc.mul_right
  have hpair : (fun x ↦ inner ℝ (Y x) (mgradient I η x)) = fun x ↦ mvfderiv I η x (Y x) :=
    funext fun x ↦ inner_mgradient_right (Y x)
  have hinner_cont : Continuous (fun x ↦ inner ℝ (Y x) (mgradient I η x)) := by
    rw [hpair]
    exact ((hη.contMDiff_mvfderiv_apply (m := 0) (by norm_num)).comp
      (hY.of_le (by simp))).continuous
  have hinner_supp : HasCompactSupport (fun x ↦ inner ℝ (Y x) (mgradient I η x)) := by
    rw [show (fun x ↦ inner ℝ (Y x) (mgradient I η x)) =
      fun x ↦ inner ℝ (mgradient I η x) (Y x) from funext fun x ↦ real_inner_comm _ _]
    exact hηc.inner_mgradient Y
  have hinner_int : Integrable (fun x ↦ inner ℝ (Y x) (mgradient I η x)) (riemannianVolume I M) :=
    hinner_cont.integrable_of_hasCompactSupport hinner_supp
  rw [show (fun x ↦ ((a x + divergence I Y x) - b x) * η x) =
      fun x ↦ (a x - b x) * η x + η x * divergence I Y x from funext fun _ ↦ by ring,
    integral_add habη hdivη, integral_mul_divergence hη hηc hY, integral_sub habη hinner_int,
    ← hpair, sub_eq_add_neg]

end FirstVariationIntegral

/-! ### 3. Transnormal and Isoparametric Functions -/

section TransnormalCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A function `f : M → ℝ` is **`F`-transnormal on `U`** with profile `aF : ℝ → ℝ` if on `U`
the dual norm `dualNormF x (df_x)` equals `aF (f x) > 0`. -/
def IsFinslerTransnormalOn (dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (U : Set M) (f : M → ℝ) (aF : ℝ → ℝ) : Prop :=
  ∀ x ∈ U, 0 < aF (f x) ∧ dualNormF x (mvfderiv I f x) = aF (f x)

theorem isFinslerTransnormalOn_iff (dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (U : Set M) (f : M → ℝ) (aF : ℝ → ℝ) :
    IsFinslerTransnormalOn I dualNormF U f aF ↔
      ∀ x ∈ U, 0 < aF (f x) ∧ dualNormF x (mvfderiv I f x) = aF (f x) := by
  rw [IsFinslerTransnormalOn]

/-- Restricting an `F`-transnormal function to a smaller domain preserves transnormality. -/
theorem IsFinslerTransnormalOn.mono
    {dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ} {U V : Set M} {f : M → ℝ} {aF : ℝ → ℝ}
    (h : IsFinslerTransnormalOn I dualNormF U f aF) (hVU : V ⊆ U) :
    IsFinslerTransnormalOn I dualNormF V f aF := fun x hx ↦ h x (hVU hx)

/-- **Leafwise vanishing tangential differential**: if `g` is differentiable on a curve `γ` in a
level set of `f`, and `dg` vanishes on `ker(df)` along `γ`, then `g (γ a) = g (γ b)`. -/
theorem eq_of_mvfderiv_eq_zero_along_levelCurve {f g : M → ℝ} {γ : ℝ → M} {a b t₀ : ℝ}
    (hab : a ≤ b) (hγ : ∀ s ∈ Set.Icc a b, MDifferentiableAt 𝓘(ℝ) I γ s)
    (hf : ∀ s ∈ Set.Icc a b, MDiffAt f (γ s)) (hg : ∀ s ∈ Set.Icc a b, MDiffAt g (γ s))
    (hlevel : ∀ s ∈ Set.Icc a b, f (γ s) = t₀)
    (htan : ∀ s ∈ Set.Icc a b, ∀ v : TangentSpace I (γ s),
      mvfderiv I f (γ s) v = 0 → mvfderiv I g (γ s) v = 0) :
    g (γ a) = g (γ b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  have hcomp_deriv : ∀ {h : M → ℝ} {s : ℝ}, MDiffAt h (γ s) → MDifferentiableAt 𝓘(ℝ) I γ s →
      HasDerivAt (h ∘ γ) (mvfderiv I h (γ s) (curveVelocity I γ s)) s := fun hh hγs ↦
    hasDerivAt_comp_curve hh (hasMFDerivAt_curveVelocity hγs)
  have hcont : ContinuousOn (g ∘ γ) (Set.Icc a b) := fun s hs ↦
    ((hg s hs).continuousAt.comp (hγ s hs).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (g ∘ γ) (Set.Ioo a b) := fun s hs ↦
    (hcomp_deriv (hg s (Set.Ioo_subset_Icc_self hs))
      (hγ s (Set.Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (g ∘ γ) hlt hcont hdiff
  have hc' : c ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hc
  have hf0 : mvfderiv I f (γ c) (curveVelocity I γ c) = 0 := by
    have hev : (f ∘ γ) =ᶠ[𝓝 c] fun _ ↦ t₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun r hr ↦
        hlevel r (Set.Ioo_subset_Icc_self hr)
    exact (hcomp_deriv (hf c hc') (hγ c hc')).unique
      ((hasDerivAt_const c t₀).congr_of_eventuallyEq hev)
  have hgc0 : deriv (g ∘ γ) c = 0 :=
    (hcomp_deriv (hg c hc') (hγ c hc')).deriv.trans (htan c hc' (curveVelocity I γ c) hf0)
  rw [hgc0] at hslope
  exact (sub_eq_zero.1 ((div_eq_zero_iff.1 hslope.symm).resolve_right (sub_ne_zero.2 hlt.ne'))).symm

/-- **Increasing reparametrization preserves `F`-transnormality** for positively 1-homogeneous
dual norms. -/
theorem IsFinslerTransnormalOn.comp
    {dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ}
    {U : Set M} {f : M → ℝ} {aF χ : ℝ → ℝ}
    (h : IsFinslerTransnormalOn I dualNormF U f aF)
    (hf : ∀ x ∈ U, MDiffAt f x) (hχ : ∀ x ∈ U, DifferentiableAt ℝ χ (f x))
    (hχ_pos : ∀ x ∈ U, 0 < deriv χ (f x)) (hχ_inj : Set.InjOn χ (f '' U))
    (hhom : ∀ x ∈ U, ∀ {c : ℝ}, 0 < c → ∀ ξ, dualNormF x (c • ξ) = c * dualNormF x ξ) :
    ∃ aF' : ℝ → ℝ, IsFinslerTransnormalOn I dualNormF U (χ ∘ f) aF' ∧
      ∀ x ∈ U, aF' (χ (f x)) = deriv χ (f x) * aF (f x) := by
  classical
  let aF' : ℝ → ℝ := fun u ↦
    if hx : ∃ x ∈ U, χ (f x) = u then deriv χ (f hx.choose) * aF (f hx.choose) else 0
  have haF'_eq : ∀ x ∈ U, aF' (χ (f x)) = deriv χ (f x) * aF (f x) := by
    intro x hx
    have hex : ∃ y ∈ U, χ (f y) = χ (f x) := ⟨x, hx, rfl⟩
    have hfy : f hex.choose = f x :=
      hχ_inj ⟨hex.choose, hex.choose_spec.1, rfl⟩ ⟨x, hx, rfl⟩ hex.choose_spec.2
    simp only [aF', dite_eq_left, hex, hfy]
  refine ⟨aF', fun x hx ↦ ?_, haF'_eq⟩
  rw [Function.comp_apply, haF'_eq x hx]
  refine ⟨mul_pos (hχ_pos x hx) (h x hx).1, ?_⟩
  have hmvf : mvfderiv I (χ ∘ f) x = deriv χ (f x) • mvfderiv I f x := by
    ext v
    simpa only [smul_apply, smul_eq_mul] using mvfderiv_comp_real (hχ x hx) (hf x hx) v
  rw [hmvf, hhom x hx (hχ_pos x hx), (h x hx).2]

/-- **Vanishing tangential differential of a leafwise constant function**: on a boundaryless
manifold, if `f` and `g` are `C¹` on open `U`, `df ≠ 0` on `U`, and `g` is constant on every
level set `f⁻¹(t) ∩ U`, then `dg_x` vanishes on `ker(df_x)`. -/
theorem mvfderiv_eq_zero_of_const_on_levelSet [I.Boundaryless] [IsManifold I 1 M]
    {U : Set M} {f g : M → ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) 1 f U) (hg : ContMDiffOn I 𝓘(ℝ) 1 g U)
    (hreg : ∀ x ∈ U, mvfderiv I f x ≠ 0)
    (hconst : ∀ t, ∀ x ∈ U, ∀ y ∈ U, f x = t → f y = t → g x = g y)
    {x : M} (hx : x ∈ U) {v : TangentSpace I x} (hv : mvfderiv I f x v = 0) :
    mvfderiv I g x v = 0 := by
  have hreg_x : IsRegularPoint I 𝓘(ℝ) f x := isRegularPoint_iff_mvfderiv_ne_zero.2 (hreg x hx)
  obtain ⟨t, ht, hfxt, s, hsfx, hs_sm, hfs⟩ :=
    hreg_x.exists_contMDiffOn_section hf hU hx le_rfl
  have hs_cont : ContinuousAt s (f x) :=
    (hs_sm.contMDiffAt (ht.mem_nhds hfxt)).continuousAt
  have hsU : ∀ᶠ r in 𝓝 (f x), s r ∈ U :=
    hs_cont.eventually (by rw [hsfx]; exact hU.mem_nhds hx)
  have hgf : g =ᶠ[𝓝 x] (g ∘ s) ∘ f := by
    have hf_cont : ContinuousAt f x := (hf.contMDiffAt (hU.mem_nhds hx)).continuousAt
    filter_upwards [hU.mem_nhds hx, hf_cont.eventually (ht.mem_nhds hfxt),
      hf_cont.eventually hsU] with y hy hy_t hy_sU
    exact hconst (f y) y hy (s (f y)) hy_sU rfl (hfs (f y) hy_t)
  have hgs_md : MDiffAt (g ∘ s) (f x) := by
    have hgx' : ContMDiffAt I 𝓘(ℝ) 1 g (s (f x)) := by
      rw [hsfx]; exact hg.contMDiffAt (hU.mem_nhds hx)
    exact (hgx'.comp (f x) (hs_sm.contMDiffAt (ht.mem_nhds hfxt))).mdifferentiableAt one_ne_zero
  have hf_md : MDiffAt f x := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  rw [hgf.mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt (I := I)
      (mdifferentiableAt_iff_differentiableAt.1 hgs_md) hf_md v,
    hv, map_zero]

end TransnormalCore

section Isoparametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Finsler (weighted) Laplacian** associated to density ratio `ρ` and gradient `gradF`:
`Δ_F f = div_ρ (gradF f)`. -/
def finslerLaplacian (ρ : M → ℝ) (gradF : (M → ℝ) → Π x : M, TangentSpace I x)
    (f : M → ℝ) (x : M) : ℝ :=
  densityDivergence I ρ (gradF f) x

theorem finslerLaplacian_def (ρ : M → ℝ) (gradF : (M → ℝ) → Π x : M, TangentSpace I x)
    (f : M → ℝ) :
    finslerLaplacian I ρ gradF f = fun x ↦ densityDivergence I ρ (gradF f) x := by
  funext x; rw [finslerLaplacian]

@[grind =]
theorem finslerLaplacian_apply (ρ : M → ℝ) (gradF : (M → ℝ) → Π x : M, TangentSpace I x)
    (f : M → ℝ) (x : M) :
    finslerLaplacian I ρ gradF f x = densityDivergence I ρ (gradF f) x := by
  rw [finslerLaplacian]

@[simp, grind =]
theorem finslerLaplacian_riemannian (f : M → ℝ) (x : M) :
    finslerLaplacian I (fun _ ↦ 1) (mgradient I) f x = laplaceBeltrami I f x := by
  rw [finslerLaplacian_apply, densityDivergence_one, laplaceBeltrami_def]

variable (I) in
/-- A function `f : M → ℝ` is **`F`-isoparametric on `U`** with profiles `(aF, bF)` if it is
`F`-transnormal with profile `aF` and satisfies `Δ_F f(x) = bF (f x)` on `U`. -/
def IsFinslerIsoparametricOn (ρ : M → ℝ)
    (dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (gradF : (M → ℝ) → Π x : M, TangentSpace I x)
    (U : Set M) (f : M → ℝ) (aF bF : ℝ → ℝ) : Prop :=
  IsFinslerTransnormalOn I dualNormF U f aF ∧ ∀ x ∈ U, finslerLaplacian I ρ gradF f x = bF (f x)

theorem isFinslerIsoparametricOn_iff (ρ : M → ℝ)
    (dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (gradF : (M → ℝ) → Π x : M, TangentSpace I x)
    (U : Set M) (f : M → ℝ) (aF bF : ℝ → ℝ) :
    IsFinslerIsoparametricOn I ρ dualNormF gradF U f aF bF ↔
      IsFinslerTransnormalOn I dualNormF U f aF ∧
        ∀ x ∈ U, finslerLaplacian I ρ gradF f x = bF (f x) := by
  rw [IsFinslerIsoparametricOn]

theorem IsFinslerIsoparametricOn.isFinslerTransnormalOn {ρ : M → ℝ}
    {dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x} {U : Set M} {f : M → ℝ} {aF bF : ℝ → ℝ}
    (h : IsFinslerIsoparametricOn I ρ dualNormF gradF U f aF bF) :
    IsFinslerTransnormalOn I dualNormF U f aF := h.1

theorem IsFinslerIsoparametricOn.mono {ρ : M → ℝ}
    {dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x} {U V : Set M} {f : M → ℝ} {aF bF : ℝ → ℝ}
    (h : IsFinslerIsoparametricOn I ρ dualNormF gradF U f aF bF) (hVU : V ⊆ U) :
    IsFinslerIsoparametricOn I ρ dualNormF gradF V f aF bF :=
  ⟨h.1.mono hVU, fun x hx ↦ h.2 x (hVU hx)⟩

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
variable (I) in
/-- A function `f : M → ℝ` is **Riemannian transnormal on `U`** with profile `a` if
`‖grad f(x)‖ = ‖df_x‖ = a (f x) > 0` for all `x ∈ U`. -/
def IsRiemannianTransnormalOn (U : Set M) (f : M → ℝ) (a : ℝ → ℝ) : Prop :=
  IsFinslerTransnormalOn I (fun x ξ ↦ ‖Riemannian.Tensor.rieszDual x ξ‖) U f a

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
theorem isRiemannianTransnormalOn_def (U : Set M) (f : M → ℝ) (a : ℝ → ℝ) :
    IsRiemannianTransnormalOn I U f a =
      IsFinslerTransnormalOn I (fun x ξ ↦ ‖Riemannian.Tensor.rieszDual x ξ‖) U f a := by
  rw [IsRiemannianTransnormalOn]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
theorem isRiemannianTransnormalOn_iff_norm_mgradient (U : Set M) (f : M → ℝ) (a : ℝ → ℝ) :
    IsRiemannianTransnormalOn I U f a ↔
      ∀ x ∈ U, 0 < a (f x) ∧ ‖mgradient I f x‖ = a (f x) := by
  simp only [isRiemannianTransnormalOn_def, isFinslerTransnormalOn_iff, mgradient_def]

variable (I) in
/-- A function `f : M → ℝ` is **Riemannian isoparametric on `U`** with profiles `(a, b)` if it
is Riemannian transnormal with profile `a` and satisfies `Δ f(x) = b (f x)` on `U`. -/
def IsRiemannianIsoparametricOn (U : Set M) (f : M → ℝ) (a b : ℝ → ℝ) : Prop :=
  IsFinslerIsoparametricOn I (fun _ ↦ 1) (fun x ξ ↦ ‖Riemannian.Tensor.rieszDual x ξ‖)
    (mgradient I) U f a b

theorem isRiemannianIsoparametricOn_iff (U : Set M) (f : M → ℝ) (a b : ℝ → ℝ) :
    IsRiemannianIsoparametricOn I U f a b ↔
      IsRiemannianTransnormalOn I U f a ∧ ∀ x ∈ U, laplaceBeltrami I f x = b (f x) := by
  rw [IsRiemannianIsoparametricOn, isFinslerIsoparametricOn_iff, isRiemannianTransnormalOn_def]
  simp only [finslerLaplacian_riemannian]

/-- **Gradient–Laplacian–mean-curvature relation**:
`Δ_F f(x) = aF(f x) * aF'(f x) - aF(f x) * H_F(x)`. -/
theorem finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature {ρ : M → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x} {f : M → ℝ} {aF : ℝ → ℝ}
    {n : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (ha : DifferentiableAt ℝ aF (f x)) (ha_pos : 0 < aF (f x))
    (hgrad : MDiffAt (T% (gradF f)) x)
    (hn : ∀ᶠ y in 𝓝 x, n y = (aF (f y))⁻¹ • gradF f y)
    (heuler : mvfderiv I f x (n x) = aF (f x)) :
    finslerLaplacian I ρ gradF f x =
      aF (f x) * deriv aF (f x) - aF (f x) * weightedMeanCurvature I ρ n x := by
  have haf : MDiffAt (aF ∘ f) x := ha.comp_mdifferentiableAt hf
  have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < aF (f y) :=
    (ha.continuousAt.comp hf.continuousAt).eventually (isOpen_Ioi.mem_nhds ha_pos)
  have hgrad_eq : ∀ᶠ y in 𝓝 x, gradF f y = ((aF ∘ f) • n) y := by
    filter_upwards [hn, hpos_ev] with y hny hpy
    change gradF f y = aF (f y) • n y
    rw [hny, smul_smul, mul_inv_cancel₀ hpy.ne', one_smul]
  have hn_md : MDiffAt (T% n) x := by
    have hT : (T% n) =ᶠ[𝓝 x] fun y ↦ (⟨y, ((fun z ↦ (aF (f z))⁻¹) • gradF f) y⟩ :
        TangentBundle I M) :=
      hn.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy
    exact ((haf.inv ha_pos.ne').smul_section hgrad).congr_of_eventuallyEq hT
  rw [finslerLaplacian_apply, densityDivergence_congr_of_eventuallyEq hgrad hgrad_eq,
    densityDivergence_smul_function ρ haf hn_md, Function.comp_apply,
    mvfderiv_comp_real ha hf (n x), heuler, weightedMeanCurvature_apply]
  ring

/-- **Mean curvature from the Finsler Laplacian**:
`H_F(x) = aF'(f x) - Δ_F f(x) / aF(f x)`. -/
theorem weightedMeanCurvature_eq_deriv_sub_finslerLaplacian_div {ρ : M → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x} {f : M → ℝ} {aF : ℝ → ℝ}
    {n : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (ha : DifferentiableAt ℝ aF (f x)) (ha_pos : 0 < aF (f x))
    (hgrad : MDiffAt (T% (gradF f)) x)
    (hn : ∀ᶠ y in 𝓝 x, n y = (aF (f y))⁻¹ • gradF f y)
    (heuler : mvfderiv I f x (n x) = aF (f x)) :
    weightedMeanCurvature I ρ n x =
      deriv aF (f x) - finslerLaplacian I ρ gradF f x / aF (f x) := by
  rw [finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature (ρ := ρ)
    hf ha ha_pos hgrad hn heuler]
  field_simp [ha_pos.ne']; ring

/-- Riemannian specialization of `finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature`. -/
theorem laplaceBeltrami_eq_mul_deriv_sub_mul_riemannianMeanCurvature {U : Set M}
    {f : M → ℝ} {a : ℝ → ℝ} {nBar : Π x : M, TangentSpace I x} {x : M}
    (hx : x ∈ U) (htrans : IsRiemannianTransnormalOn I U f a)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (ha : DifferentiableAt ℝ a (f x))
    (hn : ∀ᶠ y in 𝓝 x, nBar y = (a (f y))⁻¹ • mgradient I f y) :
    laplaceBeltrami I f x =
      a (f x) * deriv a (f x) - a (f x) * riemannianMeanCurvature I nBar x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  obtain ⟨ha_pos, hnorm⟩ := (isRiemannianTransnormalOn_iff_norm_mgradient U f a).1 htrans x hx
  have hgrad : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have heuler : mvfderiv I f x (nBar x) = a (f x) := by
    rw [hn.self_of_nhds, map_smul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq, hnorm,
      smul_eq_mul, sq, ← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
  simpa only [finslerLaplacian_riemannian, weightedMeanCurvature_one] using
    finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature (ρ := fun _ ↦ 1)
      (hf.mdifferentiableAt (by simp)) ha ha_pos hgrad hn heuler

/-- **Transnormal–CMC criterion**: on an open set `U`, an `F`-transnormal function `f` with
differentiable profile `aF` is `F`-isoparametric if and only if `H_F` is constant on every level
set `f⁻¹(t) ∩ U`. -/
theorem isFinslerIsoparametricOn_iff_const_meanCurvature {ρ : M → ℝ}
    {dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x}
    {U : Set M} {f : M → ℝ} {aF : ℝ → ℝ} {n : Π x : M, TangentSpace I x}
    (hU : IsOpen U) (htrans : IsFinslerTransnormalOn I dualNormF U f aF)
    (hf : ∀ x ∈ U, MDiffAt f x) (ha : ∀ x ∈ U, DifferentiableAt ℝ aF (f x))
    (hgrad : ∀ x ∈ U, MDiffAt (T% (gradF f)) x)
    (hn : ∀ x ∈ U, n x = (aF (f x))⁻¹ • gradF f x)
    (heuler : ∀ x ∈ U, mvfderiv I f x (n x) = aF (f x)) :
    (∃ bF : ℝ → ℝ, IsFinslerIsoparametricOn I ρ dualNormF gradF U f aF bF) ↔
      ∀ t, ∀ x ∈ U, ∀ y ∈ U, f x = t → f y = t →
        weightedMeanCurvature I ρ n x = weightedMeanCurvature I ρ n y := by
  classical
  have hn_ev : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, n y = (aF (f y))⁻¹ • gradF f y := fun x hx ↦
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hn y hy
  constructor
  · rintro ⟨bF, _, hlap⟩ t x hx y hy hfx hfy
    rw [weightedMeanCurvature_eq_deriv_sub_finslerLaplacian_div (ρ := ρ)
        (hf x hx) (ha x hx) (htrans x hx).1 (hgrad x hx) (hn_ev x hx) (heuler x hx),
      weightedMeanCurvature_eq_deriv_sub_finslerLaplacian_div (ρ := ρ)
        (hf y hy) (ha y hy) (htrans y hy).1 (hgrad y hy) (hn_ev y hy) (heuler y hy),
      hlap x hx, hlap y hy, hfx, hfy]
  · intro hcmc
    let bF : ℝ → ℝ := fun t ↦
      if h : ∃ x ∈ U, f x = t then finslerLaplacian I ρ gradF f h.choose else 0
    refine ⟨bF, htrans, fun x hx ↦ ?_⟩
    have hex : ∃ y ∈ U, f y = f x := ⟨x, hx, rfl⟩
    have hyU : hex.choose ∈ U := hex.choose_spec.1
    have hfy : f hex.choose = f x := hex.choose_spec.2
    have hH : weightedMeanCurvature I ρ n x = weightedMeanCurvature I ρ n hex.choose :=
      hcmc (f x) x hx hex.choose hyU rfl hfy
    simp only [bF, dite_eq_left, hex]
    rw [finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature (ρ := ρ)
        (hf x hx) (ha x hx) (htrans x hx).1 (hgrad x hx) (hn_ev x hx) (heuler x hx),
      finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature (ρ := ρ)
        (hf hex.choose hyU) (ha hex.choose hyU) (htrans hex.choose hyU).1
        (hgrad hex.choose hyU) (hn_ev hex.choose hyU) (heuler hex.choose hyU),
      hfy, hH]

/-- **Reparametrization formula for the Finsler Laplacian**:
`Δ_F (χ ∘ f)(x) = χ''(f x) * aF(f x)² + χ'(f x) * Δ_F f(x)`. -/
theorem finslerLaplacian_comp {ρ : M → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x} {f : M → ℝ} {aF χ : ℝ → ℝ} {x : M}
    (hf : MDiffAt f x) (hχ2 : DifferentiableAt ℝ (deriv χ) (f x))
    (hgrad : MDiffAt (T% (gradF f)) x)
    (hgrad_comp : ∀ᶠ y in 𝓝 x, gradF (χ ∘ f) y = deriv χ (f y) • gradF f y)
    (heuler : mvfderiv I f x (gradF f x) = aF (f x) ^ 2) :
    finslerLaplacian I ρ gradF (χ ∘ f) x =
      deriv (deriv χ) (f x) * aF (f x) ^ 2 + deriv χ (f x) * finslerLaplacian I ρ gradF f x := by
  have hdχf : MDiffAt (deriv χ ∘ f) x := hχ2.comp_mdifferentiableAt hf
  rw [finslerLaplacian_apply, finslerLaplacian_apply,
    ← densityDivergence_congr_of_eventuallyEq (hdχf.smul_section hgrad)
      (hgrad_comp.mono fun _ hy ↦ hy.symm),
    densityDivergence_smul_function ρ hdχf hgrad, Function.comp_apply,
    mvfderiv_comp_real hχ2 hf (gradF f x), heuler]; ring

/-- **Reparametrization invariance of `F`-isoparametricity**: an increasing `C²` reparametrization
`χ` on `f '' U` preserves `IsFinslerIsoparametricOn` with transformed profiles
`aF'(χ(t)) = χ'(t) aF(t)` and `bF'(χ(t)) = χ''(t) aF(t)² + χ'(t) bF(t)`. -/
theorem IsFinslerIsoparametricOn.comp {ρ : M → ℝ}
    {dualNormF : Π x : M, (TangentSpace I x →L[ℝ] ℝ) → ℝ}
    {gradF : (M → ℝ) → Π x : M, TangentSpace I x}
    {U : Set M} {f : M → ℝ} {aF bF χ : ℝ → ℝ}
    (hU : IsOpen U) (hiso : IsFinslerIsoparametricOn I ρ dualNormF gradF U f aF bF)
    (hf : ∀ x ∈ U, MDiffAt f x) (hgrad : ∀ x ∈ U, MDiffAt (T% (gradF f)) x)
    (hχ1 : ∀ x ∈ U, DifferentiableAt ℝ χ (f x)) (hχ2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv χ) (f x))
    (hχ_pos : ∀ x ∈ U, 0 < deriv χ (f x)) (hχ_inj : Set.InjOn χ (f '' U))
    (hhom : ∀ x ∈ U, ∀ {c : ℝ}, 0 < c → ∀ ξ, dualNormF x (c • ξ) = c * dualNormF x ξ)
    (hgrad_comp : ∀ x ∈ U, gradF (χ ∘ f) x = deriv χ (f x) • gradF f x)
    (heuler : ∀ x ∈ U, mvfderiv I f x (gradF f x) = aF (f x) ^ 2) :
    ∃ aF' bF' : ℝ → ℝ, IsFinslerIsoparametricOn I ρ dualNormF gradF U (χ ∘ f) aF' bF' ∧
      (∀ x ∈ U, aF' (χ (f x)) = deriv χ (f x) * aF (f x)) ∧
      (∀ x ∈ U, bF' (χ (f x)) =
        deriv (deriv χ) (f x) * aF (f x) ^ 2 + deriv χ (f x) * bF (f x)) := by
  classical
  obtain ⟨aF', htrans', haF'_eq⟩ := hiso.1.comp hf hχ1 hχ_pos hχ_inj hhom
  let bF' : ℝ → ℝ := fun u ↦ if hex : ∃ x ∈ U, χ (f x) = u then
    deriv (deriv χ) (f hex.choose) * aF (f hex.choose) ^ 2 +
      deriv χ (f hex.choose) * bF (f hex.choose) else 0
  have hbF'_eq : ∀ x ∈ U, bF' (χ (f x)) =
      deriv (deriv χ) (f x) * aF (f x) ^ 2 + deriv χ (f x) * bF (f x) := fun x hx ↦ by
    have hex : ∃ y ∈ U, χ (f y) = χ (f x) := ⟨x, hx, rfl⟩
    have hfy := hχ_inj ⟨hex.choose, hex.choose_spec.1, rfl⟩ ⟨x, hx, rfl⟩ hex.choose_spec.2
    simp only [bF', dite_eq_left, hex, hfy]
  refine ⟨aF', bF', ⟨htrans', fun x hx ↦ ?_⟩, haF'_eq, hbF'_eq⟩
  rw [Function.comp_apply, hbF'_eq x hx,
    finslerLaplacian_comp (ρ := ρ) (hf x hx) (hχ2 x hx) (hgrad x hx)
      (Filter.eventually_of_mem (hU.mem_nhds hx) hgrad_comp) (heuler x hx), hiso.2 x hx]

/-- **Geodesic unit normal of a `C²` Riemannian transnormal function**: for `f` that is `C²` at
`x ∈ U` and Riemannian transnormal on open `U` with differentiable profile `a`, its unit normal
`nBar = (a ∘ f)⁻¹ • grad f` satisfies `∇_{nBar} nBar = 0` at `x`. -/
theorem leviCivitaConnection_unitNormal_self_eq_zero_of_isRiemannianTransnormalOn
    {U : Set M} {f : M → ℝ} {a : ℝ → ℝ} {nBar : Π x : M, TangentSpace I x} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (htrans : IsRiemannianTransnormalOn I U f a)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (ha : DifferentiableAt ℝ a (f x))
    (hn : ∀ᶠ y in 𝓝 x, nBar y = (a (f y))⁻¹ • mgradient I f y) :
    leviCivitaConnection I M nBar x (nBar x) = 0 := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  obtain ⟨ha_pos, hnorm⟩ := (isRiemannianTransnormalOn_iff_norm_mgradient U f a).1 htrans x hx
  have hf1 : MDiffAt f x := hf.mdifferentiableAt (by simp)
  have hG : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hcovG : leviCivitaConnection I M (mgradient I f) x (mgradient I f x) =
      (a (f x) * deriv a (f x)) • mgradient I f x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
    have hinner := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq V hG hG
    have hev_sq : (fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y)) =ᶠ[𝓝 x]
        fun y ↦ (a (f y)) ^ 2 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [real_inner_self_eq_norm_sq,
        ((isRiemannianTransnormalOn_iff_norm_mgradient U f a).1 htrans y hy).2]
    have hsq_deriv : mvfderiv I (fun y ↦ (a (f y)) ^ 2) x v =
        2 * (a (f x) * deriv a (f x)) * inner ℝ (mgradient I f x) v := by
      have ha2 : HasDerivAt (fun t ↦ a t ^ 2) (2 * a (f x) * deriv a (f x)) (f x) := by
        convert ha.hasDerivAt.pow 2 using 1; norm_num
      change mvfderiv I ((fun t ↦ a t ^ 2) ∘ f) x v = _
      rw [mvfderiv_comp_real ha2.differentiableAt hf1 v, ha2.deriv, ← inner_mgradient v]; ring
    have hlhs : inner ℝ (leviCivitaConnection I M (mgradient I f) x v) (mgradient I f x) =
        inner ℝ (leviCivitaConnection I M (mgradient I f) x (mgradient I f x)) v := by
      rw [← hessian_def, hessian_symm x hf v (mgradient I f x), hessian_def]
    have hVx : V x = v := FiberBundle.extend_apply_self E v
    have hinner' : mvfderiv I (fun y ↦ (a (f y)) ^ 2) x v =
        inner ℝ (leviCivitaConnection I M (mgradient I f) x v) (mgradient I f x) +
          inner ℝ (mgradient I f x) (leviCivitaConnection I M (mgradient I f) x v) := by
      simpa only [hev_sq.mvfderiv_eq, hVx] using hinner
    have hsym := real_inner_comm (mgradient I f x) (leviCivitaConnection I M (mgradient I f) x v)
    rw [real_inner_smul_left]; linarith
  have hinv_md : MDiffAt (fun y ↦ (a (f y))⁻¹) x := (ha.comp_mdifferentiableAt hf1).inv ha_pos.ne'
  have hcongr : leviCivitaConnection I M nBar x =
      leviCivitaConnection I M ((fun y ↦ (a (f y))⁻¹) • mgradient I f) x :=
    (leviCivitaConnection_congr_of_eventuallyEq (hinv_md.smul_section hG)
      (hn.mono fun _ hy ↦ hy.symm)).symm
  have hinv_deriv : mvfderiv I (fun y ↦ (a (f y))⁻¹) x (nBar x) =
      -(a (f x))⁻¹ * deriv a (f x) := by
    have hinv_a : HasDerivAt (fun t ↦ (a t)⁻¹) (-deriv a (f x) / a (f x) ^ 2) (f x) :=
      ha.hasDerivAt.inv ha_pos.ne'
    have heuler : mvfderiv I f x (nBar x) = a (f x) := by
      rw [hn.self_of_nhds, map_smul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq, hnorm,
        smul_eq_mul, sq, ← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
    change mvfderiv I ((fun t ↦ (a t)⁻¹) ∘ f) x (nBar x) = _
    rw [mvfderiv_comp_real hinv_a.differentiableAt hf1 (nBar x), hinv_a.deriv, heuler]
    field_simp [ha_pos.ne']
  rw [hcongr, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hG hinv_md,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hinv_deriv, hn.self_of_nhds,
    map_smul, hcovG, smul_smul, smul_smul, ← add_smul,
    show (a (f x))⁻¹ * (a (f x))⁻¹ * (a (f x) * deriv a (f x)) + -(a (f x))⁻¹ * deriv a (f x) = 0
      by field_simp [ha_pos.ne']; ring, zero_smul]

end Isoparametric

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

local notation3 "E2" => EuclideanSpace ℝ (Fin 2)
local notation3 "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

private theorem gradient_norm_sq_euclideanTwo (x : E2) :
    gradient (fun y : E2 ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hfd : HasFDerivAt (fun y : E2 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
  rw [gradient, hfd.fderiv]
  apply (InnerProductSpace.toDual ℝ E2).injective
  ext v; simp [InnerProductSpace.toDual_apply_apply]

/-- **Positive transnormal witness**: `f(x) = ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` is Riemannian
transnormal on `{0}ᶜ` with profile `a(t) = 2 √t`. -/
theorem isRiemannianTransnormalOn_norm_sq_euclideanTwo :
    IsRiemannianTransnormalOn I2 {(0 : E2)}ᶜ (fun x : E2 ↦ ‖x‖ ^ 2) (fun t ↦ 2 * Real.sqrt t) := by
  rw [isRiemannianTransnormalOn_iff_norm_mgradient]
  intro x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hx)
  have hsqrt : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq hx0.le
  refine ⟨by rw [hsqrt]; positivity, ?_⟩
  rw [norm_mgradient_eq_norm_gradient_of_eq rfl, gradient_norm_sq_euclideanTwo, norm_smul,
    Real.norm_ofNat, hsqrt]

/-- **Positive isoparametric witness**: `f(x) = ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` is Riemannian
isoparametric on `{0}ᶜ` with profiles `a(t) = 2 √t` and `b(t) = 4`. -/
theorem isRiemannianIsoparametricOn_norm_sq_euclideanTwo :
    IsRiemannianIsoparametricOn I2 {(0 : E2)}ᶜ
      (fun x : E2 ↦ ‖x‖ ^ 2) (fun t ↦ 2 * Real.sqrt t) (fun _ ↦ 4) := by
  rw [isRiemannianIsoparametricOn_iff]
  refine ⟨isRiemannianTransnormalOn_norm_sq_euclideanTwo, fun x _ ↦ ?_⟩
  rw [laplaceBeltrami_norm_sq, finrank_euclideanSpace, Fintype.card_fin]; norm_num

/-- For `x ≠ 0` in `EuclideanSpace ℝ (Fin 2)`, the radial unit normal `nBar(x) = ‖x‖⁻¹ • x`
satisfies `H_α(x) = -‖x‖⁻¹` and `∇_{nBar} nBar = 0`. -/
theorem riemannianMeanCurvature_and_geodesicNormal_radial_euclideanTwo {x : E2} (hx : x ≠ 0) :
    let nBar : Π y : E2, TangentSpace I2 y := fun y ↦ (tangentSpaceCastModel I2 y).symm (‖y‖⁻¹ • y)
    riemannianMeanCurvature I2 nBar x = -(‖x‖⁻¹) ∧
      leviCivitaConnection I2 E2 nBar x (nBar x) = 0 := by
  intro nBar
  have hxmem : x ∈ ({(0 : E2)}ᶜ : Set E2) := Set.mem_compl_singleton_iff.2 hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hf : ContMDiffAt I2 𝓘(ℝ) 2 (fun y : E2 ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ (E := E2) (n := 2)).contDiffAt.contMDiffAt
  have ha : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (‖x‖⁻¹) (‖x‖ ^ 2) := by
    have h1 := (Real.hasDerivAt_sqrt (sq_pos_of_pos hxpos).ne').const_mul 2
    rwa [show 2 * (1 / (2 * Real.sqrt (‖x‖ ^ 2))) = ‖x‖⁻¹ by
      rw [Real.sqrt_sq hxpos.le]; field_simp [hxpos.ne']] at h1
  have hn_ev : ∀ᶠ y in 𝓝 x,
      nBar y = (2 * Real.sqrt (‖y‖ ^ 2))⁻¹ • mgradient I2 (fun z ↦ ‖z‖ ^ 2) y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hxmem] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hy)
    have hmg : mgradient I2 (fun z ↦ ‖z‖ ^ 2) y =
        (tangentSpaceCastModel I2 y).symm ((2 : ℝ) • y) := by
      rw [mgradient_eq_gradient, gradient_norm_sq_euclideanTwo]; rfl
    rw [hmg, Real.sqrt_sq hypos.le, ← map_smul, smul_smul,
      show (2 * ‖y‖)⁻¹ * 2 = ‖y‖⁻¹ by field_simp [hypos.ne']]
  have hgeo := leviCivitaConnection_unitNormal_self_eq_zero_of_isRiemannianTransnormalOn
    isOpen_compl_singleton hxmem isRiemannianTransnormalOn_norm_sq_euclideanTwo hf
    ha.differentiableAt hn_ev
  have hlap := laplaceBeltrami_eq_mul_deriv_sub_mul_riemannianMeanCurvature
    hxmem isRiemannianTransnormalOn_norm_sq_euclideanTwo hf ha.differentiableAt hn_ev
  rw [laplaceBeltrami_norm_sq, finrank_euclideanSpace, Fintype.card_fin, ha.deriv,
    Real.sqrt_sq hxpos.le] at hlap
  refine ⟨mul_left_cancel₀ (by positivity : (2 * ‖x‖ : ℝ) ≠ 0) ?_, hgeo⟩
  have h2 : 2 * ‖x‖ * ‖x‖⁻¹ = 2 := by field_simp [hxpos.ne']
  have hmul : 2 * ‖x‖ * riemannianMeanCurvature I2 nBar x = -2 := by norm_num at hlap; linarith
  rw [hmul]; field_simp [hxpos.ne']

/-- **Negative transnormal witness**: `g(x) = x₀² + 2 x₁²` on `EuclideanSpace ℝ (Fin 2)` is not
Riemannian transnormal on `{0}ᶜ`. -/
theorem not_isRiemannianTransnormalOn_anisotropic_euclideanTwo :
    ¬ ∃ a : ℝ → ℝ, IsRiemannianTransnormalOn I2 {(0 : E2)}ᶜ
      (fun x : E2 ↦ (x 0) ^ 2 + 2 * (x 1) ^ 2) a := by
  rintro ⟨a, ha⟩
  rw [isRiemannianTransnormalOn_iff_norm_mgradient] at ha
  let L0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let L1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e0 : E2 := EuclideanSpace.single 0 1; let e1 : E2 := EuclideanSpace.single 1 1
  have hgrad (x : E2) : gradient (fun y : E2 ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2) x =
      (2 * x 0) • e0 + (4 * x 1) • e1 := by
    have hd0 : HasFDerivAt (fun y : E2 ↦ (L0 y) ^ 2) ((2 * x 0) • L0) x := by
      convert (L0.hasFDerivAt (x := x)).pow 2 using 1; simp [L0, nsmul_eq_mul]
    have hd1 : HasFDerivAt (fun y : E2 ↦ 2 * (L1 y) ^ 2) ((4 * x 1) • L1) x := by
      convert ((L1.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ) using 1
      rw [smul_smul]; congr 1; simp [L1, nsmul_eq_mul]; ring
    have hd : HasFDerivAt (fun y : E2 ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2)
        ((2 * x 0) • L0 + (4 * x 1) • L1) x := hd0.add hd1
    rw [gradient, hd.fderiv]; apply (InnerProductSpace.toDual ℝ E2).injective; ext v
    simp only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      add_apply, smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left, L0, L1, e0, e1,
      EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real]; rfl
  let x1 : E2 := (Real.sqrt 2)⁻¹ • e1
  have hx0_mem : e0 ∈ ({(0 : E2)}ᶜ : Set E2) := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e0] at this
  have hx1_mem : x1 ∈ ({(0 : E2)}ᶜ : Set E2) := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) 1; simp [x1, e1] at this
  have hgx0 : (e0 0) ^ 2 + 2 * (e0 1) ^ 2 = 1 := by simp [e0]
  have hgx1 : (x1 0) ^ 2 + 2 * (x1 1) ^ 2 = 1 := by
    rw [show x1 0 = 0 by simp [x1, e1], show x1 1 = (Real.sqrt 2)⁻¹ by simp [x1, e1],
      zero_pow two_ne_zero, zero_add, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h0 := (ha e0 hx0_mem).2; have h1 := (ha x1 hx1_mem).2
  rw [hgx0, norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad] at h0
  rw [hgx1, norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad] at h1
  have hn0 : ‖(2 * e0 0) • e0 + (4 * e0 1) • e1‖ = 2 := by
    rw [show (2 * e0 0) • e0 + (4 * e0 1) • e1 = (2 : ℝ) • e0 by simp [e0],
      norm_smul, Real.norm_ofNat]; simp [e0]
  have hn1 : ‖(2 * x1 0) • e0 + (4 * x1 1) • e1‖ = 4 * (Real.sqrt 2)⁻¹ := by
    rw [show (2 * x1 0) • e0 + (4 * x1 1) • e1 = (4 * (Real.sqrt 2)⁻¹) • e1 by simp [x1, e1],
      norm_smul, Real.norm_of_nonneg (by positivity)]; simp [e1]
  rw [hn0] at h0; rw [hn1] at h1
  have hsq : (2 : ℝ) ^ 2 = (4 * (Real.sqrt 2)⁻¹) ^ 2 := congrArg (· ^ 2) (h0.trans h1.symm)
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq; norm_num at hsq

/-- **Non-geodesic unit-normal witness**: on `EuclideanSpace ℝ (Fin 2)`, the smooth unit normal
field `nBar(x) = (cos x₁, sin x₁)` has nonvanishing acceleration `∇_{nBar} nBar ≠ 0` at `(0, 0)`
(so it is NOT geodesic), yet satisfies `mul_weightedMeanCurvature_eq_general` with `ρ = 1`,
`B = e₁`, `Λ = 1 + r`, `Λ_q = 0`, `Λ_r = 1`. -/
theorem mul_weightedMeanCurvature_eq_general_nonGeodesic_euclideanTwo :
    let e0 : E2 := EuclideanSpace.single 0 1
    let e1 : E2 := EuclideanSpace.single 1 1
    let nBar : Π x : E2, TangentSpace I2 x := fun x ↦
      (tangentSpaceCastModel I2 x).symm (Real.cos (x 0) • e0 + Real.sin (x 0) • e1)
    let B : Π x : E2, TangentSpace I2 x := fun x ↦ (tangentSpaceCastModel I2 x).symm e1
    let Λ : E2 → ℝ := fun x ↦ 1 + inner ℝ (B x) (nBar x)
    let n : Π x : E2, TangentSpace I2 x := fun x ↦
      Λ x • nBar x + (B x - inner ℝ (B x) (nBar x) • nBar x)
    leviCivitaConnection I2 E2 nBar 0 (nBar 0) ≠ 0 ∧
      (1 : ℝ) * weightedMeanCurvature I2 (fun _ ↦ 1) n 0 =
        Λ 0 * riemannianMeanCurvature I2 nBar 0 -
          generalMeanCurvatureCorrection I2 (fun _ ↦ 1) B nBar (fun _ ↦ 0) (fun _ ↦ 1) 0 := by
  intro e0 e1 nBar B Λ n
  let L0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL0 : ∀ x : E2, L0 x = x 0 := fun _ ↦ rfl
  have hnBar_fd : ∀ x : E2, HasFDerivAt
      (fun y : E2 ↦ Real.cos (y 0) • e0 + Real.sin (y 0) • e1)
      (((-Real.sin (x 0)) • L0).smulRight e0 + ((Real.cos (x 0)) • L0).smulRight e1) x := by
    intro x
    have hcos : HasFDerivAt (fun y : E2 ↦ Real.cos (L0 y)) ((-Real.sin (x 0)) • L0) x := by
      simpa only [Function.comp_def, hL0] using (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x
        L0.hasFDerivAt
    have hsin : HasFDerivAt (fun y : E2 ↦ Real.sin (L0 y)) ((Real.cos (x 0)) • L0) x := by
      simpa only [Function.comp_def, hL0] using (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
        L0.hasFDerivAt
    exact (hcos.smul_const e0).add (hsin.smul_const e1)
  have hnBar_md : MDiffAt (T% nBar) 0 :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hnBar_fd 0).differentiableAt
  have hB_md : MDiffAt (T% B) 0 :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const e1)
  have hΛ_md : MDiffAt Λ 0 :=
    mdifferentiableAt_const.add (mdifferentiableAt_inner hB_md hnBar_md)
  have hn_md : MDiffAt (T% n) 0 :=
    mdifferentiableAt_add_section (hΛ_md.smul_section hnBar_md)
      (mdifferentiableAt_tangentialPart hB_md hnBar_md)
  have hunit : ∀ᶠ y in 𝓝 (0 : E2), ‖nBar y‖ = 1 := Filter.Eventually.of_forall fun y ↦ by
    have hsq : ‖nBar y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (Real.cos (y 0) • e0 + Real.sin (y 0) • e1)
        (Real.cos (y 0) • e0 + Real.sin (y 0) • e1) = 1
      rw [real_inner_self_eq_norm_sq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        show ‖e0‖ = 1 by simp [e0], show ‖e1‖ = 1 by simp [e1],
        show inner ℝ e0 e1 = 0 by simp [e0, e1, EuclideanSpace.inner_single_left]]
      simp [sq_abs, Real.cos_sq_add_sin_sq]
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (nBar y)])
  have hacc_ne : leviCivitaConnection I2 E2 nBar 0 (nBar 0) ≠ 0 := by
    intro h0
    have hlc := leviCivitaConnection_eq_fderiv_model_space (F := E2) (V := nBar) (x := (0 : E2))
      (hnBar_fd 0).differentiableAt (Real.cos ((0 : E2) 0) • e0 + Real.sin ((0 : E2) 0) • e1)
    have hlc' : tangentSpaceCastModel I2 (0 : E2)
        (leviCivitaConnection I2 E2 nBar 0 (nBar 0)) = e1 := by
      rw [show nBar 0 = (tangentSpaceCastModel I2 0).symm
        (Real.cos ((0 : E2) 0) • e0 + Real.sin ((0 : E2) 0) • e1) from rfl, hlc]
      change fderiv ℝ (fun y : E2 ↦ Real.cos (y 0) • e0 + Real.sin (y 0) • e1) 0
        (Real.cos ((0 : E2) 0) • e0 + Real.sin ((0 : E2) 0) • e1) = e1
      rw [(hnBar_fd 0).fderiv]; simp [L0, e0, e1]
    rw [h0, map_zero] at hlc'
    have := congrFun (congrArg WithLp.ofLp hlc'.symm) 1; simp [e1] at this
  refine ⟨hacc_ne, ?_⟩
  have hchain : mvfderiv I2 Λ 0 (nBar 0) =
      (0 : ℝ) * mvfderiv I2 (fun _ : E2 ↦ (1 : ℝ)) 0 (nBar 0) +
        (1 : ℝ) * mvfderiv I2 (fun y ↦ inner ℝ (B y) (nBar y)) 0 (nBar 0) := by
    have hadd : mvfderiv I2 Λ 0 =
        mvfderiv I2 (fun _ : E2 ↦ (1 : ℝ)) 0 +
          mvfderiv I2 (fun y ↦ inner ℝ (B y) (nBar y)) 0 :=
      mvfderiv_add mdifferentiableAt_const (mdifferentiableAt_inner hB_md hnBar_md)
    rw [hadd, add_apply, mvfderiv_const, zero_apply, zero_add, zero_mul, zero_add, one_mul]
  exact mul_weightedMeanCurvature_eq_general (ρ := fun _ : E2 ↦ (1 : ℝ))
    (q := fun _ : E2 ↦ (1 : ℝ)) (Λ := Λ) (Λq := fun _ : E2 ↦ (0 : ℝ))
    (Λr := fun _ : E2 ↦ (1 : ℝ)) (B := B) (nBar := nBar) (n := n) (x := (0 : E2))
    one_pos mdifferentiableAt_const hnBar_md hB_md hΛ_md mdifferentiableAt_const hn_md hunit
    (Filter.Eventually.of_forall fun y ↦ by simp [n]) hchain

end Witnesses
end TauCeti.Manifold
