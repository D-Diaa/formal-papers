module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckField
public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Volume-Normalized Ricci Flow, Gradient Lie Derivatives, and Zonal Harmonics on $S^3$

This module develops three reusable components for Ricci flow and spectral analysis on spheres:

1. **Volume-normalized Ricci flow (`RiemannianGeometry`)**:
   - `RiemannianGeometry.averageScalarCurvature`: the volume-averaged scalar curvature
     `r_g = (∫_M R_g dV_g) / Vol(M, g)` on a compact Riemannian manifold.
   - `RiemannianGeometry.IsNormalizedRicciFlowOn`: the volume-normalized Ricci flow PDE
     `∂_t g(t) = -2 Ric_{g(t)} + (2 / n) r_{g(t)} g(t)`.
   - `RiemannianGeometry.isNormalizedRicciFlowOn_const_of_einstein`: any constant Einstein metric
     with positive volume and positive dimension solves the volume-normalized Ricci flow.
2. **Lie derivative of gradient vector fields and Obata equation on `S^n` (`RiemannianGeometry`)**:
   - `RiemannianGeometry.lieDerivMetric_mgradient_of_eq_inner`: `ℒ_{grad f} g = 2 Hess_g f`
     for a `ContMDiffRiemannianMetric` matching the installed `RiemannianBundle`.
   - `RiemannianGeometry.hessian_height_sphere` and
     `RiemannianGeometry.lieDerivMetric_mgradient_height_sphere`: on the round unit sphere `S^n`,
     height functions `q ↦ ⟪a, q⟫` satisfy `Hess(h_a) = -h_a g` and `ℒ_{grad h_a} g = -2 h_a g`.
3. **Zonal spherical harmonics on `S^3` and polar radial Laplacian (`MvPolynomial` &
   `RiemannianGeometry`)**:
   - `MvPolynomial.homogenizedChebyshev`: homogenized Chebyshev polynomials of the second kind
     `H_ℓ ∈ ℝ[X₀, X₁, X₂, X₃]`.
   - `MvPolynomial.homogenizedChebyshev_mem_harmonicSubmodule`:
     `H_ℓ ∈ harmonicSubmodule (Fin 4) ℝ ℓ`.
   - `MvPolynomial.eval_homogenizedChebyshev_polar`: polar evaluation
     `H_ℓ(sin ξ u₀, sin ξ u₁, sin ξ u₂, cos ξ) = sin((ℓ + 1) ξ) / sin ξ`.
   - `MvPolynomial.laplaceBeltrami_homogenizedChebyshev_sphere`: spherical eigenvalue
     `Δ_{S³} H_ℓ = -ℓ (ℓ + 2) H_ℓ`.
   - `RiemannianGeometry.laplaceBeltrami_zonal_sphere_fin_four` and
     `RiemannianGeometry.laplaceBeltrami_arccos_sphere_fin_four`: polar radial Laplace–Beltrami
     formula `Δ_{S³}(g(q₃)) = w''(ξ) + 2 cot ξ · w'(ξ)` where `w(θ) = g(cos θ)`, together with
     concrete witnesses for `ℓ = 0, 1, 2, 3`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open Topology
open scoped ContDiff InnerProductSpace Laplacian Manifold RealInnerProductSpace TauCeti Topology

namespace RiemannianGeometry

open TauCeti.Manifold

/-! ### 1. Volume-Normalized Ricci Flow -/

section NormalizedRicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Average scalar curvature `r_g = (∫_M R_g dV_g) / Vol(M, g)` of a smooth Riemannian metric `g`
on a compact manifold `M`. -/
def averageScalarCurvature (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  (∫ x, metricScalarCurvature g x ∂(metricRiemannianVolume I M g)) / metricTotalVolume I M g

/-- Definitional unfolding of `averageScalarCurvature`. -/
theorem averageScalarCurvature_def (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    averageScalarCurvature I M g =
      (∫ x, metricScalarCurvature g x ∂(metricRiemannianVolume I M g)) /
        metricTotalVolume I M g := by
  rfl

/-- If `g` has constant scalar curvature `c` and positive finite volume, then its average scalar
curvature equals `c`. -/
theorem averageScalarCurvature_eq_const
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {c : ℝ}
    (hscal : ∀ x, metricScalarCurvature g x = c)
    (hvol : 0 < metricTotalVolume I M g)
    (hfin : metricRiemannianVolume I M g Set.univ ≠ ⊤) :
    averageScalarCurvature I M g = c := by
  have hfinite : IsFiniteMeasure (metricRiemannianVolume I M g) := ⟨hfin.lt_top⟩
  rw [averageScalarCurvature_def, integral_congr_ae (Eventually.of_forall hscal), integral_const,
    smul_eq_mul, ← metricTotalVolume_def, mul_div_cancel_left₀ c hvol.ne']

/-- A smooth 1-parameter family of Riemannian metrics `g` on a compact manifold `M` solves the
**volume-normalized Ricci flow PDE** `∂_t g(t) = -2 Ric_{g(t)} + (2 / n) r_{g(t)} g(t)` on
`s : Set ℝ` if `(t, x) ↦ g(t)_x` is jointly `C^∞` on `s ×ˢ univ` and `τ ↦ g(τ)_x(v, w)` has
derivative `-2 Ric_{g(t)}(v, w) + (2 / n) r_{g(t)} g(t)_x(v, w)` at every `t ∈ s`. -/
structure IsNormalizedRicciFlowOn
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x` into the tangent bilinear-form bundle. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2))
    (s ×ˢ Set.univ)
  /-- Pointwise normalized Ricci flow PDE on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (leviCivitaConnection I (WithMetric (g t))).ricciTensor
        (WithMetric.toWithMetric (g t) x)
        (mfderiv I I (WithMetric.toWithMetric (g t)) x v)
        (mfderiv I I (WithMetric.toWithMetric (g t)) x w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalarCurvature I M (g t) *
          (g t).inner x v w) t

/-- Characterization of `IsNormalizedRicciFlowOn` in terms of its `smooth` and `flow` fields. -/
theorem isNormalizedRicciFlowOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} :
    IsNormalizedRicciFlowOn g s ↔
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g q.1).inner q.2))
        (s ×ˢ Set.univ) ∧
        ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
          let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
          HasDerivAt (fun τ ↦ (g τ).inner x v w)
            (-2 * (leviCivitaConnection I (WithMetric (g t))).ricciTensor
              (WithMetric.toWithMetric (g t) x)
              (mfderiv I I (WithMetric.toWithMetric (g t)) x v)
              (mfderiv I I (WithMetric.toWithMetric (g t)) x w) +
              (2 / (Module.finrank ℝ E : ℝ)) * averageScalarCurvature I M (g t) *
                (g t).inner x v w) t :=
  ⟨fun h ↦ ⟨h.smooth, h.flow⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Restricting a normalized Ricci flow to a smaller time subset preserves
`IsNormalizedRicciFlowOn`. -/
theorem IsNormalizedRicciFlowOn.mono
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsNormalizedRicciFlowOn g s) (hss' : s' ⊆ s) :
    IsNormalizedRicciFlowOn g s' where
  smooth := hg.smooth.mono (Set.prod_mono hss' Subset.rfl)
  flow t ht := hg.flow t (hss' ht)

/-- A static Einstein metric `g₀` (`Ric_{g₀} = κ g₀`) with positive volume and positive dimension
is a stationary solution of the volume-normalized Ricci flow on `Set.univ`. -/
theorem isNormalizedRicciFlowOn_const_of_einstein
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {κ : ℝ}
    (hric : ∀ (x : M) (v w : TangentSpace I x),
      let _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space
      (leviCivitaConnection I (WithMetric g₀)).ricciTensor
        (WithMetric.toWithMetric g₀ x)
        (mfderiv I I (WithMetric.toWithMetric g₀) x v)
        (mfderiv I I (WithMetric.toWithMetric g₀) x w) = κ * g₀.inner x v w)
    (hvol : 0 < metricTotalVolume I M g₀)
    (hfin : metricRiemannianVolume I M g₀ Set.univ ≠ ⊤)
    (hdim : 0 < Module.finrank ℝ E) :
    IsNormalizedRicciFlowOn (fun _ ↦ g₀) Set.univ where
  smooth := (g₀.contMDiff.comp contMDiff_snd).contMDiffOn
  flow t _ x v w := by
    let _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space
    have hscal : ∀ y : M, metricScalarCurvature g₀ y = (Module.finrank ℝ E : ℝ) * κ := by
      intro y
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
        Bundle.instIsContMDiffRiemannianBundle g₀
      let b := stdOrthonormalBasis ℝ (TangentSpace I y)
      rw [metricScalarCurvature_eq_scalarCurvature g₀ (fun _ _ _ ↦ rfl) y,
        (leviCivitaConnection I M).scalarCurvature_eq_sum y b]
      have hterm : ∀ i, (leviCivitaConnection I M).ricciTensor y (b i) (b i) = κ := by
        intro i
        have h1 := (ricciTensor_toNondegenerateMetric_eq_leviCivita g₀ (fun _ _ _ ↦ rfl)
          y (b i) (b i)).symm
        have h2 := ricciTensor_toNondegenerateMetric_eq_withMetric g₀ y (b i) (b i)
        have h3 := hric y (b i) (b i)
        have hb1 : g₀.inner y (b i) (b i) = 1 := by
          change inner ℝ (b i) (b i) = 1
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
        rw [h1, h2, h3, hb1, mul_one]
      have hdim_eq : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E := rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim_eq, nsmul_eq_mul]
    have havg : averageScalarCurvature I M g₀ = (Module.finrank ℝ E : ℝ) * κ :=
      averageScalarCurvature_eq_const hscal hvol hfin
    have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
    refine (hasDerivAt_const t (g₀.inner x v w)).congr_deriv ?_
    rw [hric x v w, havg]
    field_simp [hdim_ne]
    ring

end NormalizedRicciFlow

/-! ### 2. Lie Derivative of Gradient Vector Fields and Obata Equation on `S^n` -/

section GradientLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
/-- For a smooth function `f : M → ℝ`, the Lie derivative of a compatible Riemannian metric `g`
along the Riemannian gradient `grad f` equals twice the Riemannian Hessian:
`(ℒ_{grad f} g)_x(v, w) = 2 Hess_g(f)_x(v, w)`. -/
theorem lieDerivMetric_mgradient_of_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (u z : TangentSpace I y), g.inner y u z = inner ℝ u z)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric g (fun y ↦ Manifold.mgradient I f y) x v w = 2 * hessian I f x v w := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have hgrad_md : MDiffAt (T% (fun y ↦ Manifold.mgradient I f y)) x :=
    mdifferentiable_mgradient (I := I) hf2 x
  have hcomm : inner ℝ v ((leviCivitaConnection I M) (mgradient I f) x w) =
      inner ℝ ((leviCivitaConnection I M) (mgradient I f) x w) v := real_inner_comm _ _
  rw [lieDerivMetric_eq_leviCivita g hg hgrad_md v w, ← hessian_def, hcomm, ← hessian_def,
    hessian_symm x (hf2 x) w v]
  ring

end GradientLieDeriv

section SphereObata

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- **Obata Hessian equation on `S^n`**: for any `a : E`, the height function
`h_a(q) = ⟪a, q⟫` on the unit round sphere `S^n ⊂ E` satisfies
`Hess_{S^n}(h_a)_p(u, v) = -⟪a, p⟫ ⟪u, v⟫`. -/
theorem hessian_height_sphere
    (a : E) (p : sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) p) :
    hessian (𝓡 n) (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p u v =
      -inner ℝ a (p : E) * inner ℝ u v := by
  let F : E → ℝ := innerSL ℝ a
  have hF : ContDiffAt ℝ 2 F (p : E) := (innerSL ℝ a).contDiff.contDiffAt
  have hcomp : (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) =
      F ∘ ((↑) : sphere (0 : E) 1 → E) := rfl
  have hDF1 : fderiv ℝ F = fun _ ↦ innerSL ℝ a :=
    funext fun x ↦ (innerSL ℝ a).fderiv
  have hDF2 : fderiv ℝ (fderiv ℝ F) (p : E) = 0 := by
    rw [hDF1]
    simp
  rw [hcomp, TauCeti.hessian_comp_coe_sphere hF u v, hDF2, zero_apply, zero_apply, hDF1,
    innerSL_apply_apply]
  ring

/-- **Conformal Killing / Lie-derivative equation for height gradients on `S^n`**:
for the round metric `g_round` on `S^n` and any `a : E`,
`(ℒ_{grad h_a} g_round)_p(u, v) = -2 ⟪a, p⟫ ⟪u, v⟫`. -/
theorem lieDerivMetric_mgradient_height_sphere
    (a : E) (p : sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) p) :
    lieDerivMetric ((sphereRoundMetric (E := E) (n := n)).ofLE le_top)
      (fun y ↦ Manifold.mgradient (𝓡 n) (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) y)
      p u v =
      -2 * inner ℝ a (p : E) * inner ℝ u v := by
  have hg : ∀ y (w₁ w₂ : TangentSpace (𝓡 n) y),
      ((sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top).inner y w₁ w₂ =
        inner ℝ w₁ w₂ :=
    fun y w₁ w₂ ↦ by
      rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) :=
    ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  rw [lieDerivMetric_mgradient_of_eq_inner _ hg hf p u v, hessian_height_sphere a p u v]
  ring

end SphereObata

end RiemannianGeometry

/-! ### 3. Zonal Spherical Harmonics on `S^3` and Polar Radial Laplacian -/

namespace MvPolynomial

section HomogenizedChebyshev

/-- Homogenized Chebyshev polynomials of the second kind in four variables `X₀, X₁, X₂, X₃`:
`H_0 = 1`, `H_1 = 2 X_3`, and
`H_{ℓ + 2} = 2 X_3 H_{ℓ + 1} - (X_0^2 + X_1^2 + X_2^2 + X_3^2) H_ℓ`. -/
def homogenizedChebyshev : ℕ → MvPolynomial (Fin 4) ℝ
  | 0 => 1
  | 1 => 2 * X 3
  | ℓ + 2 =>
      2 * X 3 * homogenizedChebyshev (ℓ + 1) -
        (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * homogenizedChebyshev ℓ

/-- Definitional unfolding of `homogenizedChebyshev`. -/
theorem homogenizedChebyshev_def (ℓ : ℕ) :
    homogenizedChebyshev ℓ = match ℓ with
      | 0 => 1
      | 1 => 2 * X 3
      | k + 2 =>
          2 * X 3 * homogenizedChebyshev (k + 1) -
            (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * homogenizedChebyshev k := by
  cases ℓ with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m => rfl

/-- Base case `ℓ = 0` of `homogenizedChebyshev`. -/
@[simp]
theorem homogenizedChebyshev_zero : homogenizedChebyshev 0 = 1 := by rfl

/-- Base case `ℓ = 1` of `homogenizedChebyshev`. -/
@[simp]
theorem homogenizedChebyshev_one : homogenizedChebyshev 1 = 2 * X 3 := by rfl

/-- Three-term recurrence for `homogenizedChebyshev`. -/
@[simp]
theorem homogenizedChebyshev_succ_succ (ℓ : ℕ) :
    homogenizedChebyshev (ℓ + 2) =
      2 * X 3 * homogenizedChebyshev (ℓ + 1) -
        (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * homogenizedChebyshev ℓ := by
  rfl

private theorem normSq_fin_four_eq :
    normSq (Fin 4) ℝ = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
  rw [normSq_def, Fin.sum_univ_four]

private theorem pderiv_three_normSq_fin_four :
    pderiv (3 : Fin 4) (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 : MvPolynomial (Fin 4) ℝ) =
      2 * X 3 := by
  rw [← normSq_fin_four_eq, pderiv_normSq]

private theorem pderiv_two_mul_X_three (i : Fin 4) :
    pderiv i (2 * X 3 : MvPolynomial (Fin 4) ℝ) = if i = 3 then 2 else 0 := by
  have h2 : pderiv i (2 : MvPolynomial (Fin 4) ℝ) = 0 := by
    simpa using (pderiv i).map_natCast 2
  rw [pderiv_mul, h2, zero_mul, zero_add, pderiv_X]
  split_ifs with hi
  · subst hi; simp
  · simp [Ne.symm hi]

/-- Partial derivative of `H_{ℓ + 1}` with respect to `X_3`:
`∂_3 H_{ℓ + 1} = (ℓ + 2) • H_ℓ`. -/
theorem pderiv_three_homogenizedChebyshev (ℓ : ℕ) :
    pderiv (3 : Fin 4) (homogenizedChebyshev (ℓ + 1)) =
      ((ℓ : ℝ) + 2) • homogenizedChebyshev ℓ := by
  have h2 : pderiv (3 : Fin 4) (2 : MvPolynomial (Fin 4) ℝ) = 0 := by
    simpa using (pderiv (3 : Fin 4)).map_natCast 2
  induction ℓ using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, homogenizedChebyshev_one, pderiv_mul, h2, zero_mul, zero_add, pderiv_X_self,
      mul_one, homogenizedChebyshev_zero]
    simp only [Algebra.smul_def, CharP.cast_eq_zero, zero_add, map_ofNat, mul_one]
  | one =>
    rw [homogenizedChebyshev_succ_succ, map_sub, pderiv_mul, pderiv_mul, pderiv_mul, h2, zero_mul,
      zero_add, pderiv_X_self, mul_one, pderiv_three_normSq_fin_four]
    simp only [homogenizedChebyshev_zero, homogenizedChebyshev_one, pderiv_one, mul_zero,
      add_zero, pderiv_mul, h2, zero_mul, zero_add, pderiv_X_self, mul_one, Nat.cast_one,
      Algebra.smul_def, map_add, map_one, map_ofNat]
    ring
  | more k ih0 ih1 =>
    rw [homogenizedChebyshev_succ_succ, map_sub, pderiv_mul, pderiv_mul, pderiv_mul, h2, zero_mul,
      zero_add, pderiv_X_self, mul_one, pderiv_three_normSq_fin_four, ih1, ih0,
      homogenizedChebyshev_succ_succ]
    simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one,
      map_ofNat, map_natCast]
    ring

/-- `homogenizedChebyshev ℓ` is homogeneous of total degree `ℓ`. -/
theorem homogenizedChebyshev_isHomogeneous (ℓ : ℕ) :
    (homogenizedChebyshev ℓ).IsHomogeneous ℓ := by
  have h2X : (2 * X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := by
    rw [show (2 : MvPolynomial (Fin 4) ℝ) = C (2 : ℝ) from rfl]
    simpa [zero_add] using (isHomogeneous_C (Fin 4) (2 : ℝ)).mul (isHomogeneous_X ℝ (3 : Fin 4))
  induction ℓ using Nat.twoStepInduction with
  | zero =>
    simpa using isHomogeneous_one (Fin 4) ℝ
  | one =>
    exact h2X
  | more k ih0 ih1 =>
    have ht1 : (2 * X 3 * homogenizedChebyshev (k + 1)).IsHomogeneous (k + 2) := by
      simpa [add_comm, add_left_comm, add_assoc] using h2X.mul ih1
    have ht2 : ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) *
        homogenizedChebyshev k).IsHomogeneous (k + 2) := by
      rw [← normSq_fin_four_eq, add_comm k 2]
      exact (isHomogeneous_normSq (Fin 4) ℝ).mul ih0
    exact ht1.sub ht2

/-- Every `homogenizedChebyshev ℓ` is harmonic: `Δ H_ℓ = 0`. -/
theorem laplacian_homogenizedChebyshev (ℓ : ℕ) :
    laplacian (homogenizedChebyshev ℓ) = 0 := by
  have h2X : (2 * X 3 : MvPolynomial (Fin 4) ℝ) = (2 : ℝ) • X 3 := by
    rw [Algebra.smul_def, map_ofNat]
  have hlap2X : laplacian (2 * X 3 : MvPolynomial (Fin 4) ℝ) = 0 := by
    rw [h2X, map_smul, laplacian_X, smul_zero]
  induction ℓ using Nat.twoStepInduction with
  | zero =>
    simpa using laplacian_C (1 : ℝ)
  | one =>
    rw [homogenizedChebyshev_one]
    exact hlap2X
  | more k ih0 ih1 =>
    rw [homogenizedChebyshev_succ_succ, map_sub, laplacian_mul, hlap2X, zero_mul, zero_add, ih1,
      mul_zero, add_zero, Fin.sum_univ_four]
    simp only [pderiv_two_mul_X_three, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add,
      pderiv_three_homogenizedChebyshev]
    rw [← normSq_fin_four_eq, laplacian_normSq_mul (homogenizedChebyshev_isHomogeneous k), ih0,
      mul_zero, zero_add, Fintype.card_fin]
    have hcast : (algebraMap ℕ (MvPolynomial (Fin 4) ℝ)) k = C (k : ℝ) := rfl
    simp only [Algebra.smul_def, map_add, map_mul, map_ofNat, map_natCast, hcast]
    ring

/-- Every homogenized Chebyshev polynomial `H_ℓ` belongs to `harmonicSubmodule (Fin 4) ℝ ℓ`. -/
theorem homogenizedChebyshev_mem_harmonicSubmodule (ℓ : ℕ) :
    homogenizedChebyshev ℓ ∈ harmonicSubmodule (Fin 4) ℝ ℓ :=
  mem_harmonicSubmodule_iff.mpr
    ⟨homogenizedChebyshev_isHomogeneous ℓ, laplacian_homogenizedChebyshev ℓ⟩

/-- Polar evaluation of `homogenizedChebyshev ℓ`: for any unit vector `u ∈ S² ⊂ ℝ³` and `ξ ∈ ℝ`
with `sin ξ ≠ 0`,
`H_ℓ(sin ξ u₀, sin ξ u₁, sin ξ u₂, cos ξ) = sin((ℓ + 1) ξ) / sin ξ`. -/
theorem eval_homogenizedChebyshev_polar
    (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    {ξ : ℝ} (hξ : Real.sin ξ ≠ 0) (ℓ : ℕ) :
    eval (Fin.cases (Real.sin ξ * u 0) (Fin.cases (Real.sin ξ * u 1)
      (Fin.cases (Real.sin ξ * u 2) (fun _ ↦ Real.cos ξ)))) (homogenizedChebyshev ℓ) =
      Real.sin ((ℓ + 1 : ℕ) * ξ) / Real.sin ξ := by
  let x : Fin 4 → ℝ := Fin.cases (Real.sin ξ * u 0) (Fin.cases (Real.sin ξ * u 1)
    (Fin.cases (Real.sin ξ * u 2) (fun _ ↦ Real.cos ξ)))
  have hx0 : x 0 = Real.sin ξ * u 0 := rfl
  have hx1 : x 1 = Real.sin ξ * u 1 := rfl
  have hx2 : x 2 = Real.sin ξ * u 2 := rfl
  have hx3 : x 3 = Real.cos ξ := rfl
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    rw [hx0, hx1, hx2, hx3]
    calc
      (Real.sin ξ * u 0) ^ 2 + (Real.sin ξ * u 1) ^ 2 + (Real.sin ξ * u 2) ^ 2 +
          Real.cos ξ ^ 2
        = Real.sin ξ ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + Real.cos ξ ^ 2 := by ring
      _ = Real.sin ξ ^ 2 * 1 + Real.cos ξ ^ 2 := by rw [hu]
      _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]
  change eval x (homogenizedChebyshev ℓ) = Real.sin ((ℓ + 1 : ℕ) * ξ) / Real.sin ξ
  induction ℓ using Nat.twoStepInduction with
  | zero =>
    simp [div_self hξ]
  | one =>
    rw [homogenizedChebyshev_one, map_mul, eval_X, hx3]
    simp only [map_ofNat, Nat.reduceAdd, Nat.cast_ofNat]
    rw [Real.sin_two_mul]
    field_simp [hξ]
  | more k ih0 ih1 =>
    have hquad : eval x (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 : MvPolynomial (Fin 4) ℝ) = 1 := by
      simpa only [map_add, map_pow, eval_X] using hnorm
    simp only [homogenizedChebyshev_succ_succ, map_sub, map_mul, eval_X, hx3, map_ofNat, hquad,
      ih1, ih0, one_mul]
    have htrig : 2 * Real.cos ξ * Real.sin (((k + 1 + 1 : ℕ) : ℝ) * ξ) -
        Real.sin (((k + 1 : ℕ) : ℝ) * ξ) =
        Real.sin (((k + 2 + 1 : ℕ) : ℝ) * ξ) := by
      have ha : (((k + 2 + 1 : ℕ) : ℝ) * ξ) = (((k + 1 + 1 : ℕ) : ℝ) * ξ) + ξ := by
        push_cast; ring
      have hb : (((k + 1 : ℕ) : ℝ) * ξ) = (((k + 1 + 1 : ℕ) : ℝ) * ξ) - ξ := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [← mul_div_assoc, div_sub_div_same, htrig]

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Spherical harmonic eigenvalue on `S^3`**: for every `ℓ : ℕ`, the restriction of
`homogenizedChebyshev ℓ` to `S^3 ⊂ ℝ^4` is an eigenfunction of `Δ_{S^3}` with eigenvalue
`-ℓ (ℓ + 2)`. -/
theorem laplaceBeltrami_homogenizedChebyshev_sphere (ℓ : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 3)
        (sphereEval (homogenizedChebyshev ℓ) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) p =
      -((ℓ : ℝ) * ((ℓ : ℝ) + 2)) * sphereEval (homogenizedChebyshev ℓ) p := by
  rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule (n := 3) (ℓ := ℓ)
    (homogenizedChebyshev_mem_harmonicSubmodule ℓ) p]
  ring

end HomogenizedChebyshev

end MvPolynomial

/-! ### 4. Polar Radial Laplace–Beltrami Formula on `S^3` and Concrete Witnesses -/

namespace RiemannianGeometry

open TauCeti.Manifold

section PolarRadialLaplacian

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Polar radial Laplace–Beltrami formula on `S^3`**: if `g : ℝ → ℝ` is `C^2` at `cos ξ` with
`sin ξ ≠ 0` and `p ∈ S^3 ⊂ ℝ^4` satisfies `p_3 = cos ξ`, then setting `w(θ) = g(cos θ)`,
`Δ_{S^3}(q ↦ g(q_3))(p) = w''(ξ) + 2 (cos ξ / sin ξ) w'(ξ)`. -/
theorem laplaceBeltrami_zonal_sphere_fin_four
    (g : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ξ : ℝ)
    (hξ : Real.sin ξ ≠ 0) (hp : (p : EuclideanSpace ℝ (Fin 4)) 3 = Real.cos ξ)
    (hg : ContDiffAt ℝ 2 g (Real.cos ξ)) :
    let w : ℝ → ℝ := fun θ ↦ g (Real.cos θ)
    laplaceBeltrami (𝓡 3)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          g ((q : EuclideanSpace ℝ (Fin 4)) 3)) p =
      deriv (deriv w) ξ + 2 * (Real.cos ξ / Real.sin ξ) * deriv w ξ := by
  intro w
  let E4 := EuclideanSpace ℝ (Fin 4)
  let π₃ : E4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).comp
      (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap
  let F : E4 → ℝ := fun x ↦ g (π₃ x)
  have hπ_p : π₃ (p : E4) = Real.cos ξ := hp
  have hF : ContDiffAt ℝ 2 F (p : E4) :=
    (hπ_p ▸ hg).comp (p : E4) π₃.contDiff.contDiffAt
  have hg_ev : ∀ᶠ y in 𝓝 (Real.cos ξ), DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hdg_cd : ContDiffAt ℝ 1 (deriv g) (Real.cos ξ) := by
    have h1 := (hg.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [fderiv_eq_smul_deriv]
  have hdg_diff : DifferentiableAt ℝ (deriv g) (Real.cos ξ) :=
    hdg_cd.differentiableAt one_ne_zero
  have hDF_ev : fderiv ℝ F =ᶠ[𝓝 (p : E4)] fun x ↦ deriv g (π₃ x) • π₃ := by
    filter_upwards [π₃.continuous.continuousAt.tendsto.eventually
      (by simpa [hπ_p] using hg_ev)] with x hx
    exact (hx.hasDerivAt.comp_hasFDerivAt x π₃.hasFDerivAt).fderiv
  have hDF1_p : fderiv ℝ F (p : E4) (p : E4) = deriv g (Real.cos ξ) * Real.cos ξ := by
    rw [hDF_ev.self_of_nhds, smul_apply, smul_eq_mul, hπ_p]
  have hDF2_hd : HasFDerivAt (fun x ↦ deriv g (π₃ x) • π₃)
      ((deriv (deriv g) (Real.cos ξ) • π₃).smulRight π₃) (p : E4) := by
    have h1 : HasFDerivAt (fun x ↦ deriv g (π₃ x))
        (deriv (deriv g) (Real.cos ξ) • π₃) (p : E4) := by
      rw [← hπ_p] at hdg_diff ⊢
      exact hdg_diff.hasDerivAt.comp_hasFDerivAt (p : E4) π₃.hasFDerivAt
    exact h1.smul_const π₃
  have hDF2_apply (u v : E4) :
      fderiv ℝ (fderiv ℝ F) (p : E4) u v = deriv (deriv g) (Real.cos ξ) * π₃ u * π₃ v := by
    rw [hDF_ev.fderiv_eq, hDF2_hd.fderiv, ContinuousLinearMap.smulRight_apply]
    rfl
  have hΔF : Δ F (p : E4) = deriv (deriv g) (Real.cos ξ) := by
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (p : E4) :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hDF_diff]
    have hsum : (∑ i : Fin 4, fderiv ℝ (fun y ↦ fderiv ℝ F y (b i)) (p : E4) (b i)) =
        ∑ i : Fin 4, deriv (deriv g) (Real.cos ξ) * π₃ (b i) * π₃ (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_clm_apply hDF_diff (differentiableAt_const _)]
      simp [hDF2_apply]
    have hb (i : Fin 4) : π₃ (b i) = Pi.single (M := fun _ : Fin 4 ↦ ℝ) i 1 3 := by
      dsimp [b, π₃]
      rw [EuclideanSpace.basisFun_apply]
      rfl
    rw [hsum, Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3]
    simp
  have hcomp : (fun q : sphere (0 : E4) 1 ↦ g ((q : E4) 3)) =
      F ∘ ((↑) : sphere (0 : E4) 1 → E4) := rfl
  have hsph := TauCeti.laplaceBeltrami_comp_coe_sphere (n := 3) (F := F) (p := p) hF
  rw [← hcomp, hΔF, hDF2_apply, hπ_p, hDF1_p] at hsph
  have hw_ev : deriv w =ᶠ[𝓝 ξ] fun θ ↦ -Real.sin θ * deriv g (Real.cos θ) := by
    filter_upwards [Real.continuous_cos.continuousAt.tendsto.eventually hg_ev] with θ hθ
    have hd : HasDerivAt w (deriv g (Real.cos θ) * (-Real.sin θ)) θ :=
      hθ.hasDerivAt.comp θ (Real.hasDerivAt_cos θ)
    rw [hd.deriv]
    ring
  have hdw : deriv w ξ = -Real.sin ξ * deriv g (Real.cos ξ) := hw_ev.self_of_nhds
  have hddw : deriv (deriv w) ξ =
      Real.sin ξ ^ 2 * deriv (deriv g) (Real.cos ξ) - Real.cos ξ * deriv g (Real.cos ξ) := by
    rw [hw_ev.deriv_eq]
    have hsin : HasDerivAt (fun θ ↦ -Real.sin θ) (-Real.cos ξ) ξ :=
      (Real.hasDerivAt_sin ξ).neg
    have hdg_cos : HasDerivAt (fun θ ↦ deriv g (Real.cos θ))
        (deriv (deriv g) (Real.cos ξ) * (-Real.sin ξ)) ξ :=
      hdg_diff.hasDerivAt.comp ξ (Real.hasDerivAt_cos ξ)
    have hmul := (hsin.mul hdg_cos).deriv
    rw [show (fun θ ↦ -Real.sin θ * deriv g (Real.cos θ)) =
      (fun θ ↦ -Real.sin θ) * (fun θ ↦ deriv g (Real.cos θ)) from rfl, hmul]
    ring
  rw [hsph, hdw, hddw]
  have hpyth := Real.sin_sq_add_cos_sq ξ
  field_simp [hξ]
  linear_combination -deriv (deriv g) (Real.cos ξ) * hpyth

/-- **Colatitude `arccos` Laplace–Beltrami formula on `S^3`**: if `w : ℝ → ℝ` is `C^2` at
`ξ ∈ (0, π)` and `p ∈ S^3 ⊂ ℝ^4` satisfies `p_3 = cos ξ`, then setting `g := w ∘ Real.arccos`,
`Δ_{S^3}(q ↦ g(q_3))(p) = w''(ξ) + 2 (cos ξ / sin ξ) w'(ξ)`. -/
theorem laplaceBeltrami_arccos_sphere_fin_four
    (w : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ξ : ℝ)
    (hξ : ξ ∈ Set.Ioo 0 Real.pi)
    (hp : (p : EuclideanSpace ℝ (Fin 4)) 3 = Real.cos ξ)
    (hw : ContDiffAt ℝ 2 w ξ) :
    let g : ℝ → ℝ := w ∘ Real.arccos
    laplaceBeltrami (𝓡 3)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          g ((q : EuclideanSpace ℝ (Fin 4)) 3)) p =
      deriv (deriv w) ξ + 2 * (Real.cos ξ / Real.sin ξ) * deriv w ξ := by
  intro g
  have hsin_pos : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ.1 hξ.2
  have hcos_lt : Real.cos ξ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      (Ioo_subset_Icc_self hξ) hξ.1
  have hcos_gt : -1 < Real.cos ξ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos (Ioo_subset_Icc_self hξ)
      (right_mem_Icc.mpr Real.pi_pos.le) hξ.2
  have harccos : ContDiffAt ℝ 2 Real.arccos (Real.cos ξ) :=
    Real.contDiffAt_arccos hcos_gt.ne' hcos_lt.ne
  have harc_cos : Real.arccos (Real.cos ξ) = ξ := Real.arccos_cos hξ.1.le hξ.2.le
  have hg : ContDiffAt ℝ 2 g (Real.cos ξ) :=
    (harc_cos ▸ hw).comp (Real.cos ξ) harccos
  have hzone := laplaceBeltrami_zonal_sphere_fin_four g p ξ hsin_pos.ne' hp hg
  have hev : (fun θ ↦ g (Real.cos θ)) =ᶠ[𝓝 ξ] w := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with θ hθ
    dsimp [g]
    rw [Real.arccos_cos hθ.1.le hθ.2.le]
  have hd1 : deriv (fun θ ↦ g (Real.cos θ)) ξ = deriv w ξ := hev.deriv_eq
  have hd2 : deriv (deriv (fun θ ↦ g (Real.cos θ))) ξ = deriv (deriv w) ξ :=
    Filter.EventuallyEq.deriv_eq (hev.eventuallyEq_nhds.mono fun _ hy ↦ hy.deriv_eq)
  dsimp only at hzone
  rw [hd1, hd2] at hzone
  exact hzone

end PolarRadialLaplacian

end RiemannianGeometry

/-! ### 5. Concrete Eigenvalue and Geometric Witnesses on `S^3` -/

namespace MvPolynomial

section ZonalWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Degree-`0` zonal spherical harmonic witness on `S^3`: `Δ_{S^3}(H_0) = 0`. -/
theorem laplaceBeltrami_homogenizedChebyshev_zero
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 3)
        (sphereEval (homogenizedChebyshev 0) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) p = 0 := by
  rw [laplaceBeltrami_homogenizedChebyshev_sphere 0 p]
  simp

/-- Degree-`1` zonal spherical harmonic witness on `S^3`: `Δ_{S^3}(H_1) = -3 H_1`. -/
theorem laplaceBeltrami_homogenizedChebyshev_one
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 3)
        (sphereEval (homogenizedChebyshev 1) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) p =
      -3 * sphereEval (homogenizedChebyshev 1) p := by
  rw [laplaceBeltrami_homogenizedChebyshev_sphere 1 p]
  norm_num

/-- Degree-`2` zonal spherical harmonic witness on `S^3`: `Δ_{S^3}(H_2) = -8 H_2`. -/
theorem laplaceBeltrami_homogenizedChebyshev_two
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 3)
        (sphereEval (homogenizedChebyshev 2) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) p =
      -8 * sphereEval (homogenizedChebyshev 2) p := by
  rw [laplaceBeltrami_homogenizedChebyshev_sphere 2 p]
  norm_num

/-- Degree-`3` zonal spherical harmonic witness on `S^3`: `Δ_{S^3}(H_3) = -15 H_3`. -/
theorem laplaceBeltrami_homogenizedChebyshev_three
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 3)
        (sphereEval (homogenizedChebyshev 3) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) p =
      -15 * sphereEval (homogenizedChebyshev 3) p := by
  rw [laplaceBeltrami_homogenizedChebyshev_sphere 3 p]
  norm_num

end ZonalWitnesses

end MvPolynomial

namespace RiemannianGeometry

open TauCeti.Manifold

section SphereNormalizedRicciFlowWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Round sphere witness for volume-normalized Ricci flow**: on the unit round sphere
`S^(n + 1)` (`n ≥ 0`), the constant family `t ↦ g_round` solves the volume-normalized Ricci flow
on `Set.univ`. -/
theorem isNormalizedRicciFlowOn_sphereRoundMetric (n : ℕ) :
    IsNormalizedRicciFlowOn
      (fun _ : ℝ ↦
        (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1)).ofLE
          (m := ∞) le_top)
      Set.univ := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let M := sphere (0 : E) 1
  let g₀ : ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ F
      (fun x : M ↦ TangentSpace (𝓡 (n + 1)) x) :=
    (sphereRoundMetric (E := E) (n := n + 1)).ofLE (m := ∞) le_top
  have hnonempty : Nonempty M :=
    ⟨⟨EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0, by
      simp only [M, mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).orthonormal.1 0⟩⟩
  have hvol : 0 < metricTotalVolume (𝓡 (n + 1)) M g₀ := metricTotalVolume_pos g₀
  have hfin : metricRiemannianVolume (𝓡 (n + 1)) M g₀ Set.univ ≠ ⊤ := by
    have hfm := isFiniteMeasure_metricRiemannianVolume (I := 𝓡 (n + 1)) (M := M) g₀
    exact measure_ne_top _ _
  have hdim : 0 < Module.finrank ℝ F := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.succ_pos n
  refine isNormalizedRicciFlowOn_const_of_einstein (κ := ((n + 1 : ℕ) : ℝ) - 1)
    (fun x v w ↦ ?_) hvol hfin hdim
  let _ : ContMDiffCovariantDerivative g₀.toNondegenerateMetric.leviCivitaConnection ∞ :=
    contMDiffCovariantDerivative_toNondegenerateMetric g₀
  let _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.t2Space
  have h1 := ricciTensor_toNondegenerateMetric_eq_withMetric (I := 𝓡 (n + 1)) (M := M) g₀ x v w
  have h2 := ricciTensor_toNondegenerateMetric_eq_leviCivita (I := 𝓡 (n + 1)) (M := M) g₀
    (fun y u z ↦ by
      rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere])
    x v w
  dsimp only at h1 h2
  change (leviCivitaConnection (𝓡 (n + 1)) (WithMetric g₀)).ricciTensor
      (WithMetric.toWithMetric g₀ x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (WithMetric.toWithMetric g₀) x v)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (WithMetric.toWithMetric g₀) x w) =
    (((n + 1 : ℕ) : ℝ) - 1) * g₀.inner x v w
  rw [← h1, h2, ricciTensor_sphere]
  congr 1
  rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]

end SphereNormalizedRicciFlowWitness

end RiemannianGeometry
