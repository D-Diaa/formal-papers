/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ManifoldBoundaryMetrics

import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Conformally Compact Metrics, Boundary Curvature Limits, and the Poincaré Ball

Foundational Riemannian geometry of conformally compact metrics on manifolds with boundary,
verified under standard Lean axioms:

1. **Boundary defining functions and conformally compact metrics**: `IsBoundaryDefiningFunction`
   on a smooth manifold `M` with boundary modelled on `EuclideanHalfSpace (n + 1)` and the
   associated conformally compact metric `g_+ = ρ^{-2} ḡ` on the interior `M^\circ`.
2. **Pointwise sectional curvature and boundary asymptotics**: exact formula for `K_{g_+}` on
   `ḡ`-orthonormal tangent planes in terms of `ρ`, `K_{ḡ}`, `Hess_{ḡ} ρ`, and `‖grad_{ḡ} ρ‖`,
   together with the boundary limit `K_{g_+}(x_k) → -‖grad_{ḡ} ρ(p)‖²` as `x_k → p ∈ ∂M`.
3. **Poincaré ball witness**: on `FlatClosedBall n`, the defining function
   `ρ(x) = (1 - ‖x‖²) / 2` satisfies `‖grad ρ‖ = 1` on `∂B^{n+1}` and `Hess ρ = -ḡ`, yielding
   constant sectional curvature `-1` on the open Poincaré ball.

## Main declarations

* `RiemannianGeometry.IsBoundaryDefiningFunction`,
  `RiemannianGeometry.isBoundaryDefiningFunction_iff`,
  `RiemannianGeometry.IsBoundaryDefiningFunction.pos_of_mem_interior`
* `RiemannianGeometry.conformallyCompactMetric`,
  `RiemannianGeometry.conformallyCompactMetric_def`,
  `RiemannianGeometry.conformallyCompactMetric_inner`
* `RiemannianGeometry.sectionalCurvature_conformallyCompact_of_orthonormal`,
  `RiemannianGeometry.sectionalCurvature_conformallyCompact_tendsto`
* `RiemannianGeometry.poincareBallDefiningFn`,
  `RiemannianGeometry.poincareBallDefiningFn_def`,
  `RiemannianGeometry.poincareBallDefiningFn_apply`,
  `RiemannianGeometry.norm_mgradient_poincareBallDefiningFn_eq_one`,
  `RiemannianGeometry.isBoundaryDefiningFunction_poincareBallDefiningFn`,
  `RiemannianGeometry.hasConstantSectionalCurvature_poincareBall`
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

section ConformallyCompact

section DefiningFunction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (n M) in
/-- A **boundary defining function** on a smooth manifold `M` with boundary modelled on
`EuclideanHalfSpace (n + 1)`: a smooth nonnegative function `ρ : M → ℝ` whose zero locus is
precisely `∂M` and whose differential `dρ` is nonvanishing at every boundary point. -/
structure IsBoundaryDefiningFunction (ρ : M → ℝ) : Prop where
  /-- `ρ` is smooth (`C^∞`) on `M`. -/
  contMDiff : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ
  /-- `ρ` is nonnegative everywhere on `M`. -/
  nonneg : ∀ x : M, 0 ≤ ρ x
  /-- The zero set `{x | ρ x = 0}` coincides with the boundary `∂M`. -/
  zero_iff_mem_boundary : ∀ x : M, ρ x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M
  /-- The differential `dρ_p` is nonzero at every boundary point `p ∈ ∂M`. -/
  mvfderiv_ne_zero : ∀ p ∈ (𝓡∂ (n + 1)).boundary M, mvfderiv (𝓡∂ (n + 1)) ρ p ≠ 0

/-- Unpacked characterization of `IsBoundaryDefiningFunction`. -/
theorem isBoundaryDefiningFunction_iff {ρ : M → ℝ} :
    IsBoundaryDefiningFunction n M ρ ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ ∧ (∀ x : M, 0 ≤ ρ x) ∧
        (∀ x : M, ρ x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M) ∧
        (∀ p ∈ (𝓡∂ (n + 1)).boundary M, mvfderiv (𝓡∂ (n + 1)) ρ p ≠ 0) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.nonneg, h.zero_iff_mem_boundary, h.mvfderiv_ne_zero⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A boundary defining function is strictly positive on `(𝓡∂ (n + 1)).interior M`. -/
theorem IsBoundaryDefiningFunction.pos_of_mem_interior {ρ : M → ℝ}
    (hρ : IsBoundaryDefiningFunction n M ρ) {x : M} (hx : x ∈ (𝓡∂ (n + 1)).interior M) :
    0 < ρ x := by
  have hx_not_bd : x ∉ (𝓡∂ (n + 1)).boundary M := by
    simpa only [ModelWithCorners.interior, ModelWithCorners.boundary, Set.mem_ofPred_eq,
      ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] using hx
  exact lt_of_le_of_ne (hρ.nonneg x) (Ne.symm ((hρ.zero_iff_mem_boundary x).not.mpr hx_not_bd))

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The **conformally compact metric** `g_+ = ρ^{-2} ḡ` on the interior
`M^\circ = (𝓡∂ (n + 1)).interiorOpens M _`, associated to a boundary defining function `ρ` on a
compactified Riemannian manifold `(M, ḡ)` with boundary. -/
@[expose] def conformallyCompactMetric {ρ : M → ℝ} (hρ : IsBoundaryDefiningFunction n M ρ) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0) ↦
        TangentSpace (𝓡∂ (n + 1)) x) :=
  (interiorRiemannianMetric (n := n) (M := M)).rescale (fun x ↦ (ρ x.1) ^ (-2 : ℤ))
    ((((hρ.contMDiff.comp contMDiff_subtype_val).pow 2).inv₀ fun x ↦
        pow_ne_zero 2 (hρ.pos_of_mem_interior x.2).ne').congr fun x ↦ by
      change ((ρ x.1) ^ 2)⁻¹ = (ρ x.1) ^ (-2 : ℤ); rw [zpow_neg, zpow_two, sq])
    (fun x ↦ zpow_pos (hρ.pos_of_mem_interior x.2) _)

/-- Unfolding identity for `conformallyCompactMetric`. -/
theorem conformallyCompactMetric_def {ρ : M → ℝ} (hρ : IsBoundaryDefiningFunction n M ρ) :
    conformallyCompactMetric hρ =
      (interiorRiemannianMetric (n := n) (M := M)).rescale (fun x ↦ (ρ x.1) ^ (-2 : ℤ))
        ((((hρ.contMDiff.comp contMDiff_subtype_val).pow 2).inv₀ fun x ↦
            pow_ne_zero 2 (hρ.pos_of_mem_interior x.2).ne').congr fun x ↦ by
          change ((ρ x.1) ^ 2)⁻¹ = (ρ x.1) ^ (-2 : ℤ); rw [zpow_neg, zpow_two, sq])
        (fun x ↦ zpow_pos (hρ.pos_of_mem_interior x.2) _) := rfl

/-- Pointwise inner product of `conformallyCompactMetric hρ`. -/
@[simp, grind =]
theorem conformallyCompactMetric_inner {ρ : M → ℝ} (hρ : IsBoundaryDefiningFunction n M ρ)
    (x : (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (conformallyCompactMetric hρ).inner x v w =
      (ρ x.1) ^ (-2 : ℤ) *
        inner ℝ (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v)
          (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x w) := by
  rw [conformallyCompactMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    interiorRiemannianMetric_inner]

end DefiningFunction

section ConformallyCompactCurvature

private lemma sectionalCurvature_withMetric_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M]
    (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) :
    (let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').isEmbedding.t2Space;
      (leviCivitaConnection I (WithMetric g')).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (WithMetric.toWithMetric g' x)
        (mfderiv I I (WithMetric.toWithMetric g') x u)
        (mfderiv I I (WithMetric.toWithMetric g') x v)) =
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g';
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v := by
  let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').isEmbedding.t2Space
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g'
  have hiso : IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g' → M) :=
    ⟨WithMetric.contMDiff_ofWithMetric,
      fun y ↦ by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
      fun y a b ↦ by rw [WithMetric.inner_def]; rfl⟩
  have hsc := hiso.sectionalCurvature_mfderiv (WithMetric.toWithMetric g' x)
    (mfderiv I I (WithMetric.toWithMetric g') x u)
    (mfderiv I I (WithMetric.toWithMetric g') x v)
  rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hsc
  exact hsc.symm

private lemma norm_mgradient_withMetric_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (x : M) :
    ‖mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g' x)‖ =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
      ‖mgradient I u x‖ := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  have hmg : mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g' x) =
      mfderiv I I (WithMetric.toWithMetric g') x (mgradient I u x) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_mgradient, WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.inner_def,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      ← Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g' x, inner_mgradient]
  rw [hmg, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    ← Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g' x]

private lemma hessian_neg_log_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y) (x : M)
    (u : TangentSpace I x) :
    hessian I (fun y ↦ -Real.log (f y)) x u u =
      (f x) ^ (-2 : ℤ) * mvfderiv I f x u ^ 2 - (f x)⁻¹ * hessian I f x u u := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let h : ℝ → ℝ := fun t ↦ -Real.log t
  have hh : ContDiffAt ℝ 2 h (f x) := (Real.contDiffAt_log.mpr (hf_pos x).ne').neg
  have hderiv : deriv h (f x) = -(f x)⁻¹ := (Real.hasDerivAt_log (hf_pos x).ne').neg.deriv
  have hev : deriv h =ᶠ[𝓝 (f x)] fun t : ℝ ↦ -t⁻¹ := by
    filter_upwards [Ioi_mem_nhds (hf_pos x)] with t (ht : 0 < t)
    exact (Real.hasDerivAt_log ht.ne').neg.deriv
  have hderiv2 : deriv (deriv h) (f x) = (f x) ^ (-2 : ℤ) := by
    rw [hev.deriv_eq, show (fun t : ℝ ↦ -t⁻¹) = -Inv.inv from rfl,
      (hasDerivAt_inv (hf_pos x).ne').neg.deriv]; simp [zpow_neg]
  have hc := hessian_comp hh (hf.of_le (by simp)).contMDiffAt u u
  change hessian I (h ∘ f) x u u = _; rw [hc, hderiv, hderiv2]; ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

private lemma infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by decide

private lemma one_le_infty : (1 : ℕ∞ω) ≤ ∞ := by simp

private lemma isLocalRiemannianIsometry_interiorWithMetric :
    IsLocalRiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      ((Subtype.val : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero → M) ∘
        WithMetric.ofWithMetric (g := interiorRiemannianMetric (n := n) (M := M))) := by
  let U := (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero
  refine ⟨contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_,
    fun y a b ↦ ?_⟩
  · change (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (Subtype.val ∘ WithMetric.ofWithMetric) y).IsInvertible
    rw [WithMetric.mfderiv_comp_ofWithMetric]
    exact ContinuousLinearMap.IsInvertible.comp
      ⟨tangentSpaceOpenEquiv y.ofWithMetric,
        (Manifold.mfderiv_subtype_val (U := U) y.ofWithMetric).symm⟩
      (by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
  · change inner ℝ (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Subtype.val ∘ WithMetric.ofWithMetric) y a) _ = _
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val,
      WithMetric.inner_def, interiorRiemannianMetric_inner]
    rfl

private lemma mfderiv_interiorWithMetric_toWithMetric_symm
    (x : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero)
    (w : TangentSpace (𝓡∂ (n + 1)) x.1) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (Subtype.val ∘ WithMetric.ofWithMetric
        (g := interiorRiemannianMetric (n := n) (M := M)))
      (WithMetric.toWithMetric (interiorRiemannianMetric (n := n) (M := M)) x)
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (WithMetric.toWithMetric (interiorRiemannianMetric (n := n) (M := M))) x
        ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w)) = w := by
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma mvfderiv_interior_comp_subtype_val {ρ : M → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ)
    (x : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero)
    (w : TangentSpace (𝓡∂ (n + 1)) x.1) :
    mvfderiv (𝓡∂ (n + 1))
        (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦ ρ y.1) x
        ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w) =
      mvfderiv (𝓡∂ (n + 1)) ρ x.1 w := by
  change mvfderiv (𝓡∂ (n + 1)) (ρ ∘ Subtype.val) x _ = _
  rw [mvfderiv_comp_apply x ((hρ.mdifferentiable infty_ne_zero) x.1)
    (contMDiff_subtype_val.mdifferentiable infty_ne_zero x), Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private lemma hessian_interiorRiemannianMetric_neg_log {ρ : M → ℝ}
    (hρ : IsBoundaryDefiningFunction n M ρ)
    (x : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero)
    (w : TangentSpace (𝓡∂ (n + 1)) x.1) :
    (let g₀ := interiorRiemannianMetric (n := n) (M := M);
      let _ : RiemannianBundle
          (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦
            TangentSpace (𝓡∂ (n + 1)) y) := ⟨g₀.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
          (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦
            TangentSpace (𝓡∂ (n + 1)) y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞)
            (h := Bundle.instIsContMDiffRiemannianBundle g₀) one_le_infty;
      hessian (𝓡∂ (n + 1))
        (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦ -Real.log (ρ y.1)) x
        ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w)
        ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w)) =
      (ρ x.1) ^ (-2 : ℤ) * mvfderiv (𝓡∂ (n + 1)) ρ x.1 w ^ 2 -
        (ρ x.1) ^ (-1 : ℤ) * hessian (𝓡∂ (n + 1)) ρ x.1 w w := by
  let U := (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero
  let g₀ := interiorRiemannianMetric (n := n) (M := M)
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace (𝓡∂ (n + 1)) y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : U ↦ TangentSpace (𝓡∂ (n + 1)) y) := Bundle.instIsContMDiffRiemannianBundle g₀
  have hρ_pos : ∀ y : U, 0 < ρ y.1 := fun y ↦ hρ.pos_of_mem_interior y.2
  have hρ_U : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y : U ↦ ρ y.1) :=
    hρ.contMDiff.comp contMDiff_subtype_val
  let ψ : WithMetric g₀ → M := Subtype.val ∘ WithMetric.ofWithMetric
  have hψ : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ :=
    isLocalRiemannianIsometry_interiorWithMetric
  let x₀ := WithMetric.toWithMetric g₀ x
  have hh := hessian_neg_log_of_pos hρ_U hρ_pos x
    ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w)
  have h1 := (WithMetric.hessian_comp_ofWithMetric (g := g₀) one_le_infty
    ((hρ.contMDiff.of_le (by simp)).contMDiffAt.comp x
      (contMDiff_subtype_val (n := 2)).contMDiffAt)
    ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w)
    ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w)).symm
  have h2 := hψ.hessian_comp (u := ρ) (x := x₀) (hρ.contMDiff.of_le (by simp)).contMDiffAt
    (mfderiv _ _ (WithMetric.toWithMetric g₀) x
      ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w))
    (mfderiv _ _ (WithMetric.toWithMetric g₀) x
      ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w))
  dsimp only [ψ, g₀, x₀, Function.comp_apply] at h2
  rw [mfderiv_interiorWithMetric_toWithMetric_symm x w] at h2
  exact hh.trans <| (congrArg₂ HSub.hSub
    (congrArg ((ρ x.1) ^ (-2 : ℤ) * · ^ 2) (mvfderiv_interior_comp_subtype_val hρ.contMDiff x w))
    (congrArg ((ρ x.1)⁻¹ * ·) (h1.trans h2))).trans (by rw [zpow_neg_one])

private lemma norm_sq_mgradient_interiorRiemannianMetric_neg_log {ρ : M → ℝ}
    (hρ : IsBoundaryDefiningFunction n M ρ)
    (x : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero) :
    (let g₀ := interiorRiemannianMetric (n := n) (M := M);
      let _ : RiemannianBundle
          (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦
            TangentSpace (𝓡∂ (n + 1)) y) := ⟨g₀.toRiemannianMetric⟩;
      ‖mgradient (𝓡∂ (n + 1))
        (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦ -Real.log (ρ y.1)) x‖ ^ 2) =
      (ρ x.1) ^ (-2 : ℤ) * ‖mgradient (𝓡∂ (n + 1)) ρ x.1‖ ^ 2 := by
  let U := (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero
  let g₀ := interiorRiemannianMetric (n := n) (M := M)
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace (𝓡∂ (n + 1)) y) := ⟨g₀.toRiemannianMetric⟩
  have hρ_pos : ∀ y : U, 0 < ρ y.1 := fun y ↦ hρ.pos_of_mem_interior y.2
  have hρ_U : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y : U ↦ ρ y.1) :=
    hρ.contMDiff.comp contMDiff_subtype_val
  let ψ : WithMetric g₀ → M := Subtype.val ∘ WithMetric.ofWithMetric
  have hψ : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ :=
    isLocalRiemannianIsometry_interiorWithMetric
  let x₀ := WithMetric.toWithMetric g₀ x
  have hgrad_φ := mgradient_comp_hasDerivAt (f := fun y : U ↦ ρ y.1)
    (Real.hasDerivAt_log (hρ_pos x).ne').neg (hρ_U.mdifferentiable infty_ne_zero x)
  have hgrad_ρ : ‖mgradient (𝓡∂ (n + 1)) (fun y : U ↦ ρ y.1) x‖ =
      ‖mgradient (𝓡∂ (n + 1)) ρ x.1‖ := by
    rw [← norm_mgradient_withMetric_eq g₀ (fun y : U ↦ ρ y.1) x]
    have hm := hψ.mfderiv_mgradient_comp (φ := ρ) (x := x₀)
      ((hρ.contMDiff.mdifferentiable infty_ne_zero) x.1)
    change mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ψ x₀
      (mgradient (𝓡∂ (n + 1)) (ρ ∘ ψ) x₀) = mgradient (𝓡∂ (n + 1)) ρ x.1 at hm
    change ‖mgradient (𝓡∂ (n + 1)) (ρ ∘ ψ) x₀‖ = _
    rw [← hm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hψ.inner_mfderiv]
  change ‖mgradient (𝓡∂ (n + 1)) ((-Real.log) ∘ fun y : U ↦ ρ y.1) x‖ ^ 2 = _
  rw [hgrad_φ, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, hgrad_ρ,
    zpow_neg, zpow_two, inv_pow, sq]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma clm_eq_symmL_inCoordinates {p x : M}
    (L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x)
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) : M → Type _) p).baseSet)
    (w : TangentSpace (𝓡∂ (n + 1)) x) :
    L w =
      (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace (𝓡∂ (n + 1)) : M → Type _) p).symmL ℝ x
        (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin (n + 1)))
          (TangentSpace (𝓡∂ (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
          (TangentSpace (𝓡∂ (n + 1))) p x p x L
          ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
            (TangentSpace (𝓡∂ (n + 1)) : M → Type _) p).continuousLinearMapAt ℝ x w)) := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
    (TangentSpace (𝓡∂ (n + 1)) : M → Type _) p
  rw [ContinuousLinearMap.inCoordinates_eq hx hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [e.coe_continuousLinearEquivAt_eq hx, e.symm_continuousLinearEquivAt_eq hx,
    e.symmL_continuousLinearMapAt hx, e.symmL_continuousLinearMapAt hx]

private lemma isBoundedUnder_hessian_add_orthonormal {ρ : M → ℝ}
    (hρ : IsBoundaryDefiningFunction n M ρ) {xSeq : ℕ → M} {p : M}
    (hx_lim : Tendsto xSeq atTop (𝓝 p))
    (uSeq vSeq : ∀ k : ℕ, TangentSpace (𝓡∂ (n + 1)) (xSeq k))
    (huv : ∀ k : ℕ, Orthonormal ℝ ![uSeq k, vSeq k]) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦
      ‖hessian (𝓡∂ (n + 1)) ρ (xSeq k) (uSeq k) (uSeq k) +
        hessian (𝓡∂ (n + 1)) ρ (xSeq k) (vSeq k) (vSeq k)‖) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let A : Π y : M, TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y :=
    leviCivitaConnection (𝓡∂ (n + 1)) M (mgradient (𝓡∂ (n + 1)) ρ)
  let φ : M → E →L[ℝ] E := fun y ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace (𝓡∂ (n + 1)))
      E (TangentSpace (𝓡∂ (n + 1))) p y p y (A y)
  have hA_cd : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace (𝓡∂ (n + 1)) z →L[ℝ] TangentSpace (𝓡∂ (n + 1)) z) y
        (A y)) :=
    contMDiffOn_univ.mp <| contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) isOpen_univ
      (by simp) (by simp)
      (by simpa using (contMDiff_mgradient (n := 1) (hρ.contMDiff.of_le (by simp))).contMDiffOn)
  have hφ : ContinuousAt φ p :=
    ((continuousAt_hom_bundle (σ := RingHom.id ℝ) _).1 (hA_cd.continuous.continuousAt (x := p))).2
  obtain ⟨Cs, _, h_s⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) p
  obtain ⟨Cm, _, h_m⟩ :=
    eventually_norm_trivializationAt_lt E (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) p
  refine ⟨2 * (Cs * (‖φ p‖ + 1) * Cm), eventually_map.mpr ?_⟩
  let e := trivializationAt E (TangentSpace (𝓡∂ (n + 1)) : M → Type _) p
  filter_upwards [hx_lim.eventually h_s, hx_lim.eventually h_m,
    hx_lim.eventually (hφ.norm.eventually (gt_mem_nhds (lt_add_one ‖φ p‖))),
    hx_lim.eventually (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p))]
    with k h1 h2 h3 hk
  have hk' : xSeq k ∈ e.baseSet := hk
  have hbd (w : TangentSpace (𝓡∂ (n + 1)) (xSeq k)) (hw : ‖w‖ = 1) :
      |hessian (𝓡∂ (n + 1)) ρ (xSeq k) w w| ≤ Cs * (‖φ p‖ + 1) * Cm := by
    rw [hessian_def]; refine (abs_real_inner_le_norm _ _).trans ?_; rw [hw, mul_one]
    change ‖A (xSeq k) w‖ ≤ _
    rw [clm_eq_symmL_inCoordinates (A (xSeq k)) hk' w]
    have := h1.le; have := h2.le; have := h3.le
    have := norm_nonneg (e.symmL ℝ (xSeq k))
    have := norm_nonneg (e.continuousLinearMapAt ℝ (xSeq k))
    calc ‖e.symmL ℝ (xSeq k) (φ (xSeq k) (e.continuousLinearMapAt ℝ (xSeq k) w))‖
        ≤ ‖e.symmL ℝ (xSeq k)‖ *
            (‖φ (xSeq k)‖ * (‖e.continuousLinearMapAt ℝ (xSeq k)‖ * ‖w‖)) :=
          (e.symmL ℝ (xSeq k) |>.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
            ((φ (xSeq k) |>.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (e.continuousLinearMapAt ℝ (xSeq k) |>.le_opNorm _) (norm_nonneg _)))
            (norm_nonneg _)
      _ ≤ Cs * ((‖φ p‖ + 1) * (Cm * 1)) := by rw [hw]; gcongr
      _ = Cs * (‖φ p‖ + 1) * Cm := by ring
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (by
    linarith [hbd (uSeq k) ((huv k).1 0), hbd (vSeq k) ((huv k).1 1)])

private lemma tendsto_norm_sq_mgradient {ρ : M → ℝ}
    (hρ : IsBoundaryDefiningFunction n M ρ) {xSeq : ℕ → M} {p : M}
    (hx_lim : Tendsto xSeq atTop (𝓝 p)) :
    Tendsto (fun k ↦ ‖mgradient (𝓡∂ (n + 1)) ρ (xSeq k)‖ ^ 2)
      atTop (𝓝 (‖mgradient (𝓡∂ (n + 1)) ρ p‖ ^ 2)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  exact (((TauCeti.continuous_norm_bundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y)).comp
    (contMDiff_mgradient (n := 0) (hρ.contMDiff.of_le (by simp))).continuous).pow 2 |>.tendsto
    p).comp hx_lim

variable [T2Space M]

private lemma isBoundedUnder_sectionalCurvature_orthonormal {xSeq : ℕ → M} {p : M}
    (hx_lim : Tendsto xSeq atTop (𝓝 p))
    (uSeq vSeq : ∀ k : ℕ, TangentSpace (𝓡∂ (n + 1)) (xSeq k))
    (huv : ∀ k : ℕ, Orthonormal ℝ ![uSeq k, vSeq k]) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦
      ‖(leviCivitaConnection (𝓡∂ (n + 1)) M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) (xSeq k) (uSeq k) (vSeq k)‖) := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  obtain ⟨C₁, hC₁⟩ := (leviCivitaConnection (𝓡∂ (n + 1)) M).eventually_norm_curvatureTensor_le p
  refine ⟨max C₁ 0, eventually_map.mpr ?_⟩
  filter_upwards [hx_lim.eventually hC₁] with k hk
  have hu_norm : ‖uSeq k‖ = 1 := (huv k).1 0
  have hv_norm : ‖vSeq k‖ = 1 := (huv k).1 1
  rw [(leviCivitaConnection (𝓡∂ (n + 1)) M).sectionalCurvature_eq_of_orthonormal _ _ _ _ (huv k),
    Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖(leviCivitaConnection (𝓡∂ (n + 1)) M).curvatureTensor (xSeq k)
          (uSeq k) (vSeq k) (vSeq k)‖ * ‖uSeq k‖
      ≤ (C₁ * ‖uSeq k‖ * ‖vSeq k‖ * ‖vSeq k‖) * ‖uSeq k‖ := by
        gcongr; exact hk (uSeq k) (vSeq k) (vSeq k)
    _ ≤ max C₁ 0 := by rw [hu_norm, hv_norm]; norm_num

private lemma sectionalCurvature_interiorRiemannianMetric
    (x : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero)
    (u v : TangentSpace (𝓡∂ (n + 1)) x.1) :
    (let g₀ := interiorRiemannianMetric (n := n) (M := M);
      let _ : RiemannianBundle (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦
          TangentSpace (𝓡∂ (n + 1)) y) := ⟨g₀.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
          (fun y : (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero ↦
            TangentSpace (𝓡∂ (n + 1)) y) := Bundle.instIsContMDiffRiemannianBundle g₀;
      (leviCivitaConnection (𝓡∂ (n + 1))
          ((𝓡∂ (n + 1)).interiorOpens M infty_ne_zero)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x
        ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm u)
        ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm v)) =
      (leviCivitaConnection (𝓡∂ (n + 1)) M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x.1 u v := by
  let g₀ := interiorRiemannianMetric (n := n) (M := M)
  let u₀ := (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm u
  let v₀ := (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm v
  let _ : T2Space (WithMetric g₀) := (WithMetric.homeomorph g₀).isEmbedding.t2Space
  have hψ := isLocalRiemannianIsometry_interiorWithMetric (n := n) (M := M)
  let x₀ := WithMetric.toWithMetric g₀ x
  have hsc := (hψ.sectionalCurvature_mfderiv x₀ (mfderiv _ _ (WithMetric.toWithMetric g₀) x u₀)
    (mfderiv _ _ (WithMetric.toWithMetric g₀) x v₀)).symm
  dsimp only [g₀, x₀, u₀, v₀, Function.comp_apply] at hsc
  rw [mfderiv_interiorWithMetric_toWithMetric_symm x u,
    mfderiv_interiorWithMetric_toWithMetric_symm x v] at hsc
  exact (sectionalCurvature_withMetric_eq g₀ x u₀ v₀).symm.trans hsc

/-- **Pointwise sectional curvature of a conformally compact metric** `g_+ = ρ^{-2} ḡ`: for
any interior point `x : M^\circ` and `ḡ`-orthonormal pair `(u, v)` in `T_{x.1} M`,
`K_{g_+}(u_+, v_+) = ρ(x)² K_{ḡ}(u, v) + ρ(x) (Hess_{ḡ} ρ(u, u) + Hess_{ḡ} ρ(v, v))`
`- |grad_{ḡ} ρ|²`. -/
theorem sectionalCurvature_conformallyCompact_of_orthonormal
    {ρ : M → ℝ} (hρ : IsBoundaryDefiningFunction n M ρ)
    (x : (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0))
    (u v : TangentSpace (𝓡∂ (n + 1)) x.1) (huv : Orthonormal ℝ ![u, v]) :
    let g' := conformallyCompactMetric hρ;
    let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').isEmbedding.t2Space;
    let u₀ : TangentSpace (𝓡∂ (n + 1)) x := (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm u;
    let v₀ : TangentSpace (𝓡∂ (n + 1)) x := (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm v;
    (leviCivitaConnection (𝓡∂ (n + 1)) (WithMetric g')).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)))
        (WithMetric.toWithMetric g' x)
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WithMetric.toWithMetric g') x u₀)
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WithMetric.toWithMetric g') x v₀) =
      (ρ x.1) ^ 2 * (leviCivitaConnection (𝓡∂ (n + 1)) M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x.1 u v +
        ρ x.1 * (hessian (𝓡∂ (n + 1)) ρ x.1 u u + hessian (𝓡∂ (n + 1)) ρ x.1 v v) -
        ‖mgradient (𝓡∂ (n + 1)) ρ x.1‖ ^ 2 := by
  intro g' _ u₀ v₀
  let U := (𝓡∂ (n + 1)).interiorOpens M infty_ne_zero
  let g₀ := interiorRiemannianMetric (n := n) (M := M)
  have hρ_pos : ∀ y : U, 0 < ρ y.1 := fun y ↦ hρ.pos_of_mem_interior y.2
  have hρ_U : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y : U ↦ ρ y.1) :=
    hρ.contMDiff.comp contMDiff_subtype_val
  have hρ_neg2 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y : U ↦ (ρ y.1) ^ (-2 : ℤ)) :=
    ((hρ_U.pow 2).inv₀ fun y ↦ pow_ne_zero 2 (hρ_pos y).ne').congr fun y ↦ by
      change ((ρ y.1) ^ 2)⁻¹ = (ρ y.1) ^ (-2 : ℤ); rw [zpow_neg, zpow_two, sq]
  let φ : U → ℝ := fun y ↦ -Real.log (ρ y.1)
  have hφ_eq : ∀ y : U, (ρ y.1) ^ (-2 : ℤ) = Real.exp (2 * φ y) := fun y ↦ by
    simp only [φ, mul_neg, Real.exp_neg, zpow_neg, zpow_two]
    rw [show (2 : ℝ) * Real.log (ρ y.1) = ((2 : ℕ) : ℝ) * Real.log (ρ y.1) by norm_num,
      Real.exp_nat_mul, Real.exp_log (hρ_pos y), sq]
  have hU_sec := g₀.sectionalCurvature_leviCivitaConnection_rescale_of_orthonormal
    (f := fun y : U ↦ (ρ y.1) ^ (-2 : ℤ)) hρ_neg2 (fun y ↦ zpow_pos (hρ_pos y) _) hφ_eq x u₀ v₀
    (by
      let _ : RiemannianBundle (fun y : U ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
        ⟨g₀.toRiemannianMetric⟩
      rw [orthonormal_iff_ite]; intro i j
      rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ x,
        interiorRiemannianMetric_inner]
      fin_cases i <;> fin_cases j
      · change inner ℝ (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀)
            (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀) = 1
        rw [show tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀ = u from
          ContinuousLinearEquiv.apply_symm_apply _ _]
        exact inner_self_eq_one_of_norm_eq_one (huv.1 0)
      · change inner ℝ (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀)
            (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀) = 0
        rw [show tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀ = u from
            ContinuousLinearEquiv.apply_symm_apply _ _,
          show tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀ = v from
            ContinuousLinearEquiv.apply_symm_apply _ _]
        exact huv.2 (by decide : (0 : Fin 2) ≠ 1)
      · change inner ℝ (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀)
            (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀) = 0
        rw [show tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀ = v from
            ContinuousLinearEquiv.apply_symm_apply _ _,
          show tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x u₀ = u from
            ContinuousLinearEquiv.apply_symm_apply _ _]
        exact huv.2 (by decide : (1 : Fin 2) ≠ 0)
      · change inner ℝ (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀)
            (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀) = 1
        rw [show tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v₀ = v from
          ContinuousLinearEquiv.apply_symm_apply _ _]
        exact inner_self_eq_one_of_norm_eq_one (huv.1 1))
  have hdφ (w : TangentSpace (𝓡∂ (n + 1)) x.1) :
      mvfderiv (𝓡∂ (n + 1)) φ x ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x).symm w) =
        -(ρ x.1)⁻¹ * mvfderiv (𝓡∂ (n + 1)) ρ x.1 w := by
    let _ : RiemannianBundle (fun y : U ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
      ⟨g₀.toRiemannianMetric⟩
    rw [← inner_mgradient (I := 𝓡∂ (n + 1)),
      show φ = (-Real.log) ∘ fun y : U ↦ ρ y.1 from rfl,
      mgradient_comp_hasDerivAt (f := fun y : U ↦ ρ y.1)
        (Real.hasDerivAt_log (hρ_pos x).ne').neg (hρ_U.mdifferentiable infty_ne_zero x),
      real_inner_smul_left, inner_mgradient,
      mvfderiv_interior_comp_subtype_val hρ.contMDiff x w]
  have hsum := congrArg₂ HSub.hSub
    (congrArg₂ HAdd.hAdd
      (congrArg₂ HAdd.hAdd
        (congrArg₂ HSub.hSub
          (congrArg₂ HSub.hSub
            (sectionalCurvature_interiorRiemannianMetric x u v)
            (hessian_interiorRiemannianMetric_neg_log hρ x u))
          (hessian_interiorRiemannianMetric_neg_log hρ x v))
        (congrArg (· ^ 2) (hdφ u)))
      (congrArg (· ^ 2) (hdφ v)))
    (norm_sq_mgradient_interiorRiemannianMetric_neg_log hρ x)
  refine ((sectionalCurvature_withMetric_eq g' x u₀ v₀).trans hU_sec).trans
    ((congrArg ((ρ x.1 ^ (-2 : ℤ))⁻¹ * ·) hsum).trans ?_)
  have hne : ρ x.1 ≠ 0 := (hρ_pos x).ne'
  simp only [zpow_neg, zpow_one, zpow_two, inv_inv]; field_simp [hne]; ring

/-- **Boundary asymptotic curvature of a conformally compact metric**: as interior points
`x_k ∈ M^\circ` converge to a boundary point `p ∈ ∂M`, the sectional curvatures of any sequence of
`ḡ`-orthonormal planes `(u_k, v_k)` converge to `-‖grad_{ḡ} ρ(p)‖²`. -/
theorem sectionalCurvature_conformallyCompact_tendsto
    {ρ : M → ℝ} (hρ : IsBoundaryDefiningFunction n M ρ)
    {xSeq : ℕ → (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0)}
    {p : M} (hp : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hx_lim : Tendsto (fun k ↦ (xSeq k : M)) atTop (𝓝 p))
    (uSeq vSeq : ∀ k : ℕ, TangentSpace (𝓡∂ (n + 1)) (xSeq k).1)
    (huv : ∀ k : ℕ, Orthonormal ℝ ![uSeq k, vSeq k]) :
    let g' := conformallyCompactMetric hρ;
    let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').isEmbedding.t2Space;
    Tendsto (fun k ↦
      (leviCivitaConnection (𝓡∂ (n + 1)) (WithMetric g')).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)))
        (WithMetric.toWithMetric g' (xSeq k))
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WithMetric.toWithMetric g') (xSeq k)
          ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) (xSeq k)).symm (uSeq k)))
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WithMetric.toWithMetric g') (xSeq k)
          ((tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) (xSeq k)).symm (vSeq k))))
      atTop (𝓝 (-‖mgradient (𝓡∂ (n + 1)) ρ p‖ ^ 2)) := by
  intro g' _
  refine Filter.Tendsto.congr
    (fun k ↦ (sectionalCurvature_conformallyCompact_of_orthonormal hρ
      (xSeq k) (uSeq k) (vSeq k) (huv k)).symm) ?_
  have hρ_lim : Tendsto (fun k ↦ ρ (xSeq k : M)) atTop (𝓝 0) := by
    rw [← (hρ.zero_iff_mem_boundary p).mpr hp]
    exact (hρ.contMDiff.continuous.tendsto p).comp hx_lim
  have hρ2_lim : Tendsto (fun k ↦ ρ (xSeq k : M) ^ 2) atTop (𝓝 0) := by
    simpa using hρ_lim.pow 2
  rw [show -‖mgradient (𝓡∂ (n + 1)) ρ p‖ ^ 2 =
      0 + 0 - ‖mgradient (𝓡∂ (n + 1)) ρ p‖ ^ 2 by ring]
  exact ((hρ2_lim.zero_mul_isBoundedUnder_le
    (isBoundedUnder_sectionalCurvature_orthonormal hx_lim uSeq vSeq huv)).add
    (hρ_lim.zero_mul_isBoundedUnder_le
      (isBoundedUnder_hessian_add_orthonormal hρ hx_lim uSeq vSeq huv))).sub
    (tendsto_norm_sq_mgradient hρ hx_lim)

private lemma exists_orthonormal_pair_of_linearIndependent {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    ∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ Orthonormal ℝ ![a • u, b • (v + c • u)] := by
  have hu : u ≠ 0 := h.ne_zero 0
  let a := ‖u‖⁻¹
  have he₁ : ‖a • u‖ = 1 := norm_smul_inv_norm hu
  have hee : inner ℝ (a • u) (a • u) = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  let c := -inner ℝ v (a • u) * a
  let w := v + c • u
  have horth : inner ℝ (a • u) w = 0 := by
    have hcw : c • u = (-inner ℝ v (a • u)) • (a • u) := by simp [c, smul_smul]
    rw [show w = v + c • u from rfl, hcw, inner_add_right, real_inner_smul_right,
      real_inner_comm (a • u) v, hee]; ring
  have hw : w ≠ 0 := fun hw0 ↦ one_ne_zero <| linearIndependent_iff'.mp h Finset.univ ![c, 1]
    (by simpa [Fin.sum_univ_two, add_comm] using hw0) 1 (Finset.mem_univ 1)
  refine ⟨a, ‖w‖⁻¹, c, inv_ne_zero (norm_ne_zero_iff.mpr hu),
    inv_ne_zero (norm_ne_zero_iff.mpr hw),
    fun i ↦ by
      fin_cases i
      · exact he₁
      · exact norm_smul_inv_norm hw,
    fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact show inner ℝ (a • u) (‖w‖⁻¹ • w) = 0 by rw [real_inner_smul_right, horth, mul_zero]
  · exact show inner ℝ (‖w‖⁻¹ • w) (a • u) = 0 by
      rw [real_inner_comm, real_inner_smul_right, horth, mul_zero]
  · exact absurd rfl hij

private lemma sectionalCurvature_eq_of_linearEquiv_orthonormal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I 2 E (fun y : N ↦ TangentSpace I y)]
    (cov : CovariantDerivative I E (fun y : N ↦ TangentSpace I y))
    [cov.ContMDiffCovariantDerivative ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : N ↦ TangentSpace I y) cov)
    (x : N)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (fL : TangentSpace I x ≃ₗ[ℝ] V)
    {u v : TangentSpace I x} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ e₁ e₂ : V, Orthonormal ℝ ![e₁, e₂] ∧
      cov.sectionalCurvature hcov x u v =
        cov.sectionalCurvature hcov x (fL.symm e₁) (fL.symm e₂) := by
  have hli : LinearIndependent ℝ ![fL u, fL v] := by
    rw [show ![fL u, fL v] = fL ∘ ![u, v] from by ext i; fin_cases i <;> rfl]
    exact huv.map' fL.toLinearMap fL.ker
  obtain ⟨a, b, c, ha, hb, he_orth⟩ := exists_orthonormal_pair_of_linearIndependent hli
  refine ⟨a • fL u, b • (fL v + c • fL u), he_orth, ?_⟩
  simp only [map_smul, map_add, LinearEquiv.symm_apply_apply]
  rw [cov.sectionalCurvature_smul_smul hcov x _ _ _ _ ha hb,
    cov.sectionalCurvature_add_smul_right hcov x]

private lemma hasConstantSectionalCurvature_conformallyCompact_of_orthonormal
    {ρ : M → ℝ} (hρ : IsBoundaryDefiningFunction n M ρ) {κ : ℝ}
    (hκ : ∀ (x₀ : (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0))
      (e₁ e₂ : TangentSpace (𝓡∂ (n + 1)) x₀.1), Orthonormal ℝ ![e₁, e₂] →
        (ρ x₀.1) ^ 2 * (leviCivitaConnection (𝓡∂ (n + 1)) M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x₀.1 e₁ e₂ +
          ρ x₀.1 * (hessian (𝓡∂ (n + 1)) ρ x₀.1 e₁ e₁ + hessian (𝓡∂ (n + 1)) ρ x₀.1 e₂ e₂) -
          ‖mgradient (𝓡∂ (n + 1)) ρ x₀.1‖ ^ 2 = κ) :
    let g' := conformallyCompactMetric hρ;
    let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').isEmbedding.t2Space;
    (leviCivitaConnection (𝓡∂ (n + 1)) (WithMetric g')).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) κ := by
  intro g' _
  rw [CovariantDerivative.hasConstantSectionalCurvature_iff]
  intro x; rw [CovariantDerivative.hasSectionalCurvatureAt_iff]; intro u v huv
  let x₀ := x.ofWithMetric
  let eW : TangentSpace (𝓡∂ (n + 1)) x ≃ₗ[ℝ] TangentSpace (𝓡∂ (n + 1)) x₀ :=
    { toFun := mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) WithMetric.ofWithMetric x
      invFun := mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WithMetric.toWithMetric g') x₀
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun z ↦ by
        rw [WithMetric.mfderiv_ofWithMetric_apply]
        exact WithMetric.mfderiv_toWithMetric_apply x₀ z
      right_inv := fun z ↦ by
        rw [WithMetric.mfderiv_toWithMetric_apply]
        exact WithMetric.mfderiv_ofWithMetric_apply x z }
  let fL : TangentSpace (𝓡∂ (n + 1)) x ≃ₗ[ℝ] TangentSpace (𝓡∂ (n + 1)) x₀.1 :=
    eW.trans (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x₀).toLinearEquiv
  obtain ⟨e₁, e₂, he_orth, hsc_eq⟩ := sectionalCurvature_eq_of_linearEquiv_orthonormal
    (leviCivitaConnection (𝓡∂ (n + 1)) (WithMetric g'))
    (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)) (M := WithMetric g')) x fL huv
  have hsec := sectionalCurvature_conformallyCompact_of_orthonormal hρ x₀ e₁ e₂ he_orth
  exact hsc_eq.trans (hsec.trans (hκ x₀ e₁ e₂ he_orth))

end ConformallyCompactCurvature

section PoincareBall

/-- Canonical boundary defining function `ρ(x) = (1 - ‖x‖²) / 2` on `FlatClosedBall n`. -/
@[expose] def poincareBallDefiningFn (n : ℕ) (x : FlatClosedBall n) : ℝ :=
  (1 - ‖flatClosedBallVal n x‖ ^ 2) / 2

/-- Unfolding identity for `poincareBallDefiningFn`. -/
theorem poincareBallDefiningFn_def (n : ℕ) :
    poincareBallDefiningFn n = fun x ↦ (1 - ‖flatClosedBallVal n x‖ ^ 2) / 2 := rfl

/-- Evaluation formula for `poincareBallDefiningFn`. -/
@[simp, grind =]
theorem poincareBallDefiningFn_apply (n : ℕ) (x : FlatClosedBall n) :
    poincareBallDefiningFn n x = (1 - ‖flatClosedBallVal n x‖ ^ 2) / 2 := rfl

private lemma poincareBallDefiningFn_eq_sub (n : ℕ) :
    poincareBallDefiningFn n = (fun _ : FlatClosedBall n ↦ (1 : ℝ) / 2) -
      flatClosedBallHalfNormSq n := by
  ext x; simp [poincareBallDefiningFn_apply, flatClosedBallHalfNormSq_apply]; ring

private lemma mgradient_poincareBallDefiningFn (n : ℕ) :
    mgradient (𝓡∂ (n + 1)) (poincareBallDefiningFn n) =
      -mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) := by
  have hsum : poincareBallDefiningFn n =
      (fun _ : FlatClosedBall n ↦ (1 / 2 : ℝ)) + fun x ↦ -flatClosedBallHalfNormSq n x := by
    rw [poincareBallDefiningFn_eq_sub, sub_eq_add_neg]; rfl
  rw [hsum, mgradient_add (contMDiff_const (n := ∞) |>.mdifferentiable (by simp))
      ((contMDiff_flatClosedBallHalfNormSq n).neg.mdifferentiable (by simp)),
    mgradient_const, zero_add]
  ext x; exact mgradient_neg

/-- On `∂(FlatClosedBall n)`, `ρ(x) = (1 - ‖x‖²) / 2` has unit gradient norm `‖grad ρ(p)‖ = 1`. -/
theorem norm_mgradient_poincareBallDefiningFn_eq_one {n : ℕ} {p : FlatClosedBall n}
    (hp : p ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    ‖mgradient (𝓡∂ (n + 1)) (poincareBallDefiningFn n) p‖ = 1 := by
  rw [mgradient_poincareBallDefiningFn, Pi.neg_apply, norm_neg,
    mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hp, norm_unitOutwardNormal hp]

/-- `poincareBallDefiningFn n` is a boundary defining function on `FlatClosedBall n`. -/
theorem isBoundaryDefiningFunction_poincareBallDefiningFn (n : ℕ) :
    IsBoundaryDefiningFunction n (FlatClosedBall n) (poincareBallDefiningFn n) where
  contMDiff := by
    rw [poincareBallDefiningFn_eq_sub]
    exact contMDiff_const.sub (contMDiff_flatClosedBallHalfNormSq n)
  nonneg x := div_nonneg (sub_nonneg.mpr <| by
    nlinarith [norm_flatClosedBallVal_le n x, norm_nonneg (flatClosedBallVal n x)]) (by norm_num)
  zero_iff_mem_boundary x := by
    rw [poincareBallDefiningFn_apply, div_eq_zero_iff, sub_eq_zero,
      mem_boundary_flatClosedBall_iff]
    exact ⟨fun h ↦ (sq_eq_one_iff.mp (h.resolve_right (by norm_num)).symm).resolve_right
      (by linarith [norm_nonneg (flatClosedBallVal n x)]), fun h ↦ Or.inl (by rw [h, one_pow])⟩
  mvfderiv_ne_zero p hp hzero := by
    have hgrad_sq : ‖mgradient (𝓡∂ (n + 1)) (poincareBallDefiningFn n) p‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_mgradient, hzero, zero_apply]
    rw [norm_mgradient_poincareBallDefiningFn_eq_one hp, one_pow] at hgrad_sq
    exact one_ne_zero hgrad_sq

private lemma hessian_poincareBallDefiningFn_eq_neg_inner (n : ℕ) (x : FlatClosedBall n)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (poincareBallDefiningFn n) x v w = -inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let U : E → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) / 2
  have hU_cd : ContDiff ℝ 2 U := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2
  have hfd1 (z : E) : HasFDerivAt U (-innerSL ℝ z) z := by
    have h := ((hasFDerivAt_const (1 : ℝ) z).sub (hasFDerivAt_id z).norm_sq).const_smul ((2 : ℝ)⁻¹)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [U, div_eq_inv_mul, smul_eq_mul])).congr_fderiv (by
        ext q; simp [smul_eq_mul])
  have hgradU : gradient U = -id := by
    ext z : 1; exact ext_inner_right ℝ fun q ↦ by
      rw [inner_gradient_left, (hfd1 z).fderiv, neg_apply, innerSL_apply_apply]
      simp [Pi.neg_apply]
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  have hfd2 : fderiv ℝ (fun z : E ↦ -innerSL ℝ z) =
      fun _ ↦ -(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) :=
    funext fun z ↦ ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.neg).fderiv
  rw [show poincareBallDefiningFn n = U ∘ flatClosedBallVal n from
      funext fun z ↦ poincareBallDefiningFn_apply n z,
    hiso.hessian_comp hU_cd.contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by rw [hgradU]; exact differentiableAt_id.neg),
    iteratedFDeriv_two_apply, show fderiv ℝ U = fun z ↦ -innerSL ℝ z from
      funext fun z ↦ (hfd1 z).fderiv, hfd2]
  change -inner ℝ (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal n) x v))
    (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal n) x w)) = _
  rw [← inner_tangentSpace_vectorSpace, hiso.inner_mfderiv]

private lemma norm_sq_mgradient_poincareBallDefiningFn (n : ℕ) (x : FlatClosedBall n) :
    ‖mgradient (𝓡∂ (n + 1)) (poincareBallDefiningFn n) x‖ ^ 2 =
      ‖flatClosedBallVal n x‖ ^ 2 := by
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  have hsmul : flatClosedBallHalfNormSq n = ((2 : ℝ)⁻¹ : ℝ) •
      ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2) ∘ flatClosedBallVal n) := by
    ext z; simp [flatClosedBallHalfNormSq_apply, div_eq_inv_mul]
  have hmf : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)) = flatClosedBallVal n x := by
    have hmg : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun z ↦ ‖z‖ ^ 2)
          (flatClosedBallVal n x)) = (2 : ℝ) • flatClosedBallVal n x := by
      simp only [mgradient_norm_sq_model_space, NormedSpace.fromTangentSpace_apply, two_smul]
      exact two_nsmul (flatClosedBallVal n x)
    rw [hsmul, mgradient_smul, Pi.smul_apply, map_smul,
      hiso.mfderiv_mgradient_comp (((contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiable
        one_ne_zero) _), map_smul, hmg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [mgradient_poincareBallDefiningFn, Pi.neg_apply, norm_neg, norm_eq_sqrt_real_inner,
    ← hiso.inner_mfderiv x, inner_tangentSpace_vectorSpace, hmf, ← norm_eq_sqrt_real_inner]

/-- **Poincaré ball witness**: for every `n : ℕ`, the open Poincaré ball
`(FlatClosedBall n)^\circ` equipped with the conformally compact metric `ρ^{-2} g_{\mathrm{flat}}`
(`ρ(x) = (1 - ‖x‖²)/2`) has constant sectional curvature `-1`. -/
theorem hasConstantSectionalCurvature_poincareBall (n : ℕ) :
    let g' := conformallyCompactMetric (isBoundaryDefiningFunction_poincareBallDefiningFn n);
    let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').isEmbedding.t2Space;
    (leviCivitaConnection (𝓡∂ (n + 1)) (WithMetric g')).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) (-1) :=
  hasConstantSectionalCurvature_conformallyCompact_of_orthonormal
    (isBoundaryDefiningFunction_poincareBallDefiningFn n) fun x₀ e₁ e₂ he_orth ↦ by
      have hK_flat : (leviCivitaConnection (𝓡∂ (n + 1)) (FlatClosedBall n)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x₀.1 e₁ e₂ = 0 := by
        let E := EuclideanSpace ℝ (Fin (n + 1))
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
          IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
        rw [← (isLocalRiemannianIsometry_flatClosedBallVal n).sectionalCurvature_mfderiv
            x₀.1 e₁ e₂,
          CovariantDerivative.sectionalCurvature_apply,
          curvatureTensor_leviCivitaConnection_model_space]
        simp
      have he₁_norm : ‖e₁‖ = 1 := he_orth.1 0
      have he₂_norm : ‖e₂‖ = 1 := he_orth.1 1
      rw [hK_flat, hessian_poincareBallDefiningFn_eq_neg_inner,
        hessian_poincareBallDefiningFn_eq_neg_inner, norm_sq_mgradient_poincareBallDefiningFn,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁_norm, he₂_norm]
      simp only [poincareBallDefiningFn_apply, one_pow]; ring

end PoincareBall

end ConformallyCompact

end RiemannianGeometry

end
