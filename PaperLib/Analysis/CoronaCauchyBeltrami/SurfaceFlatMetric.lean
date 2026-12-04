module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.FlatSurfaceTorus
import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Rotation
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Flat Conformal Metrics on Oriented Surfaces with Nowhere-Vanishing Vector Fields

This module proves that a compact, connected, Hausdorff, oriented smooth surface `M` carrying a
smooth nowhere-vanishing tangent vector field admits a smooth flat Riemannian metric, and is
therefore $C^\infty$-diffeomorphic to the Euclidean $2$-torus $\mathbb{R}^2 / \mathbb{Z}^2$.

The proof proceeds in three stages:
1. Equip `M` with an arbitrary smooth Riemannian metric `g`, normalize the given vector field `X`
   to `e₁ = X / ‖X‖`, and rotate by `+π/2` using the orientation to form a smooth global
   orthonormal frame `(e₁, e₂)`. The connection $1$-form vector field
   `W = ∇_{e₁} e₁ + ∇_{e₂} e₂` satisfies `Scal^g = 2 div W` pointwise, so by the divergence
   theorem `∫_M Scal^g dV_g = 0`.
2. Solve the weak Poisson equation `Δ⁺ w = -Scal^g / 2` in `H¹(M)` and upgrade `w` to a globally
   smooth function `φ ∈ C^∞(M)` via local coordinate representations into Euclidean `W^{1,2}` and
   interior elliptic regularity for smooth uniformly elliptic divergence-form operators.
3. Conformally rescale `g₀ = e^(2φ) g`: the conformal scalar curvature equation yields
   `Scal^{g₀} = 0`, hence vanishing sectional curvature everywhere on the surface `M`. Applying
   `Manifold.nonempty_diffeomorph_torus_of_flat` yields `M ≃ₘ^∞ ℝ² / ℤ²`.

## Main results

- `Manifold.nonempty_diffeomorph_torus_of_nowhereZero_vectorField`: every compact, connected,
  Hausdorff, oriented smooth surface admitting a smooth nowhere-vanishing tangent vector field
  is $C^\infty$-diffeomorphic to $\mathbb{R}^2 / \mathbb{Z}^2$.
-/

public section

namespace Manifold

open Bundle MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped Bundle ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Topology

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Stage 1: Global orthonormal frame implies zero total scalar curvature -/

/-- Existence of a pointwise orthonormal basis `(b x)` with `b x 0 = e₁ x` and `b x 1 = e₂ x`
from pointwise orthonormal tangent vectors `e₁, e₂`. -/
private lemma exists_orthonormalBasis_of_frame
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (e₁ e₂ : ∀ x : M, TangentSpace (𝓡 2) x)
    (he₁₁ : ∀ x : M, ⟪e₁ x, e₁ x⟫_ℝ = 1) (he₂₂ : ∀ x : M, ⟪e₂ x, e₂ x⟫_ℝ = 1)
    (he₁₂ : ∀ x : M, ⟪e₁ x, e₂ x⟫_ℝ = 0) :
    ∃ b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x),
      (∀ x : M, b x 0 = e₁ x) ∧ (∀ x : M, b x 1 = e₂ x) := by
  have he₂₁ : ∀ x : M, ⟪e₂ x, e₁ x⟫_ℝ = 0 := fun x ↦ by rw [real_inner_comm, he₁₂ x]
  have he₁_norm : ∀ x : M, ‖e₁ x‖ = 1 := fun x ↦ by
    have hsq : ‖e₁ x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₁₁ x]
    nlinarith [norm_nonneg (e₁ x)]
  have he₂_norm : ∀ x : M, ‖e₂ x‖ = 1 := fun x ↦ by
    have hsq : ‖e₂ x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₂₂ x]
    nlinarith [norm_nonneg (e₂ x)]
  have horth : ∀ x : M, Orthonormal ℝ ![e₁ x, e₂ x] := by
    intro x
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [he₁_norm x, he₂_norm x, he₁₂ x, he₂₁ x]
  have hfin : ∀ x : M, Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := fun x ↦ by
    rw [TauCeti.finrank_tangentSpace]; simp
  refine ⟨fun x ↦
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
      Module.finite_of_finrank_pos (by rw [hfin x]; norm_num)
    OrthonormalBasis.mkOfOrthogonalEqBot (horth x) (by
      rw [Submodule.orthogonal_eq_bot_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (horth x).linearIndependent, Fintype.card_fin, hfin x]),
    fun x ↦ by simp, fun x ↦ by simp⟩

/-- Pointwise identity `R = 2 * div (a₁ • e₂ - a₂ • e₁)` for a smooth orthonormal frame
`(e₁, e₂)` on a smooth Riemannian surface. -/
private lemma scalarCurvature_eq_two_mul_divergence_of_frame
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (e₁ e₂ : ∀ x : M, TangentSpace (𝓡 2) x)
    (he₁_smooth : CMDiff ∞ (T% e₁)) (he₂_smooth : CMDiff ∞ (T% e₂))
    (he₁₁ : ∀ x : M, ⟪e₁ x, e₁ x⟫_ℝ = 1) (he₂₂ : ∀ x : M, ⟪e₂ x, e₂ x⟫_ℝ = 1)
    (he₁₂ : ∀ x : M, ⟪e₁ x, e₂ x⟫_ℝ = 0)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
    (hb0 : ∀ x : M, b x 0 = e₁ x) (hb1 : ∀ x : M, b x 1 = e₂ x)
    (a₁ a₂ : M → ℝ)
    (ha₁_eq : ∀ y : M, a₁ y =
      ⟪(CovariantDerivative.leviCivitaConnection (𝓡 2) M) e₁ y (e₁ y), e₂ y⟫_ℝ)
    (ha₂_eq : ∀ y : M, a₂ y =
      ⟪(CovariantDerivative.leviCivitaConnection (𝓡 2) M) e₁ y (e₂ y), e₂ y⟫_ℝ)
    (ha₁_mdiff : MDiff a₁) (ha₂_mdiff : MDiff a₂)
    (W : ∀ x : M, TangentSpace (𝓡 2) x)
    (hW_eq : W = a₁ • e₂ - a₂ • e₁)
    (h1_smooth : CMDiff ∞ (T% (a₁ • e₂))) (h2_smooth : CMDiff ∞ (T% (a₂ • e₁))) (x : M) :
    (CovariantDerivative.leviCivitaConnection (𝓡 2) M).scalarCurvature x =
      2 * divergence (𝓡 2) W x := by
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 2) ∞ M›
  set cov := CovariantDerivative.leviCivitaConnection (𝓡 2) M
  have hmc : cov.IsMetricCompatible :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)
  have htf : ∀ {U V : ∀ x : M, TangentSpace (𝓡 2) x} {y : M},
      MDiffAt (T% U) y → MDiffAt (T% V) y →
      cov V y (U y) - cov U y (V y) = VectorField.mlieBracket (𝓡 2) U V y := by
    intro U V y hU hV
    have hzero : cov.torsion y (U y) (V y) = 0 := by
      rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 2)]
      simp
    have htw := CovariantDerivative.torsion_apply cov hU hV
    rw [hzero] at htw
    exact sub_eq_zero.mp htw.symm
  have he₂₁ : ∀ y : M, ⟪e₂ y, e₁ y⟫_ℝ = 0 := fun y ↦ by rw [real_inner_comm, he₁₂ y]
  have hexp : ∀ (y : M) (v : TangentSpace (𝓡 2) y),
      v = ⟪v, e₁ y⟫_ℝ • e₁ y + ⟪v, e₂ y⟫_ℝ • e₂ y := fun y v ↦ by
    have h := ((b y).sum_repr' v).symm
    rw [Fin.sum_univ_two, hb0 y, hb1 y, real_inner_comm v (e₁ y), real_inner_comm v (e₂ y)] at h
    exact h
  have he₁_mdiff : MDiff (T% e₁) := he₁_smooth.mdifferentiable (by simp)
  have he₂_mdiff : MDiff (T% e₂) := he₂_smooth.mdifferentiable (by simp)
  have hself_e₁ : ∀ (y : M) (Z : ∀ x : M, TangentSpace (𝓡 2) x), MDiffAt (T% Z) y →
      ⟪cov e₁ y (Z y), e₁ y⟫_ℝ = 0 := by
    intro y Z _
    have hm := hmc.mvfderiv_inner_eq (x := y) Z (he₁_mdiff y) (he₁_mdiff y)
    have hconst : (fun z : M ↦ ⟪e₁ z, e₁ z⟫_ℝ) = fun _ ↦ (1 : ℝ) := funext he₁₁
    rw [hconst, mvfderiv_const, zero_apply] at hm
    dsimp only at hm
    rw [real_inner_comm (cov e₁ y (Z y)) (e₁ y)] at hm
    linarith
  have hself_e₂ : ∀ (y : M) (Z : ∀ x : M, TangentSpace (𝓡 2) x), MDiffAt (T% Z) y →
      ⟪cov e₂ y (Z y), e₂ y⟫_ℝ = 0 := by
    intro y Z _
    have hm := hmc.mvfderiv_inner_eq (x := y) Z (he₂_mdiff y) (he₂_mdiff y)
    have hconst : (fun z : M ↦ ⟪e₂ z, e₂ z⟫_ℝ) = fun _ ↦ (1 : ℝ) := funext he₂₂
    rw [hconst, mvfderiv_const, zero_apply] at hm
    dsimp only at hm
    rw [real_inner_comm (cov e₂ y (Z y)) (e₂ y)] at hm
    linarith
  have hcross : ∀ (y : M) (Z : ∀ x : M, TangentSpace (𝓡 2) x), MDiffAt (T% Z) y →
      ⟪cov e₂ y (Z y), e₁ y⟫_ℝ = -⟪cov e₁ y (Z y), e₂ y⟫_ℝ := by
    intro y Z _
    have hm := hmc.mvfderiv_inner_eq (x := y) Z (he₁_mdiff y) (he₂_mdiff y)
    have hconst : (fun z : M ↦ ⟪e₁ z, e₂ z⟫_ℝ) = fun _ ↦ (0 : ℝ) := funext he₁₂
    rw [hconst, mvfderiv_const, zero_apply] at hm
    dsimp only at hm
    rw [real_inner_comm (cov e₂ y (Z y)) (e₁ y)] at hm
    linarith
  have hcov11 : ∀ y : M, cov e₁ y (e₁ y) = a₁ y • e₂ y := fun y ↦ by
    conv_lhs => rw [hexp y (cov e₁ y (e₁ y))]
    rw [hself_e₁ y e₁ (he₁_mdiff y), zero_smul, zero_add, ← ha₁_eq y]
  have hcov21 : ∀ y : M, cov e₁ y (e₂ y) = a₂ y • e₂ y := fun y ↦ by
    conv_lhs => rw [hexp y (cov e₁ y (e₂ y))]
    rw [hself_e₁ y e₂ (he₂_mdiff y), zero_smul, zero_add, ← ha₂_eq y]
  have hcov12 : ∀ y : M, cov e₂ y (e₁ y) = -a₁ y • e₁ y := fun y ↦ by
    conv_lhs => rw [hexp y (cov e₂ y (e₁ y))]
    rw [hself_e₂ y e₁ (he₁_mdiff y), zero_smul, add_zero, hcross y e₁ (he₁_mdiff y), ← ha₁_eq y,
      neg_smul]
  have hcov22 : ∀ y : M, cov e₂ y (e₂ y) = -a₂ y • e₁ y := fun y ↦ by
    conv_lhs => rw [hexp y (cov e₂ y (e₂ y))]
    rw [hself_e₂ y e₂ (he₂_mdiff y), zero_smul, add_zero, hcross y e₂ (he₂_mdiff y), ← ha₂_eq y,
      neg_smul]
  have hbr₂₁ : VectorField.mlieBracket (𝓡 2) e₂ e₁ x = a₁ x • e₁ x + a₂ x • e₂ x := by
    rw [← htf (he₂_mdiff x) (he₁_mdiff x), hcov21 x, hcov12 x, neg_smul, sub_neg_eq_add, add_comm]
  have hbr₁₂ : VectorField.mlieBracket (𝓡 2) e₁ e₂ x = -(a₁ x • e₁ x + a₂ x • e₂ x) := by
    rw [VectorField.mlieBracket_swap_apply (V := e₁) (W := e₂), hbr₂₁]
  have hcurv₂₁ : ⟪e₂ x, cov.curvatureTensor x (e₂ x) (e₁ x) (e₁ x)⟫_ℝ =
      mvfderiv (𝓡 2) a₁ x (e₂ x) - mvfderiv (𝓡 2) a₂ x (e₁ x) - a₁ x ^ 2 - a₂ x ^ 2 := by
    rw [cov.curvatureTensor_apply x he₂_smooth he₁_smooth he₁_smooth,
      cov.curvatureOperator_apply, hbr₂₁]
    have hfun₁ : (fun y ↦ cov e₁ y (e₁ y)) = a₁ • e₂ := funext hcov11
    have hfun₂ : (fun y ↦ cov e₁ y (e₂ y)) = a₂ • e₂ := funext hcov21
    rw [hfun₁, hfun₂,
      cov.covariantDerivative_smul_section_apply (ha₁_mdiff x) (he₂_mdiff x) (e₂ x),
      cov.covariantDerivative_smul_section_apply (ha₂_mdiff x) (he₂_mdiff x) (e₁ x),
      (cov e₁ x).map_add, (cov e₁ x).map_smul, (cov e₁ x).map_smul,
      hcov11 x, hcov21 x, hcov12 x, hcov22 x]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
      he₂₁ x, he₂₂ x, mul_zero, mul_one]
    ring
  have hcurv₁₂ : ⟪e₁ x, cov.curvatureTensor x (e₁ x) (e₂ x) (e₂ x)⟫_ℝ =
      mvfderiv (𝓡 2) a₁ x (e₂ x) - mvfderiv (𝓡 2) a₂ x (e₁ x) - a₁ x ^ 2 - a₂ x ^ 2 := by
    rw [cov.curvatureTensor_apply x he₁_smooth he₂_smooth he₂_smooth,
      cov.curvatureOperator_apply, hbr₁₂]
    have hfun₁ : (fun y ↦ cov e₂ y (e₂ y)) = (-a₂) • e₁ := funext fun y ↦ by simp [hcov22 y]
    have hfun₂ : (fun y ↦ cov e₂ y (e₁ y)) = (-a₁) • e₁ := funext fun y ↦ by simp [hcov12 y]
    rw [hfun₁, hfun₂,
      cov.covariantDerivative_smul_section_apply (ha₂_mdiff x).neg (he₁_mdiff x) (e₁ x),
      cov.covariantDerivative_smul_section_apply (ha₁_mdiff x).neg (he₁_mdiff x) (e₂ x),
      (cov e₂ x).map_neg, (cov e₂ x).map_add, (cov e₂ x).map_smul, (cov e₂ x).map_smul,
      hcov12 x, hcov22 x, hcov11 x, hcov21 x]
    have hda₁ : d% (-a₁) x (e₂ x) = -mvfderiv (𝓡 2) a₁ x (e₂ x) := by rw [mvfderiv_neg]; rfl
    have hda₂ : d% (-a₂) x (e₁ x) = -mvfderiv (𝓡 2) a₂ x (e₁ x) := by rw [mvfderiv_neg]; rfl
    rw [hda₁, hda₂]
    simp only [Pi.neg_apply, inner_sub_right, inner_add_right, inner_neg_right,
      real_inner_smul_right, he₁₁ x, he₁₂ x, mul_zero, mul_one]
    ring
  have hdiv : divergence (𝓡 2) W x =
      mvfderiv (𝓡 2) a₁ x (e₂ x) - mvfderiv (𝓡 2) a₂ x (e₁ x) - a₁ x ^ 2 - a₂ x ^ 2 := by
    rw [divergence_eq_sum_inner (𝓡 2) W x (b x), Fin.sum_univ_two, hb0 x, hb1 x]
    have hsub : ∀ v : TangentSpace (𝓡 2) x,
        cov W x v = cov (a₁ • e₂) x v - cov (a₂ • e₁) x v := fun v ↦ by
      rw [hW_eq]
      exact congrArg (fun L ↦ L v) (cov.isCovariantDerivativeOnUniv.sub
        (h1_smooth.mdifferentiable (by simp) x) (h2_smooth.mdifferentiable (by simp) x))
    rw [hsub (e₁ x), hsub (e₂ x),
      cov.covariantDerivative_smul_section_apply (ha₁_mdiff x) (he₂_mdiff x) (e₁ x),
      cov.covariantDerivative_smul_section_apply (ha₂_mdiff x) (he₁_mdiff x) (e₁ x),
      cov.covariantDerivative_smul_section_apply (ha₁_mdiff x) (he₂_mdiff x) (e₂ x),
      cov.covariantDerivative_smul_section_apply (ha₂_mdiff x) (he₁_mdiff x) (e₂ x),
      hcov11 x, hcov21 x, hcov12 x, hcov22 x]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      he₁₁ x, he₂₂ x, he₁₂ x, he₂₁ x, mul_zero, mul_one]
    ring
  have h00 : cov.curvatureTensor x (e₁ x) (e₁ x) (e₁ x) = 0 := by
    rw [cov.curvatureTensor_apply x he₁_smooth he₁_smooth he₁_smooth, cov.curvatureOperator_self]
    rfl
  have h11 : cov.curvatureTensor x (e₂ x) (e₂ x) (e₂ x) = 0 := by
    rw [cov.curvatureTensor_apply x he₂_smooth he₂_smooth he₂_smooth, cov.curvatureOperator_self]
    rfl
  rw [cov.scalarCurvature_eq_sum_inner_curvatureTensor x (b x)]
  simp only [Fin.sum_univ_two, hb0 x, hb1 x]
  rw [h00, h11, inner_zero_right, inner_zero_right, zero_add, add_zero, hcurv₂₁, hcurv₁₂, hdiv]
  ring

/-- On a closed Riemannian surface carrying a smooth global orthonormal frame `(e₁, e₂)`,
the scalar curvature equals `2 * div (a₁ • e₂ - a₂ • e₁)` and therefore integrates to zero. -/
private lemma integral_scalarCurvature_eq_zero_of_orthonormalFrame
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (e₁ e₂ : ∀ x : M, TangentSpace (𝓡 2) x)
    (he₁_smooth : CMDiff ∞ (T% e₁)) (he₂_smooth : CMDiff ∞ (T% e₂))
    (he₁₁ : ∀ x : M, ⟪e₁ x, e₁ x⟫_ℝ = 1) (he₂₂ : ∀ x : M, ⟪e₂ x, e₂ x⟫_ℝ = 1)
    (he₁₂ : ∀ x : M, ⟪e₁ x, e₂ x⟫_ℝ = 0) :
    ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡 2) M).scalarCurvature x
      ∂riemannianVolume (𝓡 2) M = 0 := by
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 2) ∞ M›
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨b, hb0, hb1⟩ := exists_orthonormalBasis_of_frame e₁ e₂ he₁₁ he₂₂ he₁₂
  set cov := CovariantDerivative.leviCivitaConnection (𝓡 2) M
  set a₁ : M → ℝ := fun y ↦ ⟪cov e₁ y (e₁ y), e₂ y⟫_ℝ
  set a₂ : M → ℝ := fun y ↦ ⟪cov e₁ y (e₂ y), e₂ y⟫_ℝ
  have ha₁_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ a₁ :=
    ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2) (E := fun x : M ↦ TangentSpace (𝓡 2) x)
      (b := id) (cov.contMDiff_apply he₁_smooth he₁_smooth) he₂_smooth
  have ha₂_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ a₂ :=
    ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2) (E := fun x : M ↦ TangentSpace (𝓡 2) x)
      (b := id) (cov.contMDiff_apply he₂_smooth he₁_smooth) he₂_smooth
  have h1 : CMDiff ∞ (T% (a₁ • e₂)) := ha₁_smooth.smul_totalSpace he₂_smooth
  have h2 : CMDiff ∞ (T% (a₂ • e₁)) := ha₂_smooth.smul_totalSpace he₁_smooth
  have h2_neg : CMDiff ∞ (T% ((-a₂) • e₁)) := ha₂_smooth.neg.smul_totalSpace he₁_smooth
  set W : ∀ x : M, TangentSpace (𝓡 2) x := a₁ • e₂ - a₂ • e₁
  have hW_smooth : CMDiff ∞ (T% W) := by
    refine (ContMDiff.add_sectionAlong (b := id) h1 h2_neg).congr fun x ↦ ?_
    apply congrArg (TotalSpace.mk' E2 x)
    change a₁ x • e₂ x - a₂ x • e₁ x = a₁ x • e₂ x + (-a₂ x) • e₁ x
    rw [neg_smul, sub_eq_add_neg]
  have hscal_eq : ∀ x : M, cov.scalarCurvature x = 2 * divergence (𝓡 2) W x := fun x ↦
    scalarCurvature_eq_two_mul_divergence_of_frame e₁ e₂ he₁_smooth he₂_smooth he₁₁ he₂₂ he₁₂
      b hb0 hb1 a₁ a₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (ha₁_smooth.mdifferentiable (by simp)) (ha₂_smooth.mdifferentiable (by simp))
      W rfl h1 h2 x
  rw [show (fun x ↦ (CovariantDerivative.leviCivitaConnection (𝓡 2) M).scalarCurvature x) =
      fun x ↦ 2 * divergence (𝓡 2) W x from funext hscal_eq]
  rw [integral_const_mul,
    integral_divergence_eq_zero (hW_smooth.of_le (m := 1) (by simp))
      (HasCompactSupport.of_compactSpace W), mul_zero]

/-- On an oriented closed Riemannian surface carrying a smooth nowhere-vanishing tangent vector
field, the integral of the scalar curvature vanishes. -/
private lemma integral_scalarCurvature_eq_zero_of_nowhereZero_vectorField
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2))
    (X : ∀ x : M, TangentSpace (𝓡 2) x)
    (hX_smooth : CMDiff ∞ (T% X))
    (hX_ne : ∀ x : M, X x ≠ 0) :
    ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡 2) M).scalarCurvature x
      ∂riemannianVolume (𝓡 2) M = 0 := by
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 2) ∞ M›
  have hXX_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : M ↦ ⟪X x, X x⟫_ℝ) :=
    ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2)
      (E := fun x : M ↦ TangentSpace (𝓡 2) x) (b := id) hX_smooth hX_smooth
  have hXX_pos : ∀ x : M, 0 < ⟪X x, X x⟫_ℝ := fun x ↦ real_inner_self_pos.mpr (hX_ne x)
  have hinv_norm_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : M ↦ ‖X x‖⁻¹) := by
    have hsqrt : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : M ↦ Real.sqrt ⟪X x, X x⟫_ℝ) :=
      fun x ↦ (Real.contDiffAt_sqrt (hXX_pos x).ne').contMDiffAt.comp x (hXX_smooth x)
    have hinv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : M ↦ (Real.sqrt ⟪X x, X x⟫_ℝ)⁻¹) :=
      fun x ↦ (contDiffAt_inv (𝕜 := ℝ) (Real.sqrt_pos.mpr (hXX_pos x)).ne').contMDiffAt.comp x
        (hsqrt x)
    refine hinv.congr fun x ↦ ?_
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg (X x))]
  let e₁ : ∀ x : M, TangentSpace (𝓡 2) x := fun x ↦ ‖X x‖⁻¹ • X x
  have he₁_smooth : CMDiff ∞ (T% e₁) := hinv_norm_smooth.smul_totalSpace hX_smooth
  let e₂ : ∀ x : M, TangentSpace (𝓡 2) x := fun x ↦
    let _ := o.fact_finrank_tangentSpace x
    (o.orientationAt x).rightAngleRotation (e₁ x)
  have he₂_smooth : CMDiff ∞ (T% e₂) := o.contMDiff_rightAngleRotation he₁_smooth
  have he₁₁ : ∀ x : M, ⟪e₁ x, e₁ x⟫_ℝ = 1 := fun x ↦ by
    have hn : ‖e₁ x‖ = 1 := by
      simp only [e₁, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hX_ne x))]
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have he₂₂ : ∀ x : M, ⟪e₂ x, e₂ x⟫_ℝ = 1 := fun x ↦ by
    let _ := o.fact_finrank_tangentSpace x
    change ⟪(o.orientationAt x).rightAngleRotation (e₁ x),
      (o.orientationAt x).rightAngleRotation (e₁ x)⟫_ℝ = 1
    rw [Orientation.inner_comp_rightAngleRotation, he₁₁ x]
  have he₁₂ : ∀ x : M, ⟪e₁ x, e₂ x⟫_ℝ = 0 := fun x ↦ by
    let _ := o.fact_finrank_tangentSpace x
    rw [real_inner_comm]
    exact (o.orientationAt x).inner_rightAngleRotation_self (e₁ x)
  exact integral_scalarCurvature_eq_zero_of_orthonormalFrame e₁ e₂ he₁_smooth he₂_smooth
    he₁₁ he₂₂ he₁₂

/-! ### Stage 2: Smooth elliptic regularity for the Poisson equation on a closed surface -/

/-- A continuous linear equivalence `L : E2 ≃L[ℝ] E2` mapping `Module.finBasis ℝ E2` to the
standard orthonormal basis of `E2`. It pushes `(Module.finBasis ℝ E2).addHaar` to `volume`. -/
private noncomputable def finBasisToStdEquiv : E2 ≃L[ℝ] E2 :=
  ((Module.finBasis ℝ E2).equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (finCongr (by simp))).toContinuousLinearEquiv

private lemma map_finBasisToStdEquiv_addHaar :
    Measure.map finBasisToStdEquiv (Module.finBasis ℝ E2).addHaar = volume := by
  rw [Module.Basis.map_addHaar]
  have hmap : (Module.finBasis ℝ E2).map finBasisToStdEquiv.toLinearEquiv =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr (by simp)).symm).toBasis := by
    ext i
    simp [finBasisToStdEquiv]
  rw [hmap]
  exact ((EuclideanSpace.basisFun (Fin 2) ℝ).reindex
    (finCongr (by simp)).symm).addHaar_eq_volume

private lemma finBasisToStdEquiv_symm_single (i : Fin 2) :
    finBasisToStdEquiv.symm (EuclideanSpace.single i 1) =
      Module.finBasis ℝ E2 (finCongr (by simp) i) := by
  have h : finBasisToStdEquiv (Module.finBasis ℝ E2 (finCongr (by simp) i)) =
      EuclideanSpace.single i 1 := by
    change ((Module.finBasis ℝ E2).equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (finCongr (by simp))) (Module.finBasis ℝ E2 (finCongr (by simp) i)) = _
    rw [Module.Basis.equiv_apply]
    simp [EuclideanSpace.basisFun_apply]
  exact finBasisToStdEquiv.injective (by rw [finBasisToStdEquiv.apply_symm_apply, h])

/-- Coordinate expression of the inner product of two Riemannian gradients in `extChartAt`
composed with `finBasisToStdEquiv`. -/
private lemma inner_mgradient_eq_matrixBilinearForm
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (p : M) {z : E2} (hz : finBasisToStdEquiv.symm z ∈ (extChartAt (𝓡 2) p).target)
    {u v : M → ℝ}
    (hu : MDiffAt u ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)))
    (hv : MDiffAt v ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z))) :
    let y := (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
    let e2 : Fin 2 ≃ Fin (Module.finrank ℝ E2) := finCongr (by simp)
    ⟪mgradient (𝓡 2) u y, mgradient (𝓡 2) v y⟫_ℝ =
      matrixBilinearForm
        ((Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p y).submatrix e2 e2)
        (∇ (fun w ↦ v ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm w))) z)
        (∇ (fun w ↦ u ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm w))) z) := by
  intro y e2
  have hy_src : y ∈ (chartAt E2 p).source := by
    have := (extChartAt (𝓡 2) p).map_target hz
    rwa [extChartAt_source] at this
  have hgrad_coord : ∀ (f : M → ℝ), MDiffAt f y → ∀ i : Fin 2,
      (∇ (fun w ↦ f ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm w))) z).ofLp i =
        ⟪Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) p (e2 i) y,
          mgradient (𝓡 2) f y⟫_ℝ := by
    intro f hf i
    set F : E2 → ℝ := fun w ↦ f ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm w))
    have hsymm_diff :
        DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 2) p).symm) (finBasisToStdEquiv.symm z) := by
      have h1 : MDiffAt (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) p (finBasisToStdEquiv.symm z)
          hz).mdifferentiableWithinAt (by simp)).mdifferentiableAt
          ((isOpen_extChartAt_target p).mem_nhds hz)
      exact (hf.comp (finBasisToStdEquiv.symm z) h1).differentiableAt
    have hgrad_inner :
        (∇ F z).ofLp i = fderiv ℝ F z (EuclideanSpace.single i 1) := by
      have h1 : (∇ F z).ofLp i = ⟪∇ F z, EuclideanSpace.single i 1⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad_inner]
    have hchain : fderiv ℝ F z =
        (fderiv ℝ (f ∘ (extChartAt (𝓡 2) p).symm) (finBasisToStdEquiv.symm z)).comp
          finBasisToStdEquiv.symm.toContinuousLinearMap :=
      (hsymm_diff.hasFDerivAt.comp z
        finBasisToStdEquiv.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hchain, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (f ∘ (extChartAt (𝓡 2) p).symm) (finBasisToStdEquiv.symm z))
      (finBasisToStdEquiv.symm (EuclideanSpace.single i 1)) = _
    rw [finBasisToStdEquiv_symm_single i]
    have hchart : fderiv ℝ (f ∘ (extChartAt (𝓡 2) p).symm) (finBasisToStdEquiv.symm z)
        (Module.finBasis ℝ E2 (e2 i)) =
        mvfderiv (𝓡 2) f y (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) p (e2 i) y) := by
      have hly : extChartAt (𝓡 2) p y = finBasisToStdEquiv.symm z :=
        (extChartAt (𝓡 2) p).right_inv hz
      rw [← hly, Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓡 2) p hy_src hf (e2 i)]
    rw [hchart, inner_mgradient_right]
  have hdual_inner : ∀ a b : Fin (Module.finrank ℝ E2),
      ⟪Riemannian.Tensor.chartDualFrame (I := 𝓡 2) p a y,
        Riemannian.Tensor.chartDualFrame (I := 𝓡 2) p b y⟫_ℝ =
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p y a b := by
    intro a b
    conv_lhs => rw [Riemannian.Tensor.chartDualFrame_apply]
    simp only [sum_inner, real_inner_smul_left]
    have h : ∀ k, ⟪Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) p k y,
        Riemannian.Tensor.chartDualFrame (I := 𝓡 2) p b y⟫_ℝ = if b = k then 1 else 0 :=
      fun k ↦ by rw [real_inner_comm]; exact Riemannian.Tensor.inner_chartDualFrame p hy_src b k
    simp [h]
  -- Expand both gradients in `chartDualFrame`.
  have hexp_u := (Riemannian.Tensor.sum_inner_chartDualFrame_smul p hy_src
    (mgradient (𝓡 2) u y)).2
  have hexp_v := (Riemannian.Tensor.sum_inner_chartDualFrame_smul p hy_src
    (mgradient (𝓡 2) v y)).2
  rw [real_inner_comm]
  conv_lhs => rw [← hexp_v, ← hexp_u]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hdual_inner]
  rw [matrixBilinearForm_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Finset.mul_sum,
    hgrad_coord u hu, hgrad_coord v hv]
  rw [Finset.sum_comm, ← Equiv.sum_comp e2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Local uniform ellipticity of `ρ • g⁻¹` on any relatively compact open ball inside a chart. -/
private lemma exists_uniformlyEllipticOn_chart
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (p : M) {B : Opens E2}
    (hB_comp : IsCompact (closure (B : Set E2)))
    (hB_sub : MapsTo finBasisToStdEquiv.symm (closure (B : Set E2)) (extChartAt (𝓡 2) p).target) :
    let e2 : Fin 2 ≃ Fin (Module.finrank ℝ E2) := finCongr (by simp)
    let φ_inv : E2 → M := fun z ↦ (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
    let a : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
      chartVolumeDensity (I := 𝓡 2) p (φ_inv z) •
        (Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p (φ_inv z)).submatrix e2 e2
    ∃ lam Lam : ℝ, UniformlyEllipticOn (B : Set E2) a lam Lam ∧
      ContinuousOn a (closure (B : Set E2)) := by
  intro e2 φ_inv a
  let _ : IsManifold (𝓡 2) (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := 1)
  have hφ_cont : ContinuousOn φ_inv (closure (B : Set E2)) :=
    (continuousOn_extChartAt_symm p).comp finBasisToStdEquiv.symm.continuous.continuousOn hB_sub
  have hφ_src : ∀ z ∈ closure (B : Set E2), φ_inv z ∈ (chartAt E2 p).source := fun z hz ↦ by
    have := (extChartAt (𝓡 2) p).map_target (hB_sub hz)
    rwa [extChartAt_source] at this
  have hρ_cont : ContinuousOn (fun z ↦ chartVolumeDensity (I := 𝓡 2) p (φ_inv z))
      (closure (B : Set E2)) := by
    have h1 := (contMDiffOn_chartVolumeDensity (I := 𝓡 2) (n := 1) p).continuousOn
    refine h1.comp hφ_cont fun z hz ↦ ?_
    simpa only [TangentBundle.trivializationAt_baseSet] using hφ_src z hz
  have hinv_cont : ∀ i j : Fin 2, ContinuousOn
      (fun z ↦ Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p (φ_inv z) (e2 i) (e2 j))
      (closure (B : Set E2)) := fun i j ↦ by
    have h1 := (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓡 2) (n := 1)
      p (e2 i) (e2 j)).continuousOn
    refine h1.comp hφ_cont fun z hz ↦ ?_
    simpa only [TangentBundle.trivializationAt_baseSet] using hφ_src z hz
  have ha_entry_cont : ∀ i j : Fin 2, ContinuousOn (fun z ↦ a z i j) (closure (B : Set E2)) :=
    fun i j ↦ hρ_cont.mul (hinv_cont i j)
  have ha_cont : ContinuousOn a (closure (B : Set E2)) := by
    change ContinuousOn (fun z i j ↦ a z i j) (closure (B : Set E2))
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    exact ha_entry_cont i j
  -- Pointwise positive-definiteness of `a z` for `z ∈ closure B`.
  have ha_pos : ∀ z ∈ closure (B : Set E2), ∀ ξ : E2, ξ ≠ 0 → 0 < (a z).toQuadraticForm' ξ := by
    intro z hz ξ hξ
    have hρ_pos : 0 < chartVolumeDensity (I := 𝓡 2) p (φ_inv z) :=
      chartVolumeDensity_pos p
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hφ_src z hz)
    have hG_pd : (Riemannian.Tensor.chartGramMatrix (I := 𝓡 2) p (φ_inv z)).PosDef :=
      Riemannian.Tensor.posDef_chartGramMatrix p (hφ_src z hz)
    have hGinv_pd : (Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p (φ_inv z)).PosDef := by
      rw [Riemannian.Tensor.chartInvGramMatrix_def]
      exact hG_pd.inv
    have hsub_pd : ((Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p
        (φ_inv z)).submatrix e2 e2).PosDef :=
      hGinv_pd.submatrix e2.injective
    have hξ' : (ξ : Fin 2 → ℝ) ≠ 0 := fun h ↦ hξ (by ext i; exact congrFun h i)
    have hq_pos : 0 < dotProduct (star (ξ : Fin 2 → ℝ))
        (((Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p
          (φ_inv z)).submatrix e2 e2).mulVec (ξ : Fin 2 → ℝ)) :=
      hsub_pd.dotProduct_mulVec_pos hξ'
    simp only [star_trivial] at hq_pos
    have hq_eq : (a z).toQuadraticForm' ξ =
        chartVolumeDensity (I := 𝓡 2) p (φ_inv z) *
          dotProduct (ξ : Fin 2 → ℝ)
            (((Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p
              (φ_inv z)).submatrix e2 e2).mulVec (ξ : Fin 2 → ℝ)) := by
      simp only [Matrix.toQuadraticForm'_apply, a, dotProduct, Matrix.mulVec, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hq_eq]
    exact mul_pos hρ_pos hq_pos
  -- Minimize the quadratic form over compact `closure B × sphere 0 1`.
  by_cases hBne : (closure (B : Set E2)).Nonempty
  · let K : Set (E2 × E2) := closure (B : Set E2) ×ˢ Metric.sphere (0 : E2) 1
    have hK_comp : IsCompact K := hB_comp.prod (isCompact_sphere (0 : E2) 1)
    have hK_ne : K.Nonempty := hBne.prod ⟨EuclideanSpace.single 0 1, by simp⟩
    let Q : E2 × E2 → ℝ := fun p ↦ (a p.1).toQuadraticForm' p.2
    have hQ_cont : ContinuousOn Q K := by
      have h3 : ∀ i j : Fin 2, ContinuousOn (fun p : E2 × E2 ↦
          p.2.ofLp i * (a p.1 i j * p.2.ofLp j)) K := fun i j ↦
        (((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn.mul
          (((ha_entry_cont i j).comp continuousOn_fst (fun _ (hp : _ ∈ K) ↦ hp.1)).mul
            ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn))
      have hsum : ContinuousOn (fun p : E2 × E2 ↦
          (p.2.ofLp 0 * (a p.1 0 0 * p.2.ofLp 0) + p.2.ofLp 0 * (a p.1 0 1 * p.2.ofLp 1)) +
            (p.2.ofLp 1 * (a p.1 1 0 * p.2.ofLp 0) + p.2.ofLp 1 * (a p.1 1 1 * p.2.ofLp 1))) K :=
        ((h3 0 0).add (h3 0 1)).add ((h3 1 0).add (h3 1 1))
      refine hsum.congr fun p _ ↦ ?_
      simp [Q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_add]
    obtain ⟨⟨z₀, ξ₀⟩, hK₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hQ_cont
    have hξ₀_ne : ξ₀ ≠ 0 := by
      intro h; have h1 : ‖ξ₀‖ = 1 := by simpa using hK₀.2
      rw [h, norm_zero] at h1; norm_num at h1
    let lam : ℝ := Q (z₀, ξ₀)
    have hlam_pos : 0 < lam := ha_pos z₀ hK₀.1 ξ₀ hξ₀_ne
    -- Upper bound on entries of `a` on compact `closure B`.
    let Mfun : E2 → ℝ := fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2, |a z i j|
    have hM_cont : ContinuousOn Mfun (closure (B : Set E2)) := by
      have hsum : ContinuousOn (fun z ↦
          (|a z 0 0| + |a z 0 1|) + (|a z 1 0| + |a z 1 1|)) (closure (B : Set E2)) :=
        ((ha_entry_cont 0 0).abs.add (ha_entry_cont 0 1).abs).add
          ((ha_entry_cont 1 0).abs.add (ha_entry_cont 1 1).abs)
      refine hsum.congr fun z _ ↦ ?_
      simp [Mfun, Fin.sum_univ_two]
    obtain ⟨z₁, _, hmax⟩ := hB_comp.exists_isMaxOn hBne hM_cont
    let Lam : ℝ := max lam (Mfun z₁)
    refine ⟨lam, Lam,
      uniformlyEllipticOn_iff.mpr
        ⟨hlam_pos, le_max_left _ _, fun z hz ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩,
      ha_cont⟩
    · by_cases hξ : ξ = 0
      · subst hξ; simp [Matrix.toQuadraticForm'_apply]
      · have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let u : E2 := ‖ξ‖⁻¹ • ξ
        have hu_mem : (z, u) ∈ K := ⟨subset_closure hz, by
          simp [u, norm_smul, inv_mul_cancel₀ hn_pos.ne']⟩
        have hle : lam ≤ Q (z, u) := hmin hu_mem
        have hscale : (a z).toQuadraticForm' ξ = ‖ξ‖ ^ 2 * Q (z, u) := by
          have hξ_eq : ξ = ‖ξ‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn_pos.ne']
          conv_lhs => rw [hξ_eq]
          simp only [Q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, PiLp.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hscale]
        nlinarith [sq_nonneg ‖ξ‖]
    · have hM_le : Mfun z ≤ Lam := (hmax (subset_closure hz)).trans (le_max_right _ _)
      have hcoord : ∀ (v : E2) (i : Fin 2), |v.ofLp i| ≤ ‖v‖ := fun v i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      calc |dotProduct (η : Fin 2 → ℝ) ((a z).mulVec (ξ : Fin 2 → ℝ))|
            = |∑ i : Fin 2, ∑ j : Fin 2, η.ofLp i * (a z i j * ξ.ofLp j)| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ ≤ ∑ i : Fin 2, |∑ j : Fin 2, η.ofLp i * (a z i j * ξ.ofLp j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, |η.ofLp i * (a z i j * ξ.ofLp j)| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (|a z i j| * ‖η‖ * ‖ξ‖) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              have h1 : |η.ofLp i| * (|a z i j| * |ξ.ofLp j|) =
                  |a z i j| * |η.ofLp i| * |ξ.ofLp j| := by ring
              rw [h1]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hcoord η i) (abs_nonneg _))
                (hcoord ξ j) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg η))
        _ = Mfun z * ‖η‖ * ‖ξ‖ := by
              simp only [Mfun, Finset.sum_mul]
        _ ≤ Lam * ‖η‖ * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hM_le (norm_nonneg η)) (norm_nonneg ξ)
  · refine ⟨1, 1, uniformlyEllipticOn_iff.mpr ⟨zero_lt_one, le_rfl, fun z hz ↦
      False.elim (hBne ⟨z, subset_closure hz⟩)⟩, ha_cont⟩

/-- Any function smooth on an open set `B ⊆ E2` agrees locally near every point with a smooth
compactly supported `W^{k,2}` function for every `k : ℕ`. -/
private lemma exists_local_wkp_of_contDiffOn {B : Opens E2} {f : E2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f B) :
    ∀ x ∈ B, ∃ V : Opens E2, x ∈ V ∧ ∀ k : ℕ, ∃ F : Wkp volume V 2 k,
      (Wkp.value k F : E2 → ℝ) =ᵐ[volume.restrict (V : Set E2)] f := by
  classical
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp B.isOpen x hx
  let ζ : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let V : Opens E2 := ⟨Metric.ball x (r / 4), isOpen_ball⟩
  refine ⟨V, Metric.mem_ball_self (by linarith), fun k ↦ ?_⟩
  have htsupp_ζ : tsupport (ζ : E2 → ℝ) ⊆ B := by
    rw [ζ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  let g : E2 → ℝ := fun y ↦ if y ∈ (B : Set E2) then ζ y * f y else 0
  have hg_eq_on : EqOn g (fun y ↦ ζ y * f y) B := fun y hy ↦ by simp only [g, hy, ↓reduceIte]
  have hg_zero_compl : ∀ y ∉ tsupport (ζ : E2 → ℝ), g y = 0 := fun y hy ↦ by
    have hζ0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hyB : y ∈ (B : Set E2)
    · simp only [g, hyB, ↓reduceIte, hζ0, zero_mul]
    · simp only [g, hyB, ↓reduceIte]
  have htsupp_g : tsupport g ⊆ tsupport (ζ : E2 → ℝ) :=
    closure_minimal (fun y hy ↦ by
      by_contra hnot
      exact hy (hg_zero_compl y hnot)) (isClosed_tsupport (ζ : E2 → ℝ))
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyB : y ∈ (B : Set E2)
    · have hmul : ContDiffOn ℝ ∞ (fun z ↦ ζ z * f z) B :=
        (ζ.contDiff (n := (⊤ : ℕ∞))).contDiffOn.mul hf
      have hAt : ContDiffAt ℝ ∞ (fun z ↦ ζ z * f z) y :=
        (hmul y hyB).contDiffAt (B.isOpen.mem_nhds hyB)
      exact hAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (B.isOpen.mem_nhds hyB) fun z hz ↦ hg_eq_on hz)
    · have hnot : y ∈ (tsupport (ζ : E2 → ℝ))ᶜ := fun h ↦ hyB (htsupp_ζ h)
      have hopen : IsOpen (tsupport (ζ : E2 → ℝ))ᶜ :=
        (isClosed_tsupport (ζ : E2 → ℝ)).isOpen_compl
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hnot) fun z hz ↦ hg_zero_compl z hz)
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact ζ.hasCompactSupport
      (subset_closure.trans htsupp_g)
  let ψ : 𝓓((⊤ : Opens E2), ℝ) :=
    { toFun := g
      contDiff' := hg_smooth
      hasCompactSupport' := hg_cs
      tsupport_subset' := fun _ _ ↦ trivial }
  refine ⟨Wkp.restrictL (le_top : V ≤ ⊤) k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ), ?_⟩
  filter_upwards [Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : V ≤ ⊤) k ψ, ae_restrict_mem (μ := volume) V.isOpen.measurableSet] with y hy hyV
  rw [hy]
  have hyB : y ∈ (B : Set E2) := hball (Metric.ball_subset_ball (by linarith) hyV)
  have hζ1 : ζ y = 1 := ζ.one_of_mem_closedBall (Metric.ball_subset_closedBall hyV)
  change g y = f y
  simp only [g, hyB, ↓reduceIte, hζ1, one_mul]

/-- Pushforward of the restricted Haar measure `(finBasis ℝ E2).addHaar` along
`finBasisToStdEquiv` equals `volume.restrict B`. -/
private lemma map_finBasisToStdEquiv_restrict (B : Opens E2) :
    Measure.map finBasisToStdEquiv.toHomeomorph
      ((Module.finBasis ℝ E2).addHaar.restrict (finBasisToStdEquiv.symm '' (B : Set E2))) =
      volume.restrict (B : Set E2) := by
  ext s hs
  change Measure.map finBasisToStdEquiv
      ((Module.finBasis ℝ E2).addHaar.restrict (finBasisToStdEquiv.symm '' (B : Set E2))) s = _
  rw [Measure.map_apply finBasisToStdEquiv.continuous.measurable hs,
    Measure.restrict_apply (finBasisToStdEquiv.continuous.measurable hs),
    Measure.restrict_apply hs, ← map_finBasisToStdEquiv_addHaar,
    Measure.map_apply finBasisToStdEquiv.continuous.measurable
      (hs.inter B.isOpen.measurableSet)]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    exact ⟨hy, by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz⟩
  · rintro ⟨hy, hyB⟩
    exact ⟨hy, finBasisToStdEquiv y, hyB, finBasisToStdEquiv.symm_apply_apply y⟩

/-- Change-of-variables formula pushing a set Bochner integral over a coordinate open set
`U_p = extChartAt⁻¹ (L⁻¹ '' B)` on `M` to a Lebesgue integral over `B ⊆ E2`. -/
private lemma setIntegral_chartBall
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (p : M) {B : Opens E2}
    (hB_sub : MapsTo finBasisToStdEquiv.symm (B : Set E2) (extChartAt (𝓡 2) p).target)
    (h : M → ℝ) :
    let U : Set M := (extChartAt (𝓡 2) p).source ∩
      (extChartAt (𝓡 2) p) ⁻¹' (finBasisToStdEquiv.symm '' (B : Set E2))
    let φ_inv : E2 → M := fun z ↦ (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
    ∫ x in U, h x ∂riemannianVolume (𝓡 2) M =
      ∫ z in (B : Set E2), chartVolumeDensity (I := 𝓡 2) p (φ_inv z) * h (φ_inv z) ∂volume := by
  intro U φ_inv
  have hU_sub : U ⊆ (chartAt E2 p).source := fun x hx ↦ by
    simpa only [extChartAt_source] using hx.1
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (finBasisToStdEquiv.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have himg : (extChartAt (𝓡 2) p) '' U = finBasisToStdEquiv.symm '' (B : Set E2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨φ_inv z, ⟨(extChartAt (𝓡 2) p).map_target (hB_sub hz), ?_⟩,
        (extChartAt (𝓡 2) p).right_inv (hB_sub hz)⟩
      simp only [mem_preimage, φ_inv, (extChartAt (𝓡 2) p).right_inv (hB_sub hz)]
      exact ⟨z, hz, rfl⟩
  rw [setIntegral_riemannianVolume_of_subset hU_sub hU_open.measurableSet h, himg,
    ← map_finBasisToStdEquiv_restrict B,
    finBasisToStdEquiv.toHomeomorph.measurableEmbedding.integral_map]
  simp only [φ_inv, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
  have hmeq : ∀ (m₁ m₂ : MeasurableSpace E2) (hb₁ : @BorelSpace E2 _ m₁)
      (hb₂ : @BorelSpace E2 _ m₂) (s : Set E2) (g : E2 → ℝ),
      @MeasureTheory.integral E2 ℝ _ _ m₁
        (@Measure.restrict E2 m₁
          (@Basis.addHaar _ E2 _ _ _ m₁ hb₁ (Module.finBasis ℝ E2)) s) g =
      @MeasureTheory.integral E2 ℝ _ _ m₂
        (@Measure.restrict E2 m₂
          (@Basis.addHaar _ E2 _ _ _ m₂ hb₂ (Module.finBasis ℝ E2)) s) g := by
    intro m₁ m₂ hb₁ hb₂ s g
    obtain rfl : m₁ = m₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
    rfl
  exact hmeq _ _ _ _ _ _

/-- Change-of-variables formula pushing a set `lintegral` over `U_p` to `B ⊆ E2`. -/
private lemma setLIntegral_chartBall
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (p : M) {B : Opens E2}
    (hB_sub : MapsTo finBasisToStdEquiv.symm (B : Set E2) (extChartAt (𝓡 2) p).target)
    (h : M → ℝ≥0∞) :
    let U : Set M := (extChartAt (𝓡 2) p).source ∩
      (extChartAt (𝓡 2) p) ⁻¹' (finBasisToStdEquiv.symm '' (B : Set E2))
    let φ_inv : E2 → M := fun z ↦ (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
    ∫⁻ x in U, h x ∂riemannianVolume (𝓡 2) M =
      ∫⁻ z in (B : Set E2),
        ENNReal.ofReal (chartVolumeDensity (I := 𝓡 2) p (φ_inv z)) * h (φ_inv z) ∂volume := by
  intro U φ_inv
  have hU_sub : U ⊆ (chartAt E2 p).source := fun x hx ↦ by
    simpa only [extChartAt_source] using hx.1
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (finBasisToStdEquiv.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have himg : (extChartAt (𝓡 2) p) '' U = finBasisToStdEquiv.symm '' (B : Set E2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨φ_inv z, ⟨(extChartAt (𝓡 2) p).map_target (hB_sub hz), ?_⟩,
        (extChartAt (𝓡 2) p).right_inv (hB_sub hz)⟩
      simp only [mem_preimage, φ_inv, (extChartAt (𝓡 2) p).right_inv (hB_sub hz)]
      exact ⟨z, hz, rfl⟩
  rw [setLIntegral_riemannianVolume_of_subset hU_sub hU_open.measurableSet h, himg,
    ← map_finBasisToStdEquiv_restrict B,
    finBasisToStdEquiv.toHomeomorph.measurableEmbedding.lintegral_map]
  simp only [φ_inv, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.symm_apply_apply]
  have hmeq : ∀ (m₁ m₂ : MeasurableSpace E2) (hb₁ : @BorelSpace E2 _ m₁)
      (hb₂ : @BorelSpace E2 _ m₂) (s : Set E2) (g : E2 → ℝ≥0∞),
      @MeasureTheory.lintegral E2 m₁
        (@Measure.restrict E2 m₁
          (@Basis.addHaar _ E2 _ _ _ m₁ hb₁ (Module.finBasis ℝ E2)) s) g =
      @MeasureTheory.lintegral E2 m₂
        (@Measure.restrict E2 m₂
          (@Basis.addHaar _ E2 _ _ _ m₂ hb₂ (Module.finBasis ℝ E2)) s) g := by
    intro m₁ m₂ hb₁ hb₂ s g
    obtain rfl : m₁ = m₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
    rfl
  exact hmeq _ _ _ _ _ _

/-- Extend a Euclidean test function `ψ ∈ 𝓓(B, ℝ)` by zero outside the coordinate open set `U_p`
to a globally smooth function on `M`. -/
private lemma exists_extendTestFunctionToManifold
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M]
    (p : M) {B : Opens E2}
    (hB_sub : MapsTo finBasisToStdEquiv.symm (B : Set E2) (extChartAt (𝓡 2) p).target)
    (ψ : 𝓓(B, ℝ)) :
    let U : Set M := (extChartAt (𝓡 2) p).source ∩
      (extChartAt (𝓡 2) p) ⁻¹' (finBasisToStdEquiv.symm '' (B : Set E2))
    let φ_inv : E2 → M := fun z ↦ (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
    ∃ u : C^∞⟮𝓡 2, M; ℝ⟯,
      (∀ z ∈ (B : Set E2), u (φ_inv z) = ψ z) ∧
      (∀ x ∉ U, u =ᶠ[𝓝 x] 0) := by
  intro U φ_inv
  classical
  let ufun : M → ℝ := fun x ↦
    if x ∈ (extChartAt (𝓡 2) p).source then ψ (finBasisToStdEquiv (extChartAt (𝓡 2) p x)) else 0
  let K : Set M := φ_inv '' tsupport (ψ : E2 → ℝ)
  have htsupp : tsupport (ψ : E2 → ℝ) ⊆ (B : Set E2) := ψ.tsupport_subset'
  have hφ_cont : ContinuousOn φ_inv (tsupport (ψ : E2 → ℝ)) :=
    (continuousOn_extChartAt_symm p).comp finBasisToStdEquiv.symm.continuous.continuousOn
      (fun z hz ↦ hB_sub (htsupp hz))
  have hK_comp : IsCompact K := ψ.hasCompactSupport'.image_of_continuousOn hφ_cont
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_sub_U : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hzB : z ∈ (B : Set E2) := htsupp hz
    refine ⟨(extChartAt (𝓡 2) p).map_target (hB_sub hzB), ?_⟩
    simp only [mem_preimage, φ_inv, (extChartAt (𝓡 2) p).right_inv (hB_sub hzB)]
    exact ⟨z, hzB, rfl⟩
  have hu_zero_complK : ∀ x ∈ Kᶜ, ufun x = 0 := by
    intro x hx
    by_cases hsrc : x ∈ (extChartAt (𝓡 2) p).source
    · simp only [ufun, hsrc, ↓reduceIte]
      have hnot : finBasisToStdEquiv (extChartAt (𝓡 2) p x) ∉ tsupport (ψ : E2 → ℝ) := by
        intro hmem
        apply hx
        refine ⟨finBasisToStdEquiv (extChartAt (𝓡 2) p x), hmem, ?_⟩
        simp only [φ_inv, ContinuousLinearEquiv.symm_apply_apply]
        exact (extChartAt (𝓡 2) p).left_inv hsrc
      exact image_eq_zero_of_notMem_tsupport hnot
    · simp only [ufun, hsrc, ↓reduceIte]
  have hu_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ufun := by
    intro x
    by_cases hsrc : x ∈ (extChartAt (𝓡 2) p).source
    · have hchart : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p) (extChartAt (𝓡 2) p).source :=
        by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := 𝓡 2) (x := p)
      have h1 : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
          (fun y ↦ ψ (finBasisToStdEquiv (extChartAt (𝓡 2) p y))) (extChartAt (𝓡 2) p).source :=
        (ψ.contDiff'.comp finBasisToStdEquiv.contDiff).contMDiff.comp_contMDiffOn hchart
      have hAt := (h1 x hsrc).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hsrc)
      exact hAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_extChartAt_source p).mem_nhds hsrc) fun y hy ↦ by
          simp only [ufun, hy, ↓reduceIte])
    · have hxK : x ∈ Kᶜ := fun h ↦ hsrc (hK_sub_U h).1
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxK) fun y hy ↦
          hu_zero_complK y hy)
  refine ⟨⟨ufun, hu_smooth⟩, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · have hsrc : φ_inv z ∈ (extChartAt (𝓡 2) p).source :=
      (extChartAt (𝓡 2) p).map_target (hB_sub hz)
    change ufun (φ_inv z) = ψ z
    simp only [ufun, hsrc, ↓reduceIte, φ_inv, (extChartAt (𝓡 2) p).right_inv (hB_sub hz),
      ContinuousLinearEquiv.apply_symm_apply]
  · have hxK : x ∈ Kᶜ := fun h ↦ hx (hK_sub_U h)
    exact Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxK) fun y hy ↦
      hu_zero_complK y hy

/-- Density extension of a weak Poisson identity from `𝓓(B, ℝ)` to `W^{1,2}_0(B)`. -/
private lemma energyFormH1_w1p0_of_testFunction
    {B : Opens E2} {a : E2 → Matrix (Fin 2) (Fin 2) ℝ} {fB : E2 → ℝ}
    (hcoeff : MemLp (fun z ↦ energyIntegrand (a z) ((0 : E2 → E2) z) ((0 : E2 → ℝ) z)) ⊤
      (volume.restrict (B : Set E2)))
    (hfB_memLp : MemLp fB 2 (volume.restrict (B : Set E2)))
    (u : W1p volume B 2)
    (hweak_test : ∀ ψ : 𝓓(B, ℝ),
      energyFormH1 a (0 : E2 → E2) (0 : E2 → ℝ) u (W1p.ofTestFunctionₗ volume B 2 ψ) =
        ∫ z in (B : Set E2), fB z * W1p.value (W1p.ofTestFunctionₗ volume B 2 ψ) z ∂volume) :
    ∀ v : W1p0 volume B 2,
      energyFormH1 a (0 : E2 → E2) (0 : E2 → ℝ) u (v : W1p volume B 2) =
        ∫ z in (B : Set E2), fB z * W1p.value (v : W1p volume B 2) z ∂volume := by
  let fB_Lp : Lp ℝ 2 (volume.restrict (B : Set E2)) := hfB_memLp.toLp fB
  have hinner_eq : ∀ v : W1p volume B 2,
      ⟪fB_Lp, W1p.valueL v⟫_ℝ =
        ∫ z in (B : Set E2), fB z * W1p.value v z ∂volume := fun v ↦ by
    rw [L2.inner_def, W1p.valueL_apply]
    refine integral_congr_ae ?_
    filter_upwards [hfB_memLp.coeFn_toLp] with z hz
    rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]
  have hclosed : IsClosed { v : W1p volume B 2 |
      energyFormH1L hcoeff u v = ⟪fB_Lp, W1p.valueL v⟫_ℝ } :=
    isClosed_eq (energyFormH1L hcoeff u).continuous
      ((innerSL ℝ fB_Lp).continuous.comp W1p.valueL.continuous)
  have hsub := w1p0Submodule_subset_of_isClosed hclosed fun ψ ↦ by
    change energyFormH1L hcoeff u (W1p.ofTestFunctionₗ volume B 2 ψ) =
      ⟪fB_Lp, W1p.valueL (W1p.ofTestFunctionₗ volume B 2 ψ)⟫_ℝ
    rw [energyFormH1L_apply, hinner_eq]
    exact hweak_test ψ
  intro v
  have hv := hsub v.2
  change energyFormH1L hcoeff u (v : W1p volume B 2) =
    ⟪fB_Lp, W1p.valueL (v : W1p volume B 2)⟫_ℝ at hv
  rw [energyFormH1L_apply, hinner_eq] at hv
  exact hv

/-- Coordinate weak Poisson identity on `W^{1,2}_0(B)` pushed down from a weak solution
`w ∈ H¹(M)`. -/
private lemma local_weak_poisson_w1p0
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    {f : M → ℝ} {w : SobolevH1 (𝓡 2) M}
    (hw_weak : ∀ v : C^∞⟮𝓡 2, M; ℝ⟯,
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth v) =
        ∫ x, f x * v x ∂riemannianVolume (𝓡 2) M)
    (p : M) {Ω B : Opens E2} (hB_le : B ≤ Ω)
    (hB_sub : MapsTo finBasisToStdEquiv.symm (B : Set E2) (extChartAt (𝓡 2) p).target)
    {T : SobolevH1 (𝓡 2) M →L[ℝ] W1p volume Ω 2}
    (hTsmooth : ∀ u : C^∞⟮𝓡 2, M; ℝ⟯,
      (W1p.gradient (T (SobolevH1.ofSmooth u)) : E2 → E2) =ᵐ[volume.restrict (Ω : Set E2)]
        ∇ (fun z ↦ u ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z))))
    (a : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (ha_eq : ∀ z, a z =
      chartVolumeDensity (I := 𝓡 2) p ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)) •
        (Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p
          ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z))).submatrix
            (finCongr (by simp : 2 = Module.finrank ℝ E2))
            (finCongr (by simp : 2 = Module.finrank ℝ E2)))
    (fB : E2 → ℝ)
    (hfB_eq : ∀ z, fB z = f ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)) *
      chartVolumeDensity (I := 𝓡 2) p ((extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)))
    (hcoeff : MemLp (fun z ↦ energyIntegrand (a z) ((0 : E2 → E2) z) ((0 : E2 → ℝ) z)) ⊤
      (volume.restrict (B : Set E2)))
    (hfB_memLp : MemLp fB 2 (volume.restrict (B : Set E2))) :
    ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 0 (W1p.restrictL hB_le (T w)) (v : W1p volume B 2) =
        ∫ z in (B : Set E2), fB z * W1p.value (v : W1p volume B 2) z ∂volume := by
  let φ_inv : E2 → M := fun z ↦ (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
  let U : Set M := (extChartAt (𝓡 2) p).source ∩
    (extChartAt (𝓡 2) p) ⁻¹' (finBasisToStdEquiv.symm '' (B : Set E2))
  refine energyFormH1_w1p0_of_testFunction hcoeff hfB_memLp (W1p.restrictL hB_le (T w)) fun ψ ↦ ?_
  obtain ⟨u_ψ, hu_ψ_eq, hu_ψ_zero⟩ := exists_extendTestFunctionToManifold p hB_sub ψ
  have hu_ψ_grad_zero : ∀ x ∉ U, mgradient (𝓡 2) u_ψ x = 0 := fun x hx ↦ by
    rw [mgradient_eq_zero_iff]
    have hhas : HasMFDerivAt (𝓡 2) 𝓘(ℝ) (u_ψ : M → ℝ) x 0 :=
      (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (0 : ℝ) x).congr_of_eventuallyEq
        (hu_ψ_zero x hx)
    exact hhas.mfderiv
  have hdir_eq : ∀ z : SobolevH1 (𝓡 2) M,
      SobolevH1.dirichletForm z (SobolevH1.ofSmooth u_ψ) =
        energyFormH1 a 0 0 (W1p.restrictL hB_le (T z))
          (W1p.ofTestFunctionₗ volume B 2 ψ) := by
    intro z
    have hlhs : Continuous (fun z : SobolevH1 (𝓡 2) M ↦
        SobolevH1.dirichletForm z (SobolevH1.ofSmooth u_ψ)) :=
      (ContinuousLinearMap.apply ℝ ℝ (SobolevH1.ofSmooth u_ψ)).continuous.comp
        SobolevH1.dirichletForm.continuous
    have hrhs : Continuous (fun z : SobolevH1 (𝓡 2) M ↦
        energyFormH1L hcoeff (W1p.restrictL hB_le (T z))
          (W1p.ofTestFunctionₗ volume B 2 ψ)) :=
      (ContinuousLinearMap.apply ℝ ℝ (W1p.ofTestFunctionₗ volume B 2 ψ)).continuous.comp
        ((energyFormH1L hcoeff).continuous.comp
          ((W1p.restrictL hB_le).continuous.comp T.continuous))
    have hclosed : IsClosed { z : SobolevH1 (𝓡 2) M |
        SobolevH1.dirichletForm z (SobolevH1.ofSmooth u_ψ) =
          energyFormH1 a 0 0 (W1p.restrictL hB_le (T z))
            (W1p.ofTestFunctionₗ volume B 2 ψ) } := by
      simpa only [energyFormH1L_apply] using isClosed_eq hlhs hrhs
    refine SobolevH1.induction_on z hclosed fun u ↦ ?_
    rw [SobolevH1.dirichletForm_ofSmooth,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
        simp [hu_ψ_grad_zero x hx],
      setIntegral_chartBall p hB_sub,
      energyFormH1_zero_zero_eq_setIntegral]
    have hgrad_u :
        W1p.gradient (W1p.restrictL hB_le (T (SobolevH1.ofSmooth u))) =ᵐ[volume.restrict B]
          ∇ (fun z ↦ u (φ_inv z)) :=
      (W1p.gradient_restrictL_ae hB_le (T (SobolevH1.ofSmooth u))).trans
        (ae_restrict_of_ae_restrict_of_subset hB_le (hTsmooth u))
    have hgrad_ψ :
        W1p.gradient (W1p.ofTestFunctionₗ volume B 2 ψ) =ᵐ[volume.restrict B]
          ∇ (ψ : E2 → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae 2 ψ
    refine integral_congr_ae ?_
    filter_upwards [hgrad_u, hgrad_ψ,
      ae_restrict_mem (μ := volume) B.isOpen.measurableSet] with z hgu hgψ hzB
    have hgrad_uψ_eq : ∇ (fun w ↦ u_ψ (φ_inv w)) z = ∇ (ψ : E2 → ℝ) z := by
      simp only [gradient]
      congr 1
      exact Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (B.isOpen.mem_nhds hzB) fun w hw ↦ hu_ψ_eq w hw)
    rw [hgu, hgψ, ← hgrad_uψ_eq,
      inner_mgradient_eq_matrixBilinearForm p (hB_sub hzB)
        (u.contMDiff.mdifferentiable (by simp) _)
        (u_ψ.contMDiff.mdifferentiable (by simp) _), ha_eq z]
    simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← hdir_eq w, hw_weak u_ψ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
      have h0 : u_ψ x = 0 := (hu_ψ_zero x hx).eq_of_nhds
      simp [h0],
    setIntegral_chartBall p hB_sub]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ,
    ae_restrict_mem (μ := volume) B.isOpen.measurableSet] with z hv hzB
  rw [hv, hu_ψ_eq z hzB, hfB_eq z]
  ring

/-- Local smooth elliptic regularity at a point `p : M` for a weak Poisson solution `w ∈ H¹(M)`. -/
private lemma exists_local_smooth_of_weak_poisson
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    {f : M → ℝ} (hf_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    {w : SobolevH1 (𝓡 2) M}
    (hw_weak : ∀ v : C^∞⟮𝓡 2, M; ℝ⟯,
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth v) =
        ∫ x, f x * v x ∂riemannianVolume (𝓡 2) M)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ φ_p : M → ℝ, ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ φ_p U ∧
        (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume (𝓡 2) M).restrict U] φ_p := by
  classical
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 2) ∞ M›
  let _ : IsManifold (𝓡 2) (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let dV := riemannianVolume (𝓡 2) M
  obtain ⟨Ω, hpΩ, hΩsub, T, hTsmooth, hTval⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := 𝓡 2) (M := M) p
      finBasisToStdEquiv
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hpΩ)
  let B : Opens E2 := ⟨Metric.ball (finBasisToStdEquiv (extChartAt (𝓡 2) p p)) r, isOpen_ball⟩
  have hB_le : B ≤ Ω := fun z hz ↦ hr_sub (Metric.ball_subset_closedBall hz)
  have hB_cl_sub_Ω : closure (B : Set E2) ⊆ Ω :=
    (closure_minimal Metric.ball_subset_closedBall isClosed_closedBall).trans hr_sub
  have hB_comp : IsCompact (closure (B : Set E2)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall isClosed_closedBall)
  have hB_cl_sub : MapsTo finBasisToStdEquiv.symm (closure (B : Set E2))
      (extChartAt (𝓡 2) p).target := fun z hz ↦ hΩsub (hB_cl_sub_Ω hz)
  have hB_sub : MapsTo finBasisToStdEquiv.symm (B : Set E2) (extChartAt (𝓡 2) p).target :=
    fun z hz ↦ hB_cl_sub (subset_closure hz)
  let e2 : Fin 2 ≃ Fin (Module.finrank ℝ E2) := finCongr (by simp)
  let φ_inv : E2 → M := fun z ↦ (extChartAt (𝓡 2) p).symm (finBasisToStdEquiv.symm z)
  let a : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    chartVolumeDensity (I := 𝓡 2) p (φ_inv z) •
      (Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) p (φ_inv z)).submatrix e2 e2
  let fB : E2 → ℝ := fun z ↦ f (φ_inv z) * chartVolumeDensity (I := 𝓡 2) p (φ_inv z)
  let U : Set M := (extChartAt (𝓡 2) p).source ∩
    (extChartAt (𝓡 2) p) ⁻¹' (finBasisToStdEquiv.symm '' (B : Set E2))
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (finBasisToStdEquiv.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have hpU : p ∈ U := ⟨mem_extChartAt_source p,
    ⟨finBasisToStdEquiv (extChartAt (𝓡 2) p p), Metric.mem_ball_self hr_pos,
      finBasisToStdEquiv.symm_apply_apply _⟩⟩
  obtain ⟨lam, Lam, ha_ell, ha_cont⟩ :=
    exists_uniformlyEllipticOn_chart p hB_comp hB_cl_sub
  have hφ_inv_smooth : ContMDiffOn 𝓘(ℝ, E2) (𝓡 2) ∞ φ_inv (B : Set E2) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 2) p).comp
      finBasisToStdEquiv.symm.contDiff.contMDiff.contMDiffOn hB_sub
  have hφ_inv_src : ∀ z ∈ closure (B : Set E2), φ_inv z ∈ (chartAt E2 p).source := fun z hz ↦ by
    have := (extChartAt (𝓡 2) p).map_target (hB_cl_sub hz)
    rwa [extChartAt_source] at this
  have hρ_smooth : ContDiffOn ℝ ∞ (fun z ↦ chartVolumeDensity (I := 𝓡 2) p (φ_inv z))
      (B : Set E2) := by
    have h1 := (contMDiffOn_chartVolumeDensity (I := 𝓡 2) (n := ∞) p).comp hφ_inv_smooth
      (fun z hz ↦ by
        simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using
          hφ_inv_src z (subset_closure hz))
    exact contMDiffOn_iff_contDiffOn.mp h1
  have ha_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ a z i j) (B : Set E2) := by
    intro i j
    have h1 := (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓡 2) (n := ∞)
      p (e2 i) (e2 j)).comp hφ_inv_smooth
      (fun z hz ↦ by
        simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using
          hφ_inv_src z (subset_closure hz))
    exact hρ_smooth.mul (contMDiffOn_iff_contDiffOn.mp h1)
  have hfB_smooth : ContDiffOn ℝ ∞ fB (B : Set E2) :=
    (contMDiffOn_iff_contDiffOn.mp (hf_smooth.comp_contMDiffOn hφ_inv_smooth)).mul hρ_smooth
  have hφ_cont : ContinuousOn φ_inv (closure (B : Set E2)) :=
    (continuousOn_extChartAt_symm p).comp
      finBasisToStdEquiv.symm.continuous.continuousOn hB_cl_sub
  have hρ_cont : ContinuousOn (fun z ↦ chartVolumeDensity (I := 𝓡 2) p (φ_inv z))
      (closure (B : Set E2)) :=
    (contMDiffOn_chartVolumeDensity (I := 𝓡 2) (n := 1) p).continuousOn.comp hφ_cont
      (fun z hz ↦ by simpa only [TangentBundle.trivializationAt_baseSet] using hφ_inv_src z hz)
  have hfB_cont : ContinuousOn fB (closure (B : Set E2)) :=
    (hf_smooth.continuous.comp_continuousOn hφ_cont).mul hρ_cont
  have _ : IsFiniteMeasure (volume.restrict (B : Set E2)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hB_comp.measure_lt_top⟩
  have hfB_memLp : MemLp fB 2 (volume.restrict (B : Set E2)) :=
    (hfB_cont.memLp_top_restrict_of_subset_isCompact hB_comp
      B.isOpen.measurableSet subset_closure).mono_exponent le_top
  have hcoeff : MemLp (fun z ↦ energyIntegrand (a z) ((0 : E2 → E2) z) ((0 : E2 → ℝ) z)) ⊤
      (volume.restrict (B : Set E2)) :=
    memLp_energyIntegrand_of_continuousOn hB_comp ha_cont continuousOn_const continuousOn_const
  have hweak_w1p0 :=
    local_weak_poisson_w1p0 hw_weak p hB_le hB_sub (fun u ↦ (hTsmooth u).2) a (fun _ ↦ rfl)
      fB (fun _ ↦ rfl) hcoeff hfB_memLp
  obtain ⟨g_p, hg_p_smooth, hg_p_ae⟩ :=
    ha_ell.exists_contDiffOn_ae_eq_of_contDiffOn ha_smooth contDiffOn_const contDiffOn_const
      (exists_local_wkp_of_contDiffOn hfB_smooth) hweak_w1p0
  let φ_p : M → ℝ := fun x ↦ g_p (finBasisToStdEquiv (extChartAt (𝓡 2) p x))
  have hφ_p_smooth : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ φ_p U := by
    have hchart0 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p) (extChartAt (𝓡 2) p).source :=
      by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := 𝓡 2) (x := p)
    have hchart : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p) U :=
      hchart0.mono fun _ hx ↦ hx.1
    have h1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E2) ∞
        (fun x ↦ finBasisToStdEquiv (extChartAt (𝓡 2) p x)) U :=
      finBasisToStdEquiv.contDiff.contMDiff.comp_contMDiffOn hchart
    refine (contMDiffOn_iff_contDiffOn.mpr hg_p_smooth).comp h1 fun x hx ↦ ?_
    rcases hx.2 with ⟨z, hz, hzx⟩
    change finBasisToStdEquiv (extChartAt (𝓡 2) p x) ∈ (B : Set E2)
    rw [← hzx, ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  have hφ_p_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[dV.restrict U] φ_p := by
    have hval1 : (fun z ↦ SobolevH1.toLp w (φ_inv z)) =ᵐ[volume.restrict (B : Set E2)]
        (W1p.value (T w) : E2 → ℝ) :=
      Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hB_le (hTval w))
    have hval2 : (W1p.value (T w) : E2 → ℝ) =ᵐ[volume.restrict (B : Set E2)]
        (W1p.value (W1p.restrictL hB_le (T w)) : E2 → ℝ) :=
      (W1p.value_restrictL_ae hB_le (T w)).symm
    have hval_B : (fun z ↦ SobolevH1.toLp w (φ_inv z)) =ᵐ[volume.restrict (B : Set E2)] g_p :=
      hval1.trans (hval2.trans hg_p_ae)
    have hdiff_zero :
        (fun z ↦ ENNReal.ofReal |(SobolevH1.toLp w : M → ℝ) (φ_inv z) - φ_p (φ_inv z)|)
          =ᵐ[volume.restrict (B : Set E2)] 0 := by
      filter_upwards [hval_B, ae_restrict_mem (μ := volume) B.isOpen.measurableSet] with z hz hzB
      simp only [Pi.zero_apply, φ_p, φ_inv, (extChartAt (𝓡 2) p).right_inv (hB_sub hzB),
        ContinuousLinearEquiv.apply_symm_apply, hz, sub_self, abs_zero, ENNReal.ofReal_zero]
    have hlint : ∫⁻ x in U, ENNReal.ofReal |(SobolevH1.toLp w : M → ℝ) x - φ_p x| ∂dV = 0 := by
      rw [setLIntegral_chartBall p hB_sub]
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact (((hρ_cont.mono subset_closure).aemeasurable
          B.isOpen.measurableSet).ennreal_ofReal).mul (aemeasurable_const.congr hdiff_zero.symm)
      · filter_upwards [hdiff_zero] with z hz
        change ENNReal.ofReal _ *
          ENNReal.ofReal |(SobolevH1.toLp w : M → ℝ) (φ_inv z) - φ_p (φ_inv z)| = 0
        rw [hz, Pi.zero_apply, mul_zero]
    have hmeas : AEMeasurable
        (fun x ↦ ENNReal.ofReal |(SobolevH1.toLp w : M → ℝ) x - φ_p x|) (dV.restrict U) :=
      (((Lp.aestronglyMeasurable (SobolevH1.toLp w)).restrict.sub
        (hφ_p_smooth.continuousOn.aestronglyMeasurable
          hU_open.measurableSet)).norm.aemeasurable).ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff' hmeas).mp hlint] with x hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hx))
  exact ⟨U, hU_open, hpU, φ_p, hφ_p_smooth, hφ_p_ae⟩

/-- **Smooth elliptic regularity for the Poisson equation on a closed connected surface.**
Given a smooth function `f : M → ℝ` with `∫ f dV = 0`, there exists a smooth function `φ : M → ℝ`
solving `-Δφ = f` everywhere on `M`. -/
private lemma exists_contMDiff_neg_laplaceBeltrami_eq
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (f : M → ℝ) (hf_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hf_int : ∫ x, f x ∂riemannianVolume (𝓡 2) M = 0) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ ∧ ∀ x : M, -laplaceBeltrami (𝓡 2) φ x = f x := by
  classical
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 2) ∞ M›
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let dV := riemannianVolume (𝓡 2) M
  let fM : C^∞⟮𝓡 2, M; ℝ⟯ := ⟨f, hf_smooth⟩
  let fLp : Lp ℝ 2 dV := SobolevH1.toLp (SobolevH1.ofSmooth fM)
  have hfLp_ae : (fLp : M → ℝ) =ᵐ[dV] f := SobolevH1.toLp_ofSmooth_ae_eq fM
  have hfLp_int : ∫ x, fLp x ∂dV = 0 := (integral_congr_ae hfLp_ae).trans hf_int
  obtain ⟨w, ⟨_, hw_weak⟩, _⟩ := SobolevH1.existsUnique_dirichletForm_eq fLp hfLp_int
  have hw_smooth : ∀ v : C^∞⟮𝓡 2, M; ℝ⟯,
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth v) = ∫ x, f x * v x ∂dV := fun v ↦ by
    rw [hw_weak (SobolevH1.ofSmooth v)]
    exact integral_congr_ae (hfLp_ae.mul (SobolevH1.toLp_ofSmooth_ae_eq v))
  choose U hU_open hpU loc hloc_smooth hloc_ae using
    exists_local_smooth_of_weak_poisson hf_smooth hw_smooth
  have _ : dV.IsOpenPosMeasure := isOpenPosMeasure_riemannianVolume (I := 𝓡 2) (M := M)
  have hagree : ∀ p q : M, ∀ x ∈ U p ∩ U q, loc p x = loc q x := by
    intro p q x hx
    have hae1 : (SobolevH1.toLp w : M → ℝ) =ᵐ[dV.restrict (U p ∩ U q)] loc p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hloc_ae p)
    have hae2 : (SobolevH1.toLp w : M → ℝ) =ᵐ[dV.restrict (U p ∩ U q)] loc q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hloc_ae q)
    have hae : loc p =ᵐ[dV.restrict (U p ∩ U q)] loc q := hae1.symm.trans hae2
    by_contra hne
    have hcont : ContinuousOn (fun y ↦ loc p y - loc q y) (U p ∩ U q) :=
      ((hloc_smooth p).continuousOn.mono inter_subset_left).sub
        ((hloc_smooth q).continuousOn.mono inter_subset_right)
    have hV_open : IsOpen ((U p ∩ U q) ∩ { y | loc p y - loc q y ≠ 0 }) :=
      hcont.isOpen_inter_preimage ((hU_open p).inter (hU_open q)) isOpen_ne
    have hpos : 0 < dV ((U p ∩ U q) ∩ { y | loc p y - loc q y ≠ 0 }) :=
      hV_open.measure_pos dV ⟨x, hx, sub_ne_zero.mpr hne⟩
    have hzero : dV ((U p ∩ U q) ∩ { y | loc p y - loc q y ≠ 0 }) = 0 := by
      have hsub : (U p ∩ U q) ∩ { y | loc p y - loc q y ≠ 0 } ⊆
          (U p ∩ U q) ∩ { y | loc p y ≠ loc q y } := fun y hy ↦ ⟨hy.1, sub_ne_zero.mp hy.2⟩
      have h0 : dV.restrict (U p ∩ U q) { y | loc p y ≠ loc q y } = 0 := hae
      rw [Measure.restrict_apply' ((hU_open p).inter (hU_open q)).measurableSet] at h0
      exact measure_mono_null (by simpa [inter_comm] using hsub) h0
    exact hpos.ne' hzero
  let φ : M → ℝ := fun x ↦ loc x x
  have hφ_eq_loc : ∀ p : M, ∀ x ∈ U p, φ x = loc p x := fun p x hx ↦
    hagree x p x ⟨hpU x, hx⟩
  have hφ_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ := fun p ↦
    ((hloc_smooth p p (hpU p)).contMDiffAt ((hU_open p).mem_nhds (hpU p))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hU_open p).mem_nhds (hpU p)) fun x hx ↦ hφ_eq_loc p x hx)
  have hφ_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[dV] φ := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hpU x⟩)
    have hsub : { x : M | (SobolevH1.toLp w : M → ℝ) x ≠ φ x } ⊆
        ⋃ p ∈ s, { x : M | (SobolevH1.toLp w : M → ℝ) x ≠ loc p x } ∩ U p := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      refine mem_iUnion₂.mpr ⟨p, hp, ?_, hxp⟩
      change (SobolevH1.toLp w : M → ℝ) x ≠ loc p x
      rwa [← hφ_eq_loc p x hxp]
    refine measure_mono_null hsub
      ((MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun p _ ↦ ?_)
    have h0 : dV.restrict (U p) { x : M | (SobolevH1.toLp w : M → ℝ) x ≠ loc p x } = 0 :=
      hloc_ae p
    rwa [Measure.restrict_apply' (hU_open p).measurableSet] at h0
  let φM : C^∞⟮𝓡 2, M; ℝ⟯ := ⟨φ, hφ_smooth⟩
  have hw_eq : w = SobolevH1.ofSmooth φM :=
    SobolevH1.toLp_injective (Lp.ext (hφ_ae.trans (SobolevH1.toLp_ofSmooth_ae_eq φM).symm))
  have hΔφ_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 2) φ) :=
    contMDiff_laplaceBeltrami (n := (∞ : ℕ∞ω)) (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω))
      (by simp) (by simp) (hφ_smooth.of_le (by simp))
  let ψM : C^∞⟮𝓡 2, M; ℝ⟯ := ⟨fun x ↦ -laplaceBeltrami (𝓡 2) φ x - f x,
    hΔφ_smooth.neg.sub hf_smooth⟩
  have hsq_int : ∫ x, (-laplaceBeltrami (𝓡 2) φ x - f x) ^ 2 ∂dV = 0 := by
    have h1 := hw_smooth ψM
    rw [hw_eq, SobolevH1.dirichletForm_comm, SobolevH1.dirichletForm_ofSmooth_right] at h1
    change ∫ x, SobolevH1.toLp (SobolevH1.ofSmooth ψM) x * -laplaceBeltrami (𝓡 2) φ x ∂dV =
      ∫ x, f x * ψM x ∂dV at h1
    have h1_lhs :
        ∫ x, SobolevH1.toLp (SobolevH1.ofSmooth ψM) x * -laplaceBeltrami (𝓡 2) φ x ∂dV =
          ∫ x, ψM x * -laplaceBeltrami (𝓡 2) φ x ∂dV :=
      integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq ψM).mono fun x hx ↦
        congrArg (· * -laplaceBeltrami (𝓡 2) φ x) hx)
    rw [h1_lhs] at h1
    have hsub_int := integral_sub
      ((ψM.contMDiff.continuous.mul hΔφ_smooth.continuous.neg).integrable_of_hasCompactSupport
        (μ := dV) (HasCompactSupport.of_compactSpace _))
      ((hf_smooth.continuous.mul ψM.contMDiff.continuous).integrable_of_hasCompactSupport
        (μ := dV) (HasCompactSupport.of_compactSpace _))
    dsimp only [Pi.mul_apply, Pi.neg_apply] at hsub_int
    have h0 : ∫ x, (ψM x * -laplaceBeltrami (𝓡 2) φ x - f x * ψM x) ∂dV = 0 := by
      rw [hsub_int, h1, sub_self]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h0
    change (-laplaceBeltrami (𝓡 2) φ x - f x) ^ 2 =
      (-laplaceBeltrami (𝓡 2) φ x - f x) * -laplaceBeltrami (𝓡 2) φ x -
        f x * (-laplaceBeltrami (𝓡 2) φ x - f x)
    ring
  have hsq_cont : Continuous (fun x : M ↦ (-laplaceBeltrami (𝓡 2) φ x - f x) ^ 2) :=
    (hΔφ_smooth.continuous.neg.sub hf_smooth.continuous).pow 2
  have hsq_ae : (fun x : M ↦ (-laplaceBeltrami (𝓡 2) φ x - f x) ^ 2) =ᵐ[dV] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hsq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hsq_int
  have hsq_eq : ∀ x : M, (-laplaceBeltrami (𝓡 2) φ x - f x) ^ 2 = 0 :=
    fun x ↦ congrFun ((hsq_cont.ae_eq_iff_eq dV continuous_const).mp hsq_ae) x
  exact ⟨φ, hφ_smooth, fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq_eq x))⟩

/-! ### Stage 3: Conformal flat metric and diffeomorphism to the $2$-torus -/

/-- Every compact, connected, Hausdorff, oriented smooth surface admitting a smooth
nowhere-vanishing tangent vector field is $C^\infty$-diffeomorphic to the Euclidean $2$-torus
$\mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem nonempty_diffeomorph_torus_of_nowhereZero_vectorField
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hO : TauCeti.Orientable (𝓡 2) M)
    (X : ∀ x : M, TangentSpace (𝓡 2) x)
    (hX_smooth : CMDiff ∞ (T% X))
    (hX_ne : ∀ x : M, X x ≠ 0) :
    Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      AddAction.orbitRel.Quotient
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis))
        (EuclideanSpace ℝ (Fin 2))) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨⟨o'⟩⟩ := hO
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2) := cast (by rw [hfin]) o'
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 2) (n := (⊤ : ℕ∞)) (B := M)
    (F := EuclideanSpace ℝ (Fin 2)) (E := fun x : M ↦ TangentSpace (𝓡 2) x)
  have hscal_int :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
          (fun x : M ↦ TangentSpace (𝓡 2) x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
      ∫ x, -(g.scalarCurvature x / 2) ∂riemannianVolume (𝓡 2) M = 0 := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
    have h0 := integral_scalarCurvature_eq_zero_of_nowhereZero_vectorField o X hX_smooth hX_ne
    simp_rw [g.scalarCurvature_def, integral_neg, integral_div, h0, zero_div, neg_zero]
  have hφ_exists :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
      ∃ φ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ ∧
        ∀ x : M, -laplaceBeltrami (𝓡 2) φ x = -(g.scalarCurvature x / 2) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
    exact exists_contMDiff_neg_laplaceBeltrami_eq (fun x ↦ -(g.scalarCurvature x / 2))
      (g.contMDiff_scalarCurvature.div_const 2).neg hscal_int
  obtain ⟨φ, hφ_smooth, hφ_eq⟩ := hφ_exists
  have hexp_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * φ x)) :=
    (Real.contDiff_exp.contMDiff).comp (contMDiff_const.mul hφ_smooth)
  have hexp_pos : ∀ x : M, 0 < Real.exp (2 * φ x) := fun x ↦ Real.exp_pos _
  let g₀ := g.rescale (fun x ↦ Real.exp (2 * φ x)) hexp_smooth hexp_pos
  have hg₀_scal : ∀ x : M, g₀.scalarCurvature x = 0 := fun x ↦ by
    rw [g.scalarCurvature_rescale_eq_iff_of_finrank_eq_two (by simp) hexp_smooth hexp_pos
      (fun _ ↦ rfl) 0 x]
    rw [hφ_eq x]
    ring
  have hg₀_const : g₀.IsConstantCurvatureTensor 0 :=
    (g₀.isConstantCurvatureTensor_iff_scalarCurvature_eq_of_finrank_eq_two (by simp) 0).mpr
      fun x ↦ by simpa using hg₀_scal x
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g₀.toRiemannianMetric⟩
  have hcurv_zero : ∀ x : M,
      (CovariantDerivative.leviCivitaConnection (𝓡 2) M).curvatureTensor x = 0 := by
    intro x
    ext w u v
    have h := (g₀.isConstantCurvatureTensor_iff 0).mp hg₀_const x w u v
    simpa using h
  have hflat : ∀ x : M,
      (CovariantDerivative.leviCivitaConnection (𝓡 2) M).HasSectionalCurvatureAt
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) x 0 :=
    (CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _ _
      hcurv_zero).hasSectionalCurvatureAt
  exact nonempty_diffeomorph_torus_of_flat M o hflat

end Manifold
