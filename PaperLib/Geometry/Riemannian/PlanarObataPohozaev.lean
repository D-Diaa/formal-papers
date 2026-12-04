/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedBallBoundary
public import PaperLib.Geometry.Riemannian.WangConjecture

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Planar Divergence-Free Pohozaev Field and Moderate-Exponent Nonlinear Neumann Uniqueness

Under standard Lean axioms, this module establishes uniqueness of constant solutions to the planar
nonlinear Neumann problem `Δu = 0` in `FlatClosedBall 1` (`B²`), `u > 0`, and
`⟪∇u, ν⟫ + lam * u = u ^ q` on `∂(FlatClosedBall 1)` (`S¹`) across the moderate exponent range
`1 < q ≤ 9` and `0 < lam ≤ 1 / (q - 1)`.

1. **Pointwise divergence-free planar Pohozaev vector field**:
   for any smooth positive solution `v` of `Δv = (d / 2) v⁻¹ ‖∇v‖²` on `FlatClosedBall 1` (`d ≠ 0`),
   the radial Pohozaev vector field
   `W(y) = (v(y)^(-d) ‖∇v(y)‖²) • ∇(‖y‖² / 2) - (2 v(y)^(-d) ⟪∇v(y), ∇(‖y‖² / 2)⟫) • ∇v(y)`
   has identically zero divergence everywhere on `FlatClosedBall 1`, yielding the boundary Pohozaev
   balance `∫_{S¹} v^{-d} ‖∇_{S¹} v‖² = ∫_{S¹} v^{-d} ⟪∇v, ν⟫²`.
2. **Moderate-exponent planar nonlinear Neumann uniqueness (`1 < q ≤ 9`)**:
   combining the completed-square conformal `P`-function divergence identities from
   `PaperLib.Geometry.Riemannian.ConformalPFunction` (`N = 2`, where `4 (d - 2) - 1 =
   (9 - q) / (q - 1) ≥ 0` for `1 < q ≤ 9`) with the planar Pohozaev balance and the radial weight
   `φ(x) = ‖x‖² / 2 + c / 2` (`c = 2 / (lam * (q - 1)) - 1 > 0`) forces `∇v ≡ 0`, and hence `u` is
   constant on `FlatClosedBall 1`.

## Main declarations

* `TauCeti.Manifold.planarPohozaevField`,
  `TauCeti.Manifold.planarPohozaevField_def`,
  `TauCeti.Manifold.planarPohozaevField_apply`
* `TauCeti.Manifold.divergence_planarPohozaevField_eq_zero`,
  `TauCeti.Manifold.integral_boundary_rpow_neg_norm_sq_tangential_eq_normal`
* `TauCeti.Manifold.eq_const_of_isPositiveHarmonicNonlinearNeumann_flatClosedBall_one_of_le_nine`
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Set Topology
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace TauCeti.Manifold

/-! ### Private Smoothness and Continuity Helpers on `FlatClosedBall 1` -/

section PrivateHelpers

private instance instFactFinrankTwoPlanar :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private instance instIsManifoldTopAddOnePlanar :
    IsManifold (𝓡∂ (1 + 1)) (∞ + 1) (FlatClosedBall 1) := by
  simpa using (inferInstance : IsManifold (𝓡∂ (1 + 1)) ∞ (FlatClosedBall 1))

private instance instIsManifoldOnePlanar :
    IsManifold (𝓡∂ (1 + 1)) 1 (FlatClosedBall 1) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsManifoldTwoPlanar :
    IsManifold (𝓡∂ (1 + 1)) 2 (FlatClosedBall 1) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsManifoldBoundaryOnePlanar :
    IsManifold (𝓡 1) 1 ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsManifoldBoundaryTwoPlanar :
    IsManifold (𝓡 1) 2 ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :=
  IsManifold.of_le (n := ∞) (by simp)

private instance instIsContMDiffRiemannianBundleBoundaryOnePlanar :
    IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦ TangentSpace (𝓡 1) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private instance instIsContinuousRiemannianBundlePlanar :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (1 + 1)))
      (fun x : FlatClosedBall 1 ↦ TangentSpace (𝓡∂ (1 + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (1 + 1)) (n := ∞)

private lemma contMDiff_mgradient_planar {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) :
    ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% (mgradient (𝓡∂ (1 + 1)) v)) :=
  contMDiff_mgradient (I := 𝓡∂ (1 + 1)) hv

private lemma contMDiff_norm_sq_mgradient_planar {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) :
    ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞
      (fun y : FlatClosedBall 1 ↦ ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) :=
  contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hv)

private lemma contMDiff_inner_mgradient_planar {v w : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hw : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ w) :
    ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (fun y : FlatClosedBall 1 ↦
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v y) (mgradient (𝓡∂ (1 + 1)) w y)) :=
  contMDiff_inner_mgradient (n := ∞) (by simpa using hv) (by simpa using hw)

private lemma contMDiff_laplaceBeltrami_planar {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) :
    ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡∂ (1 + 1)) v) :=
  contMDiff_laplaceBeltrami (I := 𝓡∂ (1 + 1)) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
    (hv.of_le (by simp))

private lemma continuous_divergence_planar
    {X : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y}
    (hX : ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% X)) :
    Continuous (divergence (𝓡∂ (1 + 1)) X) :=
  (contMDiff_divergence (I := 𝓡∂ (1 + 1)) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
    (by simpa using hX)).continuous

private lemma continuous_boundary_normal_deriv {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) :
    Continuous (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) := by
  have heq : (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) =
      (fun x : FlatClosedBall 1 ↦ inner ℝ (mgradient (𝓡∂ (1 + 1)) v x)
        (mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) x)) ∘ Subtype.val :=
    funext fun y ↦ by
      change inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2) =
        inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1)
          (mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y.1)
      rw [mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal y.2]
  rw [heq]
  exact (contMDiff_inner_mgradient_planar hv
    (contMDiff_flatClosedBallHalfNormSq 1)).continuous.comp continuous_subtype_val

private lemma continuous_boundary_tangential_norm_sq {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) :
    Continuous (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
      ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) :=
  continuous_norm_sq_mgradient ((hv.of_le (by simp)).boundaryRestrict one_ne_zero)

private lemma continuous_boundary_laplaceBeltrami {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) :
    Continuous (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
      laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) :=
  continuous_laplaceBeltrami ((hv.of_le (by simp)).boundaryRestrict (by simp))

private lemma integrable_boundary_planar
    {f : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma opt_boundary_alg
    {q lam d vx vinv vp1 vp2 vpm G N L lhs Hgv Iχ IIg Hmc Hνν Δv nsq : ℝ}
    (hq_ne : q ≠ 0) (hq1 : q - 1 ≠ 0) (hd_ne : d ≠ 0) (hd : d = 2 * q / (q - 1))
    (hopt : lhs = vp1 * (Hgv - (Δv / d) * N))
    (hhm : Hgv = Iχ - IIg + N * Hνν)
    (hχ : Iχ = (q - 1) * lam * G)
    (hII : IIg = G)
    (hmc : Hmc = ((1 : ℕ) : ℝ))
    (hlb : Δv = L + Hνν + Hmc * N)
    (hpde : Δv = (d / 2) * vinv * nsq)
    (hnsq : nsq = G + N ^ 2)
    (hrp1 : vp1 * vinv = vpm) (hrp2 : vp1 * vx = vp2) (hrp3 : vpm * vx = vp1)
    (hN : N = (q - 1) * (lam * vx - 1)) :
    lhs =
      (((q - 1) * lam - 1) + ((q + 1) / 2) * lam) * (vp1 * G) +
        (((q + 1) / 2) * lam - 1) * (vp1 * N ^ 2) -
        ((q + 1) / 2) * (vpm * G) -
        ((q + 1) / 2) * (vpm * N ^ 2) -
        (q - 1) * lam * (vp2 * L) +
        (q - 1) * (vp1 * L) := by
  have hvνν : Hνν = Δv - L - N := by rw [hmc] at hlb; push_cast at hlb; linarith
  rw [hopt, hhm, hχ, hII, hvνν, hpde, hnsq]
  have hc_eq : (1 - 1 / d) * (d / 2) * (q - 1) = (q + 1) / 2 := by
    rw [hd]; field_simp [hq_ne, hq1, hd_ne]; ring
  have hlap : vp1 * ((1 - 1 / d) * (d / 2 * vinv * (G + N ^ 2)) * N) =
      ((q + 1) / 2) * lam * (vp1 * G) + ((q + 1) / 2) * lam * (vp1 * N ^ 2) -
        ((q + 1) / 2) * (vpm * G) - ((q + 1) / 2) * (vpm * N ^ 2) := by
    calc vp1 * ((1 - 1 / d) * (d / 2 * vinv * (G + N ^ 2)) * N)
        = ((1 - 1 / d) * (d / 2)) * (vp1 * vinv) * (G + N ^ 2) *
            ((q - 1) * (lam * vx - 1)) := by rw [hN]; ring
      _ = (((1 - 1 / d) * (d / 2) * (q - 1)) * lam * (vpm * vx) -
            ((1 - 1 / d) * (d / 2) * (q - 1)) * vpm) * (G + N ^ 2) := by
          rw [hrp1]; ring
      _ = _ := by rw [hc_eq, hrp3]; ring
  have hlb_t : vp1 * (N * L) = (q - 1) * lam * (vp2 * L) - (q - 1) * (vp1 * L) := by
    calc vp1 * (N * L) = (q - 1) * lam * ((vp1 * vx) * L) - (q - 1) * (vp1 * L) := by
          rw [hN]; ring
      _ = _ := by rw [hrp2]
  have hsplit : vp1 * ((q - 1) * lam * G - G + N * (d / 2 * vinv * (G + N ^ 2) - L - N) -
        (d / 2 * vinv * (G + N ^ 2) / d) * N) =
      ((q - 1) * lam - 1) * (vp1 * G) - (vp1 * N ^ 2) +
        vp1 * ((1 - 1 / d) * (d / 2 * vinv * (G + N ^ 2)) * N) - vp1 * (N * L) := by
    field_simp [hd_ne]; ring
  rw [hsplit, hlap, hlb_t]; ring

private lemma integral_sum6 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {t1 t2 t3 t4 t5 t6 : α → ℝ}
    (h1 : Integrable t1 μ) (h2 : Integrable t2 μ) (h3 : Integrable t3 μ)
    (h4 : Integrable t4 μ) (h5 : Integrable t5 μ) (h6 : Integrable t6 μ) :
    ∫ y, (t1 y + t2 y - t3 y - t4 y - t5 y + t6 y) ∂μ =
      ∫ y, t1 y ∂μ + ∫ y, t2 y ∂μ - ∫ y, t3 y ∂μ - ∫ y, t4 y ∂μ -
        ∫ y, t5 y ∂μ + ∫ y, t6 y ∂μ := by
  have hs12 : Integrable (fun y ↦ t1 y + t2 y) μ := h1.add h2
  have hs123 : Integrable (fun y ↦ t1 y + t2 y - t3 y) μ := hs12.sub h3
  have hs1234 : Integrable (fun y ↦ t1 y + t2 y - t3 y - t4 y) μ := hs123.sub h4
  have hs12345 : Integrable (fun y ↦ t1 y + t2 y - t3 y - t4 y - t5 y) μ := hs1234.sub h5
  rw [integral_add hs12345 h6, integral_sub hs1234 h5, integral_sub hs123 h4,
    integral_sub hs12 h3, integral_add h1 h2]

private lemma opt_integral_sum_alg
    {q lam d Ilhs I1 I2 I3 I4 I5 I6 Itan Inorm Itan0 Inorm0 Ilb2 Ilb1 : ℝ}
    (hq1 : q - 1 ≠ 0) (hd : d = 2 * q / (q - 1))
    (hsum : Ilhs = I1 + I2 - I3 - I4 - I5 + I6)
    (h1 : I1 = (((q - 1) * lam - 1) + ((q + 1) / 2) * lam) * Itan)
    (h2 : I2 = (((q + 1) / 2) * lam - 1) * Inorm)
    (h3 : I3 = ((q + 1) / 2) * Itan0)
    (h4 : I4 = ((q + 1) / 2) * Inorm0)
    (h5 : I5 = (q - 1) * lam * Ilb2)
    (h6 : I6 = (q - 1) * Ilb1)
    (hibp1 : Ilb2 = -(2 - d) * Itan)
    (hibp2 : Ilb1 = -(1 - d) * Itan0)
    (hpoh : Itan0 = Inorm0) :
    Ilhs = ((lam * (3 * q - 5) - 2) / 2) * Itan + ((lam * (q + 1) - 2) / 2) * Inorm := by
  subst hsum h1 h2 h3 h4 h5 h6 hibp1 hibp2 hpoh
  rw [hd]; field_simp [hq1]; ring

private lemma weight_boundary_alg
    {q d vinv vp1 vp2 G N L lhs Hmc Hνν Δv nsq : ℝ}
    (hq_ne : q ≠ 0) (hq1 : q - 1 ≠ 0) (hd_ne : d ≠ 0) (hd : d = 2 * q / (q - 1))
    (hw : lhs = -(vp2 * (Hνν - (Δv / d) * 1)))
    (hmc : Hmc = ((1 : ℕ) : ℝ))
    (hlb : Δv = L + Hνν + Hmc * N)
    (hpde : Δv = (d / 2) * vinv * nsq)
    (hnsq : nsq = G + N ^ 2)
    (hrp : vp2 * vinv = vp1) :
    lhs =
      -((q + 1) / (2 * (q - 1))) * (vp1 * G) -
        ((q + 1) / (2 * (q - 1))) * (vp1 * N ^ 2) +
        (vp2 * L) + (vp2 * N) := by
  have hvνν : Hνν = Δv - L - N := by rw [hmc] at hlb; push_cast at hlb; linarith
  subst hw hvνν hpde hnsq
  have hc_d : (1 - 1 / d) * (d / 2) = (q + 1) / (2 * (q - 1)) := by
    rw [hd]; field_simp [hq_ne, hq1, hd_ne]; ring
  calc -(vp2 * (d / 2 * vinv * (G + N ^ 2) - L - N - (d / 2 * vinv * (G + N ^ 2) / d) * 1))
      = -((1 - 1 / d) * (d / 2)) * (vp2 * vinv) * (G + N ^ 2) + (vp2 * L) + (vp2 * N) := by
          field_simp [hd_ne]; ring
    _ = _ := by rw [hc_d, hrp]; ring

private lemma integral_sum4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u1 u2 u3 u4 : α → ℝ}
    (h1 : Integrable u1 μ) (h2 : Integrable u2 μ)
    (h3 : Integrable u3 μ) (h4 : Integrable u4 μ) :
    ∫ y, (u1 y - u2 y + u3 y + u4 y) ∂μ =
      ∫ y, u1 y ∂μ - ∫ y, u2 y ∂μ + ∫ y, u3 y ∂μ + ∫ y, u4 y ∂μ := by
  have hu12 : Integrable (fun y ↦ u1 y - u2 y) μ := h1.sub h2
  have hu123 : Integrable (fun y ↦ u1 y - u2 y + u3 y) μ := hu12.add h3
  rw [integral_add hu123 h4, integral_add hu12 h3, integral_sub h1 h2]

private lemma weight_integral_sum_alg
    {q Ilhs I1 I2 I3 I4 Itan Inorm Igrad : ℝ} (hq1 : q - 1 ≠ 0)
    (hsum : Ilhs = I1 - I2 + I3 + I4)
    (h1 : I1 = -((q + 1) / (2 * (q - 1))) * Itan)
    (h2 : I2 = ((q + 1) / (2 * (q - 1))) * Inorm)
    (h3 : I3 = (2 / (q - 1)) * Itan)
    (h4 : I4 = ((q - 2) / (q - 1)) * Igrad) :
    Ilhs =
      ((3 - q) / (2 * (q - 1))) * Itan - ((q + 1) / (2 * (q - 1))) * Inorm +
        ((q - 2) / (q - 1)) * Igrad := by
  subst hsum h1 h2 h3 h4
  field_simp [hq1]; ring

private lemma weighted_opt_integral_alg {q lam c Itan Inorm Isub Igrad : ℝ}
    (hq1 : q - 1 ≠ 0) (hlam : lam ≠ 0) (hc : c = 2 / (lam * (q - 1)) - 1)
    (hnorm : Inorm = Isub + Igrad) :
    ((1 + c) / 2) *
          (((lam * (3 * q - 5) - 2) / 2) * Itan + ((lam * (q + 1) - 2) / 2) * Inorm) +
        (((3 - q) / (2 * (q - 1))) * Itan - ((q + 1) / (2 * (q - 1))) * Inorm +
          ((q - 2) / (q - 1)) * Igrad) +
        (1 / (q - 1)) * Igrad =
      -Isub + (1 - 1 / (lam * (q - 1))) * Itan -
        ((1 - lam * (q - 1)) / (lam * (q - 1))) * Inorm := by
  have hgrad : Igrad = Inorm - Isub := by linarith
  rw [hc, hgrad]
  field_simp [hq1, hlam]
  ring

private lemma nonpos_of_nonneg_nonpos_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c) :
    -a + b - c ≤ 0 := by
  linarith

end PrivateHelpers

/-! ### 1. Pointwise Divergence-Free Planar Pohozaev Vector Field -/

section PlanarPohozaev

/-- The planar Pohozaev vector field on `FlatClosedBall 1` at exponent `-d`:
`W(y) = (v(y)^(-d) ‖∇v(y)‖²) • ∇(‖y‖² / 2) - (2 v(y)^(-d) ⟪∇v(y), ∇(‖y‖² / 2)⟫) • ∇v(y)`. -/
def planarPohozaevField (d : ℝ) (v : FlatClosedBall 1 → ℝ) (y : FlatClosedBall 1) :
    TangentSpace (𝓡∂ (1 + 1)) y :=
  (v y ^ (-d) * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) •
      mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y -
    (2 * v y ^ (-d) *
        inner ℝ (mgradient (𝓡∂ (1 + 1)) v y)
          (mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y)) •
      mgradient (𝓡∂ (1 + 1)) v y

theorem planarPohozaevField_def (d : ℝ) (v : FlatClosedBall 1 → ℝ) :
    planarPohozaevField d v = fun y ↦
      (v y ^ (-d) * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) •
          mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y -
        (2 * v y ^ (-d) *
            inner ℝ (mgradient (𝓡∂ (1 + 1)) v y)
              (mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y)) •
          mgradient (𝓡∂ (1 + 1)) v y := by
  ext y; rw [planarPohozaevField]

@[simp, grind =]
theorem planarPohozaevField_apply (d : ℝ) (v : FlatClosedBall 1 → ℝ) (y : FlatClosedBall 1) :
    planarPohozaevField d v y =
      (v y ^ (-d) * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) •
          mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y -
        (2 * v y ^ (-d) *
            inner ℝ (mgradient (𝓡∂ (1 + 1)) v y)
              (mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y)) •
          mgradient (𝓡∂ (1 + 1)) v y := by
  rw [planarPohozaevField]

private lemma contMDiff_planarPohozaevField (d : ℝ) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) :
    ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% (planarPohozaevField d v)) := by
  have hh := contMDiff_flatClosedBallHalfNormSq 1
  have hGv := contMDiff_mgradient_planar hv
  have hGh := contMDiff_mgradient_planar hh
  have hf₁ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞
      (fun y : FlatClosedBall 1 ↦ v y ^ (-d) * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (-d)).mul
      (contMDiff_norm_sq_mgradient_planar hv)
  have hf₂ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (fun y : FlatClosedBall 1 ↦
      2 * v y ^ (-d) *
        inner ℝ (mgradient (𝓡∂ (1 + 1)) v y)
          (mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1) y)) :=
    (contMDiff_const.mul (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (-d))).mul
      (contMDiff_inner_mgradient_planar hv hh)
  exact (hf₁.smul_section hGh).sub_section (hf₂.smul_section hGv)

/-- **Pointwise divergence-free identity for `planarPohozaevField`**: on `FlatClosedBall 1`, if
`v > 0` is smooth and solves `Δv = (d / 2) v⁻¹ ‖∇v‖²`, then `div (planarPohozaevField d v) = 0`
everywhere. -/
theorem divergence_planarPohozaevField_eq_zero {d : ℝ} {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (x : FlatClosedBall 1) :
    divergence (𝓡∂ (1 + 1)) (planarPohozaevField d v) x = 0 := by
  let h := flatClosedBallHalfNormSq 1
  have hh : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ h := contMDiff_flatClosedBallHalfNormSq 1
  have hGv := contMDiff_mgradient_planar hv
  have hGh := contMDiff_mgradient_planar hh
  let f₁ : FlatClosedBall 1 → ℝ := fun y ↦ v y ^ (-d) * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2
  let ψ : FlatClosedBall 1 → ℝ := fun y ↦
    inner ℝ (mgradient (𝓡∂ (1 + 1)) v y) (mgradient (𝓡∂ (1 + 1)) h y)
  let g₂ : FlatClosedBall 1 → ℝ := fun y ↦ -(2 * v y ^ (-d) * ψ y)
  have hrp : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (fun y ↦ v y ^ (-d)) :=
    hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (-d)
  have hnsq : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) :=
    contMDiff_norm_sq_mgradient_planar hv
  have hψ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ ψ := contMDiff_inner_mgradient_planar hv hh
  have hf₁ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ f₁ := hrp.mul hnsq
  have hg₂ : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ g₂ := ((contMDiff_const.mul hrp).mul hψ).neg
  let X₁ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y := f₁ • mgradient (𝓡∂ (1 + 1)) h
  let X₂ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y := g₂ • mgradient (𝓡∂ (1 + 1)) v
  have hX₁ := hf₁.smul_section hGh
  have hX₂ := hg₂.smul_section hGv
  have hW_eq : planarPohozaevField d v = X₁ + X₂ := by
    ext y
    change planarPohozaevField d v y =
      f₁ y • mgradient (𝓡∂ (1 + 1)) h y + g₂ y • mgradient (𝓡∂ (1 + 1)) v y
    rw [planarPohozaevField_apply, sub_eq_add_neg, ← neg_smul]
  have hdiv₁ : divergence (𝓡∂ (1 + 1)) X₁ x =
      f₁ x * laplaceBeltrami (𝓡∂ (1 + 1)) h x +
        mvfderiv (𝓡∂ (1 + 1)) f₁ x (mgradient (𝓡∂ (1 + 1)) h x) := by
    rw [divergence_smul_function (𝓡∂ (1 + 1)) f₁ (mgradient (𝓡∂ (1 + 1)) h) x
      ((hf₁ x).mdifferentiableAt (by simp)) ((hGh x).mdifferentiableAt (by simp)),
      ← laplaceBeltrami_def]
  have hdiv₂ : divergence (𝓡∂ (1 + 1)) X₂ x =
      g₂ x * laplaceBeltrami (𝓡∂ (1 + 1)) v x +
        mvfderiv (𝓡∂ (1 + 1)) g₂ x (mgradient (𝓡∂ (1 + 1)) v x) := by
    rw [divergence_smul_function (𝓡∂ (1 + 1)) g₂ (mgradient (𝓡∂ (1 + 1)) v) x
      ((hg₂ x).mdifferentiableAt (by simp)) ((hGv x).mdifferentiableAt (by simp)),
      ← laplaceBeltrami_def]
  have hm_rp : mgradient (𝓡∂ (1 + 1)) (fun y ↦ v y ^ (-d)) x =
      (-d * v x ^ (-d - 1)) • mgradient (𝓡∂ (1 + 1)) v x :=
    mgradient_rpow_const ((hv x).mdifferentiableAt (by simp)) (hv_pos x).ne' (-d)
  have hm_nsq : mgradient (𝓡∂ (1 + 1)) (fun y ↦ ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) x =
      (2 : ℝ) • leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) v) x
        (mgradient (𝓡∂ (1 + 1)) v x) := by
    rw [leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq
      ((hv.of_le (by simp)).contMDiffAt), smul_smul]; norm_num
  have hmv₁ : mvfderiv (𝓡∂ (1 + 1)) f₁ x (mgradient (𝓡∂ (1 + 1)) h x) =
      -d * v x ^ (-d - 1) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 * ψ x +
        2 * v x ^ (-d) *
          hessian (𝓡∂ (1 + 1)) v x (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) h x) := by
    rw [← inner_mgradient, show f₁ = (fun y ↦ v y ^ (-d)) *
        (fun y ↦ ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) from rfl,
      mgradient_mul (fun y ↦ (hrp y).mdifferentiableAt (by simp))
        (fun y ↦ (hnsq y).mdifferentiableAt (by simp))]
    dsimp only
    rw [hm_rp, hm_nsq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, ← hessian_def]
    dsimp only [ψ]; ring
  have hmv_ψ : mvfderiv (𝓡∂ (1 + 1)) ψ x (mgradient (𝓡∂ (1 + 1)) v x) =
      hessian (𝓡∂ (1 + 1)) v x (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) h x) +
        ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by
    have hmet := (isMetricCompatible_leviCivitaConnection (𝓡∂ (1 + 1))).mvfderiv_inner_eq (x := x)
      (mgradient (𝓡∂ (1 + 1)) v) ((hGv x).mdifferentiableAt (by simp))
      ((hGh x).mdifferentiableAt (by simp))
    dsimp only at hmet
    change mvfderiv (𝓡∂ (1 + 1))
      (fun y ↦ inner ℝ (mgradient (𝓡∂ (1 + 1)) v y) (mgradient (𝓡∂ (1 + 1)) h y)) x
      (mgradient (𝓡∂ (1 + 1)) v x) = _
    rw [hmet, ← hessian_def, real_inner_comm _ (mgradient (𝓡∂ (1 + 1)) v x), ← hessian_def,
      hessian_flatClosedBallHalfNormSq_eq_inner 1 x
        (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) v x),
      real_inner_self_eq_norm_sq]
  have hmv₂ : mvfderiv (𝓡∂ (1 + 1)) g₂ x (mgradient (𝓡∂ (1 + 1)) v x) =
      2 * d * v x ^ (-d - 1) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 * ψ x -
        2 * v x ^ (-d) *
          (hessian (𝓡∂ (1 + 1)) v x (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) h x) +
            ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) := by
    rw [show g₂ = (-2 : ℝ) • (fun y ↦ v y ^ (-d) * ψ y) by
        ext y; simp [g₂, mul_assoc],
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul, ← inner_mgradient,
      show (fun y ↦ v y ^ (-d) * ψ y) = (fun y ↦ v y ^ (-d)) * ψ from rfl,
      mgradient_mul (fun y ↦ (hrp y).mdifferentiableAt (by simp))
        (fun y ↦ (hψ y).mdifferentiableAt (by simp))]
    dsimp only
    rw [hm_rp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, inner_mgradient, hmv_ψ]
    ring
  have hrp_inv : v x ^ (-d) * (v x)⁻¹ = v x ^ (-d - 1) := by
    rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1
  have hΔh : laplaceBeltrami (𝓡∂ (1 + 1)) h x = 2 :=
    (laplaceBeltrami_flatClosedBallHalfNormSq 1 x).trans (by norm_num)
  rw [hW_eq, divergence_add (𝓡∂ (1 + 1)) X₁ X₂ x
      ((hX₁ x).mdifferentiableAt (by simp)) ((hX₂ x).mdifferentiableAt (by simp)),
    hdiv₁, hdiv₂, hmv₁, hmv₂, hΔh, hpde x]
  dsimp only [f₁, g₂]
  rw [show -(2 * v x ^ (-d) * ψ x) * (d / 2 * (v x)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) =
      -d * (v x ^ (-d) * (v x)⁻¹) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 * ψ x by ring, hrp_inv]
  ring

/-- **Planar Pohozaev boundary balance**: on `FlatClosedBall 1`, any smooth positive solution of
`Δv = (d / 2) v⁻¹ ‖∇v‖²` satisfies
`∫_{∂B} v^{-d} ‖∇_{∂B} v‖² = ∫_{∂B} v^{-d} ⟪∇v, ν⟫²`. -/
theorem integral_boundary_rpow_neg_norm_sq_tangential_eq_normal {d : ℝ}
    {v : FlatClosedBall 1 → ℝ} (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) :
    ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
        v y.1 ^ (-d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) =
      ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
        v y.1 ^ (-d) * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) := by
  have hdiv := integral_divergence_eq_integral_boundary_inner
    ((contMDiff_planarPohozaevField d hv hv_pos).of_le (by simp))
  simp only [divergence_planarPohozaevField_eq_zero hv hv_pos hpde, integral_zero] at hdiv
  have hpt (y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :
      inner ℝ (planarPohozaevField d v y.1) (unitOutwardNormal y.2) =
        v y.1 ^ (-d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2 -
          v y.1 ^ (-d) * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2 := by
    rw [planarPohozaevField_apply, mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal y.2,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_unitOutwardNormal y.2, one_pow,
      norm_sq_mgradient_boundary_eq y ((hv y.1).mdifferentiableAt (by simp))]
    ring
  have hc_rp : Continuous (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦ v y.1 ^ (-d)) :=
    ((hv.rpow_const_of_ne (fun x ↦ (hv_pos x).ne') (-d)).continuous).comp continuous_subtype_val
  have hint_tan : Integrable (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
      v y.1 ^ (-d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2)
      (TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :=
    (hc_rp.mul (continuous_boundary_tangential_norm_sq hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_norm : Integrable (fun y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
      v y.1 ^ (-d) * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2)
      (TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :=
    (hc_rp.mul ((continuous_boundary_normal_deriv hv).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hint_tan hint_norm] at hdiv
  linarith

end PlanarPohozaev

/-! ### 2. Moderate-Exponent (`1 < q ≤ 9`) Planar Nonlinear Neumann Uniqueness -/

section ModerateExponentUniqueness

private def optPField (d : ℝ) (v : FlatClosedBall 1 → ℝ) (y : FlatClosedBall 1) :
    TangentSpace (𝓡∂ (1 + 1)) y :=
  v y ^ (1 - d) •
    (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) v) y
        (mgradient (𝓡∂ (1 + 1)) v y) -
      (laplaceBeltrami (𝓡∂ (1 + 1)) v y / d) • mgradient (𝓡∂ (1 + 1)) v y)

private def subPField (d : ℝ) (v : FlatClosedBall 1 → ℝ) (y : FlatClosedBall 1) :
    TangentSpace (𝓡∂ (1 + 1)) y :=
  v y ^ (1 - d) •
    (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) v) y
        (mgradient (𝓡∂ (1 + 1)) v y) -
      (((d - 2) / d) * laplaceBeltrami (𝓡∂ (1 + 1)) v y) • mgradient (𝓡∂ (1 + 1)) v y)

private lemma contMDiff_optPField (d : ℝ) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) :
    ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% (optPField d v)) := by
  have hΔ := contMDiff_laplaceBeltrami_planar hv
  have hGv := contMDiff_mgradient_planar hv
  have hLC := (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1)).contMDiff_apply hGv hGv
  exact (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section
    (hLC.sub_section ((hΔ.div_const d).smul_section hGv))

private lemma contMDiff_subPField (d : ℝ) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) :
    ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% (subPField d v)) := by
  have hΔ := contMDiff_laplaceBeltrami_planar hv
  have hGv := contMDiff_mgradient_planar hv
  have hLC := (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1)).contMDiff_apply hGv hGv
  exact (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section
    (hLC.sub_section ((contMDiff_const.mul hΔ).smul_section hGv))

private lemma divergence_optPField_nonneg_and_eq_zero {d : ℝ} (hd : 2 < d)
    {v : FlatClosedBall 1 → ℝ} (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (x : FlatClosedBall 1) :
    0 ≤ divergence (𝓡∂ (1 + 1)) (optPField d v) x ∧
      (divergence (𝓡∂ (1 + 1)) (optPField d v) x = 0 → mgradient (𝓡∂ (1 + 1)) v x = 0) := by
  have hd_pos : 0 < d := by linarith
  have hdiv := divergence_rpow_one_sub_leviCivita_mgradient_of_pFunctionPDE (I := 𝓡∂ (1 + 1))
    hv hv_pos hd_pos.ne' hpde x
  change divergence (𝓡∂ (1 + 1)) (optPField d v) x = _ at hdiv
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ) = 2 := by simp
  rw [hfin] at hdiv
  have hric : 0 ≤ (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1)).ricciTensor x
      (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) v x) :=
    (hasNonnegRicci_iff (𝓡∂ (1 + 1)) (FlatClosedBall 1)).mp (hasNonnegRicci_flatClosedBall 1) x _
  have hth := tracelessHessianSqNorm_nonneg (𝓡∂ (1 + 1)) v x
  have hcoeff_pos : 0 < (1 : ℝ) / 2 - 1 / d := by
    rw [sub_pos, one_div_lt_one_div hd_pos zero_lt_two]; exact hd
  have hrp_pos : 0 < v x ^ (1 - d) := Real.rpow_pos_of_pos (hv_pos x) _
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [hdiv]
    exact mul_nonneg hrp_pos.le
      (add_nonneg (add_nonneg hth (mul_nonneg hcoeff_pos.le (sq_nonneg _))) hric)
  · rw [hdiv, mul_eq_zero] at h0
    have hsum0 := h0.resolve_left hrp_pos.ne'
    have hlap_sq0 : ((1 : ℝ) / 2 - 1 / d) * laplaceBeltrami (𝓡∂ (1 + 1)) v x ^ 2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg hcoeff_pos.le (sq_nonneg _))
    have hlap0 : laplaceBeltrami (𝓡∂ (1 + 1)) v x = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hlap_sq0).resolve_left hcoeff_pos.ne')
    rw [hpde x] at hlap0
    have hnsq0 : ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 = 0 := by
      have hpos_pref : 0 < (d / 2) * (v x)⁻¹ := mul_pos (by linarith) (inv_pos.mpr (hv_pos x))
      exact (mul_eq_zero.mp hlap0).resolve_left hpos_pref.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq0)

private lemma divergence_subPField_nonneg {q d : ℝ} (hq1 : 1 < q) (hq9 : q ≤ 9)
    (hd : d = 2 * q / (q - 1)) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (x : FlatClosedBall 1) :
    0 ≤ divergence (𝓡∂ (1 + 1)) (subPField d v) x := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hq_pos : 0 < q := by linarith
  have hd_pos : 0 < d := by rw [hd]; positivity
  have hN : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) := by simp
  have hdiv := divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_eq (I := 𝓡∂ (1 + 1))
    hv hv_pos hN hd_pos.ne' hpde x
  change divergence (𝓡∂ (1 + 1)) (subPField d v) x = _ at hdiv
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ) = 2 := by simp
  rw [hfin] at hdiv
  have hric : 0 ≤ (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1)).ricciTensor x
      (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) v x) :=
    (hasNonnegRicci_iff (𝓡∂ (1 + 1)) (FlatClosedBall 1)).mp (hasNonnegRicci_flatClosedBall 1) x _
  have hT := BilinForm.hilbertSchmidtNormSq_nonneg
    (conformalPFunctionCompletedTensor (𝓡∂ (1 + 1)) (((3 - d) / 2) * (v x)⁻¹) v x)
  have hnum : 0 ≤ 2 * (2 : ℝ) * (d - 2) + ((2 : ℝ) - 3) * (2 * (2 : ℝ) - 3) := by
    have hval : 2 * (2 : ℝ) * (d - 2) + ((2 : ℝ) - 3) * (2 * (2 : ℝ) - 3) =
        (9 - q) / (q - 1) := by
      rw [hd]; field_simp [hq1_pos.ne']; ring
    rw [hval]
    exact div_nonneg (by linarith) hq1_pos.le
  rw [hdiv]
  refine mul_nonneg (Real.rpow_nonneg (hv_pos x).le _) (add_nonneg (add_nonneg hT ?_) hric)
  exact mul_nonneg (div_nonneg hnum (by positivity)) (sq_nonneg _)

private lemma inner_optPField_unitOutwardNormal_eq {q lam d : ℝ} (hq1 : 1 < q)
    (hd : d = 2 * q / (q - 1)) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (hbd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v x) (unitOutwardNormal hx) = (q - 1) * (lam * v x - 1))
    (y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))) :
    inner ℝ (optPField d v y.1) (unitOutwardNormal y.2) =
      (((q - 1) * lam - 1) + ((q + 1) / 2) * lam) *
          (v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) +
        (((q + 1) / 2) * lam - 1) *
          (v y.1 ^ (1 - d) *
            (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2) -
        ((q + 1) / 2) *
          (v y.1 ^ (-d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) -
        ((q + 1) / 2) *
          (v y.1 ^ (-d) *
            (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2) -
        (q - 1) * lam *
          (v y.1 ^ (2 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) +
        (q - 1) *
          (v y.1 ^ (1 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hq_pos : 0 < q := by linarith
  have hd_pos : 0 < d := by rw [hd]; positivity
  let BM := ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))
  have hfB_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (boundaryRestrict v) :=
    hv.boundaryRestrict (by simp)
  let χ : BM → ℝ := fun z ↦ inner ℝ (mgradient (𝓡∂ (1 + 1)) v z.1) (unitOutwardNormal z.2)
  have hχ_eq : χ = (fun t : ℝ ↦ (q - 1) * (lam * t - 1)) ∘ boundaryRestrict v :=
    funext fun z ↦ hbd z.1 z.2
  have hgrad_χ : mgradient (𝓡 1) χ y =
      ((q - 1) * lam) • mgradient (𝓡 1) (boundaryRestrict v) y := by
    have hhd : HasDerivAt (fun t : ℝ ↦ (q - 1) * (lam * t - 1)) ((q - 1) * lam)
        (boundaryRestrict v y) := by
      simpa [mul_assoc] using
        (((hasDerivAt_id (boundaryRestrict v y)).const_mul lam).sub_const 1).const_mul (q - 1)
    rw [hχ_eq]
    exact mgradient_comp_hasDerivAt hhd ((hfB_cd y).mdifferentiableAt (by simp))
  have hv2 : ContMDiffAt (𝓡∂ (1 + 1)) 𝓘(ℝ) 2 v y.1 := (hv.of_le (by simp)).contMDiffAt
  have hhm := hessian_mgradient_unitOutwardNormal_eq y hv2
  have hlb := laplaceBeltrami_boundary_eq y hv2
  have hII :
      boundarySecondFundamentalForm y.2
        (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y (mgradient (𝓡 1) (boundaryRestrict v) y))
        (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) boundaryInclusion y (mgradient (𝓡 1) (boundaryRestrict v) y)) =
      ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2 :=
    (boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion y _ _).trans
      (real_inner_self_eq_norm_sq _)
  have hrp1 : v y.1 ^ (1 - d) * (v y.1)⁻¹ = v y.1 ^ (-d) := by
    rw [← Real.rpow_neg_one (v y.1), ← Real.rpow_add (hv_pos y.1)]; congr 1; ring
  have hrp2 : v y.1 ^ (1 - d) * v y.1 = v y.1 ^ (2 - d) := by
    rw [← Real.rpow_add_one (hv_pos y.1).ne' (1 - d)]; congr 1; ring
  have hrp3 : v y.1 ^ (-d) * v y.1 = v y.1 ^ (1 - d) := by
    rw [← Real.rpow_add_one (hv_pos y.1).ne' (-d)]; congr 1; ring
  have hinner_χ :
      inner ℝ (mgradient (𝓡 1) (boundaryRestrict v) y)
        (mgradient (𝓡 1)
          (fun z : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ↦
            inner ℝ (mgradient (𝓡∂ (1 + 1)) v z.1) (unitOutwardNormal z.2)) y) =
        (q - 1) * lam * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2 := by
    rw [hgrad_χ, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnsq' := norm_sq_mgradient_boundary_eq y ((hv y.1).mdifferentiableAt (by simp))
  have hopt_in : inner ℝ (optPField d v y.1) (unitOutwardNormal y.2) =
      v y.1 ^ (1 - d) *
        (hessian (𝓡∂ (1 + 1)) v y.1 (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2) -
          (laplaceBeltrami (𝓡∂ (1 + 1)) v y.1 / d) *
            inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) := by
    rw [optPField, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      ← hessian_def (I := 𝓡∂ (1 + 1))]
  exact opt_boundary_alg hq_pos.ne' hq1_pos.ne' hd_pos.ne' hd hopt_in hhm hinner_χ hII
    (boundaryMeanCurvature_flatClosedBall y.2) hlb (hpde y.1) hnsq' hrp1 hrp2 hrp3 (hbd y.1 y.2)

private lemma integral_optPField_eq_boundary_planar {q lam d : ℝ} (hq1 : 1 < q)
    (hd : d = 2 * q / (q - 1)) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (hbd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v x) (unitOutwardNormal hx) = (q - 1) * (lam * v x - 1)) :
    ∫ x : FlatClosedBall 1, divergence (𝓡∂ (1 + 1)) (optPField d v) x
        ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) =
      ((lam * (3 * q - 5) - 2) / 2) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) +
        ((lam * (q + 1) - 2) / 2) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) *
              (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  let BM := ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))
  let σ := TauCeti.riemannianVolume (𝓡 1) BM
  have hfB_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (boundaryRestrict v) :=
    hv.boundaryRestrict (by simp)
  have hfB_pos : ∀ y : BM, 0 < boundaryRestrict v y := fun y ↦ hv_pos y.1
  have hdiv := integral_divergence_eq_integral_boundary_inner
    ((contMDiff_optPField d hv hv_pos).of_le (by simp))
  have hpt := inner_optPField_unitOutwardNormal_eq hq1 hd hv hv_pos hpde hbd
  have hc_v (p : ℝ) : Continuous (fun y : BM ↦ v y.1 ^ p) :=
    ((hv.rpow_const_of_ne (fun x ↦ (hv_pos x).ne') p).continuous).comp continuous_subtype_val
  have hc_gtan : Continuous (fun y : BM ↦ ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) :=
    continuous_boundary_tangential_norm_sq hv
  have hc_χ : Continuous (fun y : BM ↦
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) :=
    continuous_boundary_normal_deriv hv
  have hc_lb : Continuous (fun y : BM ↦ laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) :=
    continuous_boundary_laplaceBeltrami hv
  have hint_tan (p : ℝ) : Integrable (fun y : BM ↦
      v y.1 ^ p * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) σ :=
    integrable_boundary_planar ((hc_v p).mul hc_gtan)
  have hint_χ (p : ℝ) : Integrable (fun y : BM ↦
      v y.1 ^ p * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2) σ :=
    integrable_boundary_planar ((hc_v p).mul (hc_χ.pow 2))
  have hint_lb (p : ℝ) : Integrable (fun y : BM ↦
      v y.1 ^ p * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) σ :=
    integrable_boundary_planar ((hc_v p).mul hc_lb)
  have hibp₁ :
      ∫ y : BM, v y.1 ^ (2 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y ∂σ =
        -(2 - d) *
          ∫ y : BM, v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2 ∂σ := by
    have h0 := integral_boundary_rpow_mul_laplaceBeltrami (hfB_cd.of_le (by simp)) hfB_pos (2 - d)
    rw [show (2 - d) - 1 = 1 - d by ring] at h0
    exact h0
  have hibp₂ :
      ∫ y : BM, v y.1 ^ (1 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y ∂σ =
        -(1 - d) *
          ∫ y : BM, v y.1 ^ (-d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2 ∂σ := by
    have h0 := integral_boundary_rpow_mul_laplaceBeltrami (hfB_cd.of_le (by simp)) hfB_pos (1 - d)
    rw [show (1 - d) - 1 = -d by ring] at h0
    exact h0
  have hpoh := integral_boundary_rpow_neg_norm_sq_tangential_eq_normal hv hv_pos hpde
  have hsum := (hdiv.trans (integral_congr_ae (Eventually.of_forall hpt))).trans
    (integral_sum6 ((hint_tan (1 - d)).const_mul _) ((hint_χ (1 - d)).const_mul _)
      ((hint_tan (-d)).const_mul _) ((hint_χ (-d)).const_mul _)
      ((hint_lb (2 - d)).const_mul _) ((hint_lb (1 - d)).const_mul _))
  exact opt_integral_sum_alg hq1_pos.ne' hd hsum
    (integral_const_mul _ _) (integral_const_mul _ _) (integral_const_mul _ _)
    (integral_const_mul _ _) (integral_const_mul _ _) (integral_const_mul _ _)
    hibp₁ hibp₂ hpoh

private lemma integral_boundary_normal_sq_eq_subPField_add_grad {d : ℝ} (hd : d ≠ 0)
    {v : FlatClosedBall 1 → ℝ} (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) :
    ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
        v y.1 ^ (1 - d) * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) =
      ∫ x : FlatClosedBall 1,
          ((1 : ℝ) / 2 - flatClosedBallHalfNormSq 1 x) * divergence (𝓡∂ (1 + 1)) (subPField d v) x
          ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) +
        ∫ x : FlatClosedBall 1, v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) := by
  let h := flatClosedBallHalfNormSq 1
  let w₀ : FlatClosedBall 1 → ℝ := fun x ↦ (1 : ℝ) / 2 - h x
  have hw₀_eq : w₀ = (fun _ : FlatClosedBall 1 ↦ (1 : ℝ) / 2) + (-1 : ℝ) • h := by
    ext x; simp [w₀, sub_eq_add_neg]
  have hw₀_cc : IsClosedConformalGradient (𝓡∂ (1 + 1)) w₀ :=
    (isClosedConformalGradient_const (𝓡∂ (1 + 1)) ((1 : ℝ) / 2)).sub
      (isClosedConformalGradient_flatClosedBallHalfNormSq 1)
  have hN : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) := by simp
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ) = 2 := by simp
  have hΔw₀ (x : FlatClosedBall 1) : laplaceBeltrami (𝓡∂ (1 + 1)) w₀ x = -2 := by
    have hnh2 : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) 2 ((-1 : ℝ) • h) :=
      (contDiff_const_smul (-1 : ℝ)).contMDiff.comp
        ((contMDiff_flatClosedBallHalfNormSq 1).of_le (by simp))
    rw [hw₀_eq, laplaceBeltrami_add (𝓡∂ (1 + 1)) contMDiff_const hnh2 x,
      laplaceBeltrami_smul (𝓡∂ (1 + 1)) (-1 : ℝ)
        ((contMDiff_flatClosedBallHalfNormSq 1).of_le (by simp)) x,
      laplaceBeltrami_flatClosedBallHalfNormSq 1 x]
    have hc0 : laplaceBeltrami (𝓡∂ (1 + 1)) (fun _ : FlatClosedBall 1 ↦ (1 : ℝ) / 2) x = 0 := by
      rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (1 + 1)) _ x (stdOrthonormalBasis ℝ _)]; simp
    rw [hc0]; norm_num
  have hw₀_bd {x : FlatClosedBall 1} (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :
      w₀ x = 0 := by
    simp [w₀, h, flatClosedBallHalfNormSq_apply, (mem_boundary_flatClosedBall_iff 1 x).mp hx]
  have hgw₀_bd {x : FlatClosedBall 1} (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :
      mgradient (𝓡∂ (1 + 1)) w₀ x = -unitOutwardNormal hx := by
    have hnh1 : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) 1 ((-1 : ℝ) • h) :=
      (contDiff_const_smul (-1 : ℝ)).contMDiff.comp
        ((contMDiff_flatClosedBallHalfNormSq 1).of_le (by simp))
    have hgrad_sub : mgradient (𝓡∂ (1 + 1)) w₀ x =
        mgradient (𝓡∂ (1 + 1)) (fun _ : FlatClosedBall 1 ↦ (1 : ℝ) / 2) x +
          (-1 : ℝ) • mgradient (𝓡∂ (1 + 1)) h x := by
      rw [hw₀_eq, mgradient_add (fun _ ↦ mdifferentiableAt_const)
        (fun z ↦ (hnh1 z).mdifferentiableAt one_ne_zero),
        Pi.add_apply, mgradient_smul, Pi.smul_apply]
    have hg0 : mgradient (𝓡∂ (1 + 1)) (fun _ : FlatClosedBall 1 ↦ (1 : ℝ) / 2) x = 0 :=
      ext_inner_right ℝ fun u ↦ by rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
    rw [hgrad_sub, hg0, zero_add, neg_one_smul,
      mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hx]
  let Y₁ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y := fun y ↦
    (v y ^ (1 - d) * inner ℝ (mgradient (𝓡∂ (1 + 1)) v y) (mgradient (𝓡∂ (1 + 1)) w₀ y)) •
      mgradient (𝓡∂ (1 + 1)) v y
  let Y₂ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y := fun y ↦ w₀ y • subPField d v y
  have hY₁_cd : ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% Y₁) :=
    ((hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).mul
      (contMDiff_inner_mgradient_planar hv hw₀_cc.contMDiff)).smul_section
      (contMDiff_mgradient_planar hv)
  have hY₂_cd : ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% Y₂) :=
    hw₀_cc.contMDiff.smul_section (contMDiff_subPField d hv hv_pos)
  have hpt (x : FlatClosedBall 1) :
      -divergence (𝓡∂ (1 + 1)) Y₁ x =
        w₀ x * divergence (𝓡∂ (1 + 1)) (subPField d v) x - divergence (𝓡∂ (1 + 1)) Y₂ x +
          v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by
    have hid := neg_divergence_rpow_one_sub_inner_mgradient_smul_eq (I := 𝓡∂ (1 + 1))
      hw₀_cc hv hv_pos hN hd hpde x
    have hY₂_eq : (fun y : FlatClosedBall 1 ↦ (w₀ y * v y ^ (1 - d)) •
        (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) v) y
            (mgradient (𝓡∂ (1 + 1)) v y) -
          (((d - 2) / d) * laplaceBeltrami (𝓡∂ (1 + 1)) v y) • mgradient (𝓡∂ (1 + 1)) v y)) =
        Y₂ :=
      funext fun y ↦ by dsimp only [Y₂, subPField]; rw [mul_smul]
    have hrp : v x ^ (2 - d) * (v x)⁻¹ = v x ^ (1 - d) := by
      rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1; ring
    change -divergence (𝓡∂ (1 + 1)) Y₁ x = w₀ x * divergence (𝓡∂ (1 + 1)) (subPField d v) x -
      divergence (𝓡∂ (1 + 1)) _ x - _ at hid
    rw [hY₂_eq, hfin, hΔw₀ x, hpde x] at hid
    rw [hid]
    have hrem : -(2 / (2 * d) * (-2) * v x ^ (2 - d) * (d / 2 * (v x)⁻¹ *
        ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2)) = v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by
      calc -(2 / (2 * d) * (-2) * v x ^ (2 - d) * (d / 2 * (v x)⁻¹ *
              ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2))
          = (2 / (2 * d) * 2 * (d / 2)) * (v x ^ (2 - d) * (v x)⁻¹) *
              ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by ring
        _ = v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by rw [hrp]; field_simp [hd]
    linarith
  let μ₀ := TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1)
  have hint_sub : Integrable (fun x ↦ w₀ x * divergence (𝓡∂ (1 + 1)) (subPField d v) x) μ₀ :=
    (hw₀_cc.contMDiff.continuous.mul
      (continuous_divergence_planar (contMDiff_subPField d hv hv_pos))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_Y₂ : Integrable (divergence (𝓡∂ (1 + 1)) Y₂) μ₀ :=
    (continuous_divergence_planar hY₂_cd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun x ↦ v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) μ₀ :=
    (((hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).mul
      (contMDiff_norm_sq_mgradient_planar hv)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_Y₁ := integral_divergence_eq_integral_boundary_inner (hY₁_cd.of_le (by simp))
  have hI_Y₂ := integral_divergence_eq_integral_boundary_inner (hY₂_cd.of_le (by simp))
  have hY₂_zero : ∫ x, divergence (𝓡∂ (1 + 1)) Y₂ x ∂μ₀ = 0 := by
    rw [hI_Y₂]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by
      change inner ℝ (Y₂ y.1) (unitOutwardNormal y.2) = 0
      dsimp only [Y₂]
      rw [hw₀_bd y.2, zero_smul, inner_zero_left])
  have hY₁_val : -∫ x, divergence (𝓡∂ (1 + 1)) Y₁ x ∂μ₀ =
      ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
        v y.1 ^ (1 - d) * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) := by
    rw [hI_Y₁, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Y₁]
    rw [hgw₀_bd y.2, real_inner_smul_left, inner_neg_right]; ring
  have hLHS : -∫ x, divergence (𝓡∂ (1 + 1)) Y₁ x ∂μ₀ =
      ∫ x, (w₀ x * divergence (𝓡∂ (1 + 1)) (subPField d v) x - divergence (𝓡∂ (1 + 1)) Y₂ x +
        v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) ∂μ₀ := by
    rw [← integral_neg, integral_congr_ae (Eventually.of_forall hpt)]
  have hint_diff : Integrable (fun x ↦
      w₀ x * divergence (𝓡∂ (1 + 1)) (subPField d v) x - divergence (𝓡∂ (1 + 1)) Y₂ x) μ₀ :=
    hint_sub.sub hint_Y₂
  rw [← hY₁_val, hLHS, integral_add hint_diff hint_g,
    integral_sub hint_sub hint_Y₂, hY₂_zero, sub_zero]

private def weightAuxField (d c : ℝ) (v : FlatClosedBall 1 → ℝ) (y : FlatClosedBall 1) :
    TangentSpace (𝓡∂ (1 + 1)) y :=
  let φ : FlatClosedBall 1 → ℝ := fun x ↦ flatClosedBallHalfNormSq 1 x + c / 2
  v y ^ (2 - d) •
    (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) v) y
        (mgradient (𝓡∂ (1 + 1)) φ y) -
      (laplaceBeltrami (𝓡∂ (1 + 1)) v y / d) • mgradient (𝓡∂ (1 + 1)) φ y)

private lemma contMDiff_weightAuxField (d c : ℝ) {v : FlatClosedBall 1 → ℝ}
    (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) :
    ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% (weightAuxField d c v)) := by
  have hφ_cc := isClosedConformalGradient_flatClosedBallHalfNormSq_add 1 (c / 2)
  have hΔv := contMDiff_laplaceBeltrami_planar hv
  have hGv := contMDiff_mgradient_planar hv
  have hGφ := contMDiff_mgradient_planar hφ_cc.contMDiff
  have hLC := (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1)).contMDiff_apply hGφ hGv
  exact (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (2 - d)).smul_section
    (hLC.sub_section ((hΔv.div_const d).smul_section hGφ))

private lemma mul_optPField_divergence_eq {q d c : ℝ} (hq1 : 1 < q) (hd : d = 2 * q / (q - 1))
    {v : FlatClosedBall 1 → ℝ} (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (x : FlatClosedBall 1) :
    (flatClosedBallHalfNormSq 1 x + c / 2) * divergence (𝓡∂ (1 + 1)) (optPField d v) x =
      divergence (𝓡∂ (1 + 1))
          (fun y ↦ (flatClosedBallHalfNormSq 1 y + c / 2) • optPField d v y) x -
        divergence (𝓡∂ (1 + 1)) (weightAuxField d c v) x +
        (1 / (q - 1)) * (v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hq_pos : 0 < q := by linarith
  have hd_pos : 0 < d := by rw [hd]; positivity
  let φ : FlatClosedBall 1 → ℝ := fun x ↦ flatClosedBallHalfNormSq 1 x + c / 2
  have hφ_cc : IsClosedConformalGradient (𝓡∂ (1 + 1)) φ :=
    isClosedConformalGradient_flatClosedBallHalfNormSq_add 1 (c / 2)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ) = 2 := by simp
  have hΔφ (z : FlatClosedBall 1) : laplaceBeltrami (𝓡∂ (1 + 1)) φ z = 2 := by
    change laplaceBeltrami (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1 + fun _ ↦ c / 2) z = 2
    rw [laplaceBeltrami_add (𝓡∂ (1 + 1)) ((contMDiff_flatClosedBallHalfNormSq 1).of_le (by simp))
        contMDiff_const z, laplaceBeltrami_flatClosedBallHalfNormSq 1 z]
    have hc0 : laplaceBeltrami (𝓡∂ (1 + 1)) (fun _ : FlatClosedBall 1 ↦ c / 2) z = 0 := by
      rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (1 + 1)) _ z (stdOrthonormalBasis ℝ _)]; simp
    rw [hc0]; norm_num
  have hgΔφ : mgradient (𝓡∂ (1 + 1)) (laplaceBeltrami (𝓡∂ (1 + 1)) φ) x = 0 := by
    rw [show laplaceBeltrami (𝓡∂ (1 + 1)) φ = fun _ ↦ (2 : ℝ) from funext hΔφ]
    exact ext_inner_right ℝ fun u ↦ by
      rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
  let W₁ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y := fun y ↦ φ y • optPField d v y
  have hid := mul_rpow_one_sub_pFunction_eq_divergence_sub_conformal (I := 𝓡∂ (1 + 1))
    hφ_cc hv hv_pos hd_pos.ne' hpde x
  have hdiv_opt : divergence (𝓡∂ (1 + 1)) (optPField d v) x =
      v x ^ (1 - d) * (tracelessHessianSqNorm (𝓡∂ (1 + 1)) v x +
        (1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ) - 1 / d) *
          laplaceBeltrami (𝓡∂ (1 + 1)) v x ^ 2 +
        (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1)).ricciTensor x
          (mgradient (𝓡∂ (1 + 1)) v x) (mgradient (𝓡∂ (1 + 1)) v x)) :=
    divergence_rpow_one_sub_leviCivita_mgradient_of_pFunctionPDE (I := 𝓡∂ (1 + 1))
      hv hv_pos hd_pos.ne' hpde x
  have hW₁_eq : (fun y : FlatClosedBall 1 ↦ (φ y * v y ^ (1 - d)) •
      (leviCivitaConnection (𝓡∂ (1 + 1)) (FlatClosedBall 1) (mgradient (𝓡∂ (1 + 1)) v) y
          (mgradient (𝓡∂ (1 + 1)) v y) -
        (laplaceBeltrami (𝓡∂ (1 + 1)) v y / d) • mgradient (𝓡∂ (1 + 1)) v y)) = W₁ :=
    funext fun y ↦ by dsimp only [W₁, optPField]; rw [mul_smul]
  have hrp : v x ^ (2 - d) * (v x)⁻¹ = v x ^ (1 - d) := by
    rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1; ring
  have hid' : φ x * divergence (𝓡∂ (1 + 1)) (optPField d v) x =
      divergence (𝓡∂ (1 + 1)) W₁ x - divergence (𝓡∂ (1 + 1)) (weightAuxField d c v) x +
        (1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ) - 1 / d) *
          laplaceBeltrami (𝓡∂ (1 + 1)) φ x * v x ^ (2 - d) * laplaceBeltrami (𝓡∂ (1 + 1)) v x -
        (1 - 1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) : ℝ)) * v x ^ (2 - d) *
          inner ℝ (mgradient (𝓡∂ (1 + 1)) (laplaceBeltrami (𝓡∂ (1 + 1)) φ) x)
            (mgradient (𝓡∂ (1 + 1)) v x) := by
    rw [hdiv_opt, hid, hW₁_eq]; rfl
  rw [hid', hfin, hΔφ x, hgΔφ, inner_zero_left, mul_zero, sub_zero, hpde x]
  congr 1
  calc (1 / (2 : ℝ) - 1 / d) * 2 * v x ^ (2 - d) *
          (d / 2 * (v x)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2)
      = ((1 / (2 : ℝ) - 1 / d) * d) * (v x ^ (2 - d) * (v x)⁻¹) *
          ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by ring
    _ = (1 / (q - 1)) * (v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) := by
        rw [hrp, hd]; field_simp [hq_pos.ne', hq1_pos.ne']; ring

private lemma neg_integral_weightAuxField_eq {q d c : ℝ} (hq1 : 1 < q) (hd : d = 2 * q / (q - 1))
    {v : FlatClosedBall 1 → ℝ} (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2) :
    -∫ x : FlatClosedBall 1, divergence (𝓡∂ (1 + 1)) (weightAuxField d c v) x
        ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) =
      ((3 - q) / (2 * (q - 1))) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) -
        ((q + 1) / (2 * (q - 1))) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) *
              (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) +
        ((q - 2) / (q - 1)) *
          ∫ x : FlatClosedBall 1, v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2
            ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hq_pos : 0 < q := by linarith
  have hd_pos : 0 < d := by rw [hd]; positivity
  let φ : FlatClosedBall 1 → ℝ := fun x ↦ flatClosedBallHalfNormSq 1 x + c / 2
  have hgφ_bd {x : FlatClosedBall 1} (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :
      mgradient (𝓡∂ (1 + 1)) φ x = unitOutwardNormal hx := by
    change mgradient (𝓡∂ (1 + 1)) (flatClosedBallHalfNormSq 1 + fun _ ↦ c / 2) x = _
    rw [mgradient_add (fun z ↦ ((contMDiff_flatClosedBallHalfNormSq 1).of_le (by simp)
        z).mdifferentiableAt one_ne_zero) (fun _ ↦ mdifferentiableAt_const), Pi.add_apply]
    have hg0 : mgradient (𝓡∂ (1 + 1)) (fun _ : FlatClosedBall 1 ↦ c / 2) x = 0 :=
      ext_inner_right ℝ fun u ↦ by rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
    rw [hg0, add_zero, mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hx]
  let μ₀ := TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1)
  let BM := ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1))
  let σ := TauCeti.riemannianVolume (𝓡 1) BM
  have hfB_cd : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (boundaryRestrict v) :=
    hv.boundaryRestrict (by simp)
  have hfB_pos : ∀ y : BM, 0 < boundaryRestrict v y := fun y ↦ hv_pos y.1
  have hW₂_cd := contMDiff_weightAuxField d c hv hv_pos
  have hI_v2d_vν :
      ∫ y : BM,
          v y.1 ^ (2 - d) * inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2) ∂σ =
        ((q - 2) / (q - 1)) * ∫ x, v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 ∂μ₀ := by
    let Y₃ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y :=
      fun y ↦ v y ^ (2 - d) • mgradient (𝓡∂ (1 + 1)) v y
    have hY₃_cd : ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% Y₃) :=
      (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (2 - d)).smul_section
        (contMDiff_mgradient_planar hv)
    have hdiv_Y₃ := integral_divergence_eq_integral_boundary_inner (hY₃_cd.of_le (by simp))
    have hbd_Y₃ : ∫ y : BM, inner ℝ (Y₃ y.1) (unitOutwardNormal y.2) ∂σ =
        ∫ y : BM,
          v y.1 ^ (2 - d) * inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2) ∂σ :=
      integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_smul_left _ _ _)
    have hpt_Y₃ (x : FlatClosedBall 1) : divergence (𝓡∂ (1 + 1)) Y₃ x =
        ((q - 2) / (q - 1)) * (v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) := by
      have hid := divergence_rpow_smul_mgradient_of_pFunctionPDE (I := 𝓡∂ (1 + 1))
        hv hv_pos hd_pos.ne' hpde (2 - d) x
      change divergence (𝓡∂ (1 + 1)) Y₃ x = _ at hid
      have hrp : v x ^ (2 - d) * (v x)⁻¹ = v x ^ (1 - d) := by
        rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1; ring
      rw [hid, hpde x]
      calc (d + 2 * (2 - d)) / d * v x ^ (2 - d) *
              (d / 2 * (v x)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2)
          = ((d + 2 * (2 - d)) / 2) * (v x ^ (2 - d) * (v x)⁻¹) *
              ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by field_simp [hd_pos.ne']
        _ = ((q - 2) / (q - 1)) * (v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) := by
            rw [hrp, hd]; field_simp [hq1_pos.ne']; ring
    have h1 : ∫ x, divergence (𝓡∂ (1 + 1)) Y₃ x ∂μ₀ =
        ((q - 2) / (q - 1)) * ∫ x, v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 ∂μ₀ := by
      rw [integral_congr_ae (Eventually.of_forall hpt_Y₃),
        integral_const_mul ((q - 2) / (q - 1)) _]
    exact hbd_Y₃.symm.trans (hdiv_Y₃.symm.trans h1)
  have hdiv_W₂ :
      -∫ x : FlatClosedBall 1, divergence (𝓡∂ (1 + 1)) (weightAuxField d c v) x ∂μ₀ =
        ∫ y : BM, -inner ℝ (weightAuxField d c v y.1) (unitOutwardNormal y.2) ∂σ := by
    rw [integral_divergence_eq_integral_boundary_inner (hW₂_cd.of_le (by simp)), ← integral_neg]
  have hpt_W₂ (y : BM) : -inner ℝ (weightAuxField d c v y.1) (unitOutwardNormal y.2) =
      -((q + 1) / (2 * (q - 1))) *
          (v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) -
        ((q + 1) / (2 * (q - 1))) *
          (v y.1 ^ (1 - d) *
            (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2) +
        (v y.1 ^ (2 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) +
        (v y.1 ^ (2 - d) * inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) := by
    have hv2 : ContMDiffAt (𝓡∂ (1 + 1)) 𝓘(ℝ) 2 v y.1 := (hv.of_le (by simp)).contMDiffAt
    have hlb := laplaceBeltrami_boundary_eq y hv2
    have hnsq := norm_sq_mgradient_boundary_eq y ((hv y.1).mdifferentiableAt (by simp))
    have hrp : v y.1 ^ (2 - d) * (v y.1)⁻¹ = v y.1 ^ (1 - d) := by
      rw [← Real.rpow_neg_one (v y.1), ← Real.rpow_add (hv_pos y.1)]; congr 1; ring
    have hw : -inner ℝ (weightAuxField d c v y.1) (unitOutwardNormal y.2) =
        -(v y.1 ^ (2 - d) *
          (hessian (𝓡∂ (1 + 1)) v y.1 (unitOutwardNormal y.2) (unitOutwardNormal y.2) -
            (laplaceBeltrami (𝓡∂ (1 + 1)) v y.1 / d) * 1)) := by
      rw [weightAuxField, hgφ_bd y.2, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_unitOutwardNormal y.2, one_pow,
        ← hessian_def (I := 𝓡∂ (1 + 1))]
    exact weight_boundary_alg hq_pos.ne' hq1_pos.ne' hd_pos.ne' hd hw
      (boundaryMeanCurvature_flatClosedBall y.2) hlb (hpde y.1) hnsq hrp
  have hc_v (p : ℝ) : Continuous (fun y : BM ↦ v y.1 ^ p) :=
    ((hv.rpow_const_of_ne (fun x ↦ (hv_pos x).ne') p).continuous).comp continuous_subtype_val
  have hc_gtan : Continuous (fun y : BM ↦ ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2) :=
    continuous_boundary_tangential_norm_sq hv
  have hc_vn : Continuous (fun y : BM ↦
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) :=
    continuous_boundary_normal_deriv hv
  have hc_lb : Continuous (fun y : BM ↦ laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) :=
    continuous_boundary_laplaceBeltrami hv
  have hi1 : Integrable (fun y : BM ↦ -((q + 1) / (2 * (q - 1))) *
      (v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2)) σ :=
    (integrable_boundary_planar ((hc_v (1 - d)).mul hc_gtan)).const_mul _
  have hi2 : Integrable (fun y : BM ↦ ((q + 1) / (2 * (q - 1))) *
      (v y.1 ^ (1 - d) *
        (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2)) σ :=
    (integrable_boundary_planar ((hc_v (1 - d)).mul (hc_vn.pow 2))).const_mul _
  have hi3 : Integrable (fun y : BM ↦
      v y.1 ^ (2 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y) σ :=
    integrable_boundary_planar ((hc_v (2 - d)).mul hc_lb)
  have hi4 : Integrable (fun y : BM ↦
      v y.1 ^ (2 - d) * inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) σ :=
    integrable_boundary_planar ((hc_v (2 - d)).mul hc_vn)
  have hibp :
      ∫ y : BM, v y.1 ^ (2 - d) * laplaceBeltrami (𝓡 1) (boundaryRestrict v) y ∂σ =
        (2 / (q - 1)) *
          ∫ y : BM, v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2 ∂σ := by
    have h0 := integral_boundary_rpow_mul_laplaceBeltrami (hfB_cd.of_le (by simp)) hfB_pos (2 - d)
    rw [show (2 - d) - 1 = 1 - d by ring,
      show -(2 - d) = 2 / (q - 1) by rw [hd]; field_simp [hq1_pos.ne']; ring] at h0
    exact h0
  have hsum := (hdiv_W₂.trans (integral_congr_ae (Eventually.of_forall hpt_W₂))).trans
    (integral_sum4 hi1 hi2 hi3 hi4)
  exact weight_integral_sum_alg hq1_pos.ne' hsum
    (integral_const_mul _ _) (integral_const_mul _ _) hibp hI_v2d_vν

private lemma integral_weighted_optPField_eq {q lam d c : ℝ} (hq1 : 1 < q) (hlam_pos : 0 < lam)
    (hd : d = 2 * q / (q - 1)) (hc : c = 2 / (lam * (q - 1)) - 1)
    {v : FlatClosedBall 1 → ℝ} (hv : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hpde : ∀ y,
      laplaceBeltrami (𝓡∂ (1 + 1)) v y = (d / 2) * (v y)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v y‖ ^ 2)
    (hbd : ∀ (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v x) (unitOutwardNormal hx) = (q - 1) * (lam * v x - 1)) :
    ∫ x : FlatClosedBall 1,
        (flatClosedBallHalfNormSq 1 x + c / 2) * divergence (𝓡∂ (1 + 1)) (optPField d v) x
        ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) =
      -∫ x : FlatClosedBall 1,
          ((1 : ℝ) / 2 - flatClosedBallHalfNormSq 1 x) * divergence (𝓡∂ (1 + 1)) (subPField d v) x
          ∂TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1) +
        (1 - 1 / (lam * (q - 1))) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) -
        ((1 - lam * (q - 1)) / (lam * (q - 1))) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) *
              (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) := by
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hq_pos : 0 < q := by linarith
  have hd_pos : 0 < d := by rw [hd]; positivity
  let φ : FlatClosedBall 1 → ℝ := fun x ↦ flatClosedBallHalfNormSq 1 x + c / 2
  have hφ_cc : IsClosedConformalGradient (𝓡∂ (1 + 1)) φ :=
    isClosedConformalGradient_flatClosedBallHalfNormSq_add 1 (c / 2)
  have hφ_bd {x : FlatClosedBall 1} (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :
      φ x = (1 + c) / 2 := by
    simp only [φ, flatClosedBallHalfNormSq_apply, (mem_boundary_flatClosedBall_iff 1 x).mp hx]
    ring
  let W₁ : (y : FlatClosedBall 1) → TangentSpace (𝓡∂ (1 + 1)) y := fun y ↦ φ y • optPField d v y
  let W₂ := weightAuxField d c v
  have hW₁_cd : ContMDiff (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)).tangent ∞ (T% W₁) :=
    hφ_cc.contMDiff.smul_section (contMDiff_optPField d hv hv_pos)
  have hW₂_cd := contMDiff_weightAuxField d c hv hv_pos
  have hpt : ∀ x : FlatClosedBall 1,
      φ x * divergence (𝓡∂ (1 + 1)) (optPField d v) x =
        divergence (𝓡∂ (1 + 1)) W₁ x - divergence (𝓡∂ (1 + 1)) W₂ x +
          (1 / (q - 1)) * (v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) :=
    mul_optPField_divergence_eq hq1 hd hv hv_pos hpde
  let μ₀ := TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1)
  have hint_W₁ : Integrable (divergence (𝓡∂ (1 + 1)) W₁) μ₀ :=
    (continuous_divergence_planar hW₁_cd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_W₂ : Integrable (divergence (𝓡∂ (1 + 1)) W₂) μ₀ :=
    (continuous_divergence_planar hW₂_cd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun x ↦ v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2) μ₀ :=
    (((hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).mul
      (contMDiff_norm_sq_mgradient_planar hv)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_W₁ : ∫ x, divergence (𝓡∂ (1 + 1)) W₁ x ∂μ₀ =
      ((1 + c) / 2) * ∫ x, divergence (𝓡∂ (1 + 1)) (optPField d v) x ∂μ₀ := by
    rw [integral_divergence_eq_integral_boundary_inner (hW₁_cd.of_le (by simp)),
      integral_divergence_eq_integral_boundary_inner
        ((contMDiff_optPField d hv hv_pos).of_le (by simp)), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [W₁]
      rw [hφ_bd y.2, real_inner_smul_left])
  have hI_W₂ := neg_integral_weightAuxField_eq (c := c) hq1 hd hv hv_pos hpde
  have hint_diff : Integrable (fun x ↦
      divergence (𝓡∂ (1 + 1)) W₁ x - divergence (𝓡∂ (1 + 1)) W₂ x) μ₀ :=
    hint_W₁.sub hint_W₂
  have hLHS : ∫ x, φ x * divergence (𝓡∂ (1 + 1)) (optPField d v) x ∂μ₀ =
      ∫ x, divergence (𝓡∂ (1 + 1)) W₁ x ∂μ₀ - ∫ x, divergence (𝓡∂ (1 + 1)) W₂ x ∂μ₀ +
        (1 / (q - 1)) * ∫ x, v x ^ (1 - d) * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 ∂μ₀ := by
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add hint_diff (hint_g.const_mul _),
      integral_sub hint_W₁ hint_W₂, integral_const_mul]
  have hopt_bd := integral_optPField_eq_boundary_planar hq1 hd hv hv_pos hpde hbd
  have hnorm_id := integral_boundary_normal_sq_eq_subPField_add_grad hd_pos.ne' hv hv_pos hpde
  change ∫ x, φ x * divergence (𝓡∂ (1 + 1)) (optPField d v) x ∂μ₀ = _
  rw [hLHS, sub_eq_add_neg, hI_W₁]
  change _ + (-∫ x, divergence (𝓡∂ (1 + 1)) (weightAuxField d c v) x ∂μ₀) + _ = _
  rw [hI_W₂, hopt_bd]
  exact weighted_opt_integral_alg hq1_pos.ne' hlam_pos.ne' hc hnorm_id

/-- **Moderate-exponent planar nonlinear Neumann uniqueness (`1 < q ≤ 9`)**:
for `1 < q ≤ 9` and `0 < lam ≤ 1 / (q - 1)`, every smooth positive harmonic function `u` on
`FlatClosedBall 1` satisfying `⟪∇u, ν⟫ + lam * u = u ^ q` on `∂(FlatClosedBall 1)` is constant. -/
theorem eq_const_of_isPositiveHarmonicNonlinearNeumann_flatClosedBall_one_of_le_nine
    {q lam : ℝ} (hq1 : 1 < q) (hq9 : q ≤ 9) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1))
    {u : FlatClosedBall 1 → ℝ}
    (hu : IsPositiveHarmonicNonlinearNeumann 1 (FlatClosedBall 1) q lam u) :
    ∃ c : ℝ, ∀ x : FlatClosedBall 1, u x = c := by
  rw [isPositiveHarmonicNonlinearNeumann_iff] at hu
  rcases hu with ⟨hu_cd, hu_pos, hu_harm, hu_bd⟩
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  let v : FlatClosedBall 1 → ℝ := fun x ↦ u x ^ (-(q - 1))
  let d : ℝ := 2 * q / (q - 1)
  have hd_gt_two : 2 < d := by
    dsimp only [d]
    rw [lt_div_iff₀ hq1_pos]; linarith
  have hv_cd : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ) ∞ v :=
    hu_cd.rpow_const_of_ne (fun x ↦ (hu_pos x).ne') (-(q - 1))
  have hv_pos : ∀ x, 0 < v x := fun x ↦ Real.rpow_pos_of_pos (hu_pos x) _
  have hpde (x : FlatClosedBall 1) :
      laplaceBeltrami (𝓡∂ (1 + 1)) v x =
        (d / 2) * (v x)⁻¹ * ‖mgradient (𝓡∂ (1 + 1)) v x‖ ^ 2 := by
    have hr := laplaceBeltrami_rpow_of_laplaceBeltrami_eq_zero (I := 𝓡∂ (1 + 1))
      hu_cd hu_pos hu_harm (r := -(q - 1)) (by linarith) x
    change laplaceBeltrami (𝓡∂ (1 + 1)) v x = _ at hr
    rw [hr]; congr 2; dsimp only [d]; field_simp [hq1_pos.ne']; ring
  have hbd (x : FlatClosedBall 1) (hx : x ∈ (𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :
      inner ℝ (mgradient (𝓡∂ (1 + 1)) v x) (unitOutwardNormal hx) =
        (q - 1) * (lam * v x - 1) := by
    have hm : mgradient (𝓡∂ (1 + 1)) v x =
        (-(q - 1) * u x ^ (-(q - 1) - 1)) • mgradient (𝓡∂ (1 + 1)) u x :=
      mgradient_rpow_const ((hu_cd x).mdifferentiableAt (by simp)) (hu_pos x).ne' (-(q - 1))
    have hubd : inner ℝ (mgradient (𝓡∂ (1 + 1)) u x) (unitOutwardNormal hx) =
        u x ^ q - lam * u x := by
      linarith [hu_bd x hx]
    have hrp1 : u x ^ (-q) * u x ^ q = 1 := by
      rw [← Real.rpow_add (hu_pos x), neg_add_cancel, Real.rpow_zero]
    have hrp2 : u x ^ (-q) * u x = v x := by
      dsimp only [v]; rw [← Real.rpow_add_one (hu_pos x).ne' (-q)]; congr 1; ring
    rw [hm, real_inner_smul_left, hubd, show -(q - 1) - 1 = -q by ring]
    calc -(q - 1) * u x ^ (-q) * (u x ^ q - lam * u x)
        = -(q - 1) * (u x ^ (-q) * u x ^ q) + (q - 1) * lam * (u x ^ (-q) * u x) := by ring
      _ = (q - 1) * (lam * v x - 1) := by rw [hrp1, hrp2]; ring
  let c : ℝ := 2 / (lam * (q - 1)) - 1
  have hlam_q1_pos : 0 < lam * (q - 1) := mul_pos hlam_pos hq1_pos
  have hlam_q1_le : lam * (q - 1) ≤ 1 := (le_div_iff₀ hq1_pos).mp hlam_le
  have hinv_ge : 1 ≤ 1 / (lam * (q - 1)) := (one_le_div hlam_q1_pos).mpr hlam_q1_le
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : 2 ≤ 2 / (lam * (q - 1)) := by
      rw [show 2 / (lam * (q - 1)) = 2 * (1 / (lam * (q - 1))) by ring]; linarith
    linarith
  let μ₀ := TauCeti.riemannianVolume (𝓡∂ (1 + 1)) (FlatClosedBall 1)
  have hw_id := integral_weighted_optPField_eq hq1 hlam_pos rfl (rfl : c = _) hv_cd hv_pos hpde hbd
  have hLHS_nn : ∀ x : FlatClosedBall 1,
      0 ≤ (flatClosedBallHalfNormSq 1 x + c / 2) * divergence (𝓡∂ (1 + 1)) (optPField d v) x :=
    fun x ↦ mul_nonneg (by
      have : 0 ≤ flatClosedBallHalfNormSq 1 x := by
        rw [flatClosedBallHalfNormSq_apply]; positivity
      linarith) (divergence_optPField_nonneg_and_eq_zero hd_gt_two hv_cd hv_pos hpde x).1
  have hI_sub_nn : 0 ≤ ∫ x : FlatClosedBall 1,
      ((1 : ℝ) / 2 - flatClosedBallHalfNormSq 1 x) *
        divergence (𝓡∂ (1 + 1)) (subPField d v) x ∂μ₀ :=
    integral_nonneg fun x ↦ mul_nonneg (by
      rw [flatClosedBallHalfNormSq_apply]
      have hle := norm_flatClosedBallVal_le 1 x
      nlinarith [norm_nonneg (flatClosedBallVal 1 x)])
      (divergence_subPField_nonneg hq1 hq9 rfl hv_cd hv_pos hpde x)
  have hI_tan_nn : 0 ≤ ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2
      ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (hv_pos y.1).le _) (sq_nonneg _)
  have hI_norm_nn : 0 ≤ ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
      v y.1 ^ (1 - d) * (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
      ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (hv_pos y.1).le _) (sq_nonneg _)
  have hRHS_np :
      -∫ x : FlatClosedBall 1,
          ((1 : ℝ) / 2 - flatClosedBallHalfNormSq 1 x) *
            divergence (𝓡∂ (1 + 1)) (subPField d v) x ∂μ₀ +
        (1 - 1 / (lam * (q - 1))) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) * ‖mgradient (𝓡 1) (boundaryRestrict v) y‖ ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) -
        ((1 - lam * (q - 1)) / (lam * (q - 1))) *
          ∫ y : ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)),
            v y.1 ^ (1 - d) *
              (inner ℝ (mgradient (𝓡∂ (1 + 1)) v y.1) (unitOutwardNormal y.2)) ^ 2
            ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ (1 + 1)).boundary (FlatClosedBall 1)) ≤ 0 :=
    nonpos_of_nonneg_nonpos_nonneg hI_sub_nn
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hI_tan_nn)
      (mul_nonneg (div_nonneg (by linarith) hlam_q1_pos.le) hI_norm_nn)
  have hI0 : ∫ x : FlatClosedBall 1,
      (flatClosedBallHalfNormSq 1 x + c / 2) * divergence (𝓡∂ (1 + 1)) (optPField d v) x ∂μ₀ = 0 :=
    le_antisymm (hw_id.trans_le hRHS_np) (integral_nonneg hLHS_nn)
  have hcont_LHS : Continuous (fun x : FlatClosedBall 1 ↦
      (flatClosedBallHalfNormSq 1 x + c / 2) * divergence (𝓡∂ (1 + 1)) (optPField d v) x) :=
    ((contMDiff_flatClosedBallHalfNormSq 1).continuous.add continuous_const).mul
      (continuous_divergence_planar (contMDiff_optPField d hv_cd hv_pos))
  have hpt0 := eq_zero_of_integral_eq_zero_of_nonneg_of_compactSpace (I := 𝓡∂ (1 + 1))
    hcont_LHS hLHS_nn hI0
  have hv_grad0 (x : FlatClosedBall 1) : mgradient (𝓡∂ (1 + 1)) v x = 0 := by
    have hφ_pos : 0 < flatClosedBallHalfNormSq 1 x + c / 2 := by
      have : 0 ≤ flatClosedBallHalfNormSq 1 x := by
        rw [flatClosedBallHalfNormSq_apply]; positivity
      linarith
    have hdiv0 := (mul_eq_zero.mp (hpt0 x)).resolve_left hφ_pos.ne'
    exact (divergence_optPField_nonneg_and_eq_zero hd_gt_two hv_cd hv_pos hpde x).2 hdiv0
  obtain ⟨cv, hcv⟩ := eq_const_of_mgradient_eq_zero (hv_cd.mdifferentiable (by simp)) hv_grad0
  refine ⟨cv ^ (-(q - 1)⁻¹), fun x ↦ ?_⟩
  have hux : v x ^ (-(q - 1)⁻¹) = u x := by
    dsimp only [v]
    rw [← Real.rpow_mul (hu_pos x).le, neg_mul_neg, mul_inv_cancel₀ hq1_pos.ne', Real.rpow_one]
  rw [← hux, hcv x]

end ModerateExponentUniqueness

end TauCeti.Manifold

end
