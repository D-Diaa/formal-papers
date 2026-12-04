/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundedGeometryManifold
public import PaperLib.Geometry.Lie.SymmetricSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.LinearAlgebra.Multilinear.SectionalPolarization

/-!
# Bounded Geometry and Local Symmetry on Riemannian Manifolds

This module under standard Lean axioms formalizes Riemannian local symmetry (`∇R = 0`),
first-order bounded geometry (`HasBoundedFirstOrderGeometry`), and weak bounded geometry
(`HasWeakBoundedGeometry`), bridging them to the canonical `k`-bounded geometry carrier
`RiemannianGeometry.HasKBoundedGeometry` from
`PaperLib.Geometry.Riemannian.BoundedGeometryManifold`.

## Main definitions

* `Riemannian.IsLocallySymmetric`: a smooth Riemannian manifold whose Levi-Civita connection has
  parallel curvature (`∇R = 0`).
* `Riemannian.HasBoundedFirstOrderGeometry`: positive injectivity radius, uniform two-sided
  sectional curvature bounds `δ ≤ sec ≤ Δ`, and uniform bound `‖(∇_v R)(u, w)s‖ ≤ Λ ‖v‖‖u‖‖w‖‖s‖`.
* `Riemannian.HasWeakBoundedGeometry`: positive injectivity radius, uniform two-sided sectional
  curvature bounds, and the symmetrized first-order curvature-derivative bound
  `‖(∇_x R)(y, x)y + (∇_y R)(y, x)x‖ ≤ 2 Λ ‖x‖² ‖y‖²`.

## Main results

* `Riemannian.isLocallySymmetric_iff_derivCurvatureTensor_eq_zero`,
  `Riemannian.isLocallySymmetric_of_isRiemannianSymmetricSpace`: characterizations of local
  symmetry and Cartan's theorem from global Riemannian symmetry.
* `Riemannian.HasBoundedFirstOrderGeometry.curvatureTensor_bound`,
  `Riemannian.HasBoundedFirstOrderGeometry.hasKBoundedGeometry_zero`,
  `Riemannian.HasKBoundedGeometry.exists_sectionalCurvature_bounds`: sectional polarization
  curvature bound and order-`0` bridges to `RiemannianGeometry.HasKBoundedGeometry`.
* `Riemannian.HasBoundedFirstOrderGeometry.to_hasWeakBoundedGeometry`: first-order bounded
  geometry implies weak bounded geometry.
* `Riemannian.hasBoundedFirstOrderGeometry_of_isLocallySymmetric`,
  `Riemannian.hasBoundedFirstOrderGeometry_of_isRiemannianSymmetricSpace`,
  `Riemannian.hasBoundedFirstOrderGeometry_of_isRiemannianSymmetricSpace_of_compactSpace`,
  `Riemannian.hasBoundedFirstOrderGeometry_euclideanSpace`,
  `Riemannian.not_hasBoundedFirstOrderGeometry_shrinkingBallsOpen`: locally symmetric, globally
  symmetric, compact symmetric, Euclidean witnesses, and shrinking-balls counterexamples.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace Riemannian

/-! ### 1. Locally Symmetric Riemannian Manifolds -/

section LocallySymmetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold is **locally symmetric** when its Levi-Civita connection has
parallel Riemann curvature tensor (`∇R = 0`). -/
def IsLocallySymmetric : Prop :=
  (CovariantDerivative.leviCivitaConnection I M).HasParallelCurvature

/-- Definitional equality for `IsLocallySymmetric`. -/
theorem isLocallySymmetric_def :
    IsLocallySymmetric I M =
      (CovariantDerivative.leviCivitaConnection I M).HasParallelCurvature := by
  rfl

/-- Characterization of local symmetry via parallel curvature of the Levi-Civita connection. -/
@[simp]
theorem isLocallySymmetric_iff :
    IsLocallySymmetric I M ↔
      (CovariantDerivative.leviCivitaConnection I M).HasParallelCurvature :=
  Iff.rfl

/-- A smooth Riemannian manifold is locally symmetric if and only if the covariant derivative of
its Riemann curvature tensor vanishes pointwise everywhere. -/
theorem isLocallySymmetric_iff_derivCurvatureTensor_eq_zero :
    IsLocallySymmetric I M ↔
      ∀ x : M,
        (CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
          (CovariantDerivative.leviCivitaConnection I M) x = 0 :=
  (CovariantDerivative.leviCivitaConnection I M).hasParallelCurvature_iff

/-- A smooth Riemannian manifold is locally symmetric if and only if its curvature operator obeys
the covariant Leibniz rule along all smooth vector fields. -/
theorem isLocallySymmetric_iff_curvatureOperator :
    IsLocallySymmetric I M ↔
      ∀ ⦃X Y Z W : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) → ∀ x : M,
          CovariantDerivative.leviCivitaConnection I M
              (CovariantDerivative.curvatureOperator
                (CovariantDerivative.leviCivitaConnection I M) Y Z W) x (X x) =
            CovariantDerivative.curvatureOperator
              (CovariantDerivative.leviCivitaConnection I M)
              (fun y ↦ CovariantDerivative.leviCivitaConnection I M Y y (X y)) Z W x +
            CovariantDerivative.curvatureOperator
              (CovariantDerivative.leviCivitaConnection I M)
              Y (fun y ↦ CovariantDerivative.leviCivitaConnection I M Z y (X y)) W x +
            CovariantDerivative.curvatureOperator
              (CovariantDerivative.leviCivitaConnection I M)
              Y Z (fun y ↦ CovariantDerivative.leviCivitaConnection I M W y (X y)) x :=
  (CovariantDerivative.leviCivitaConnection I M).hasParallelCurvature_iff_curvatureOperator

variable {I M} in
/-- Every flat Riemannian manifold (`R = 0`) is locally symmetric. -/
theorem isLocallySymmetric_of_curvatureTensor_eq_zero
    (hR : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x = 0) :
    IsLocallySymmetric I M :=
  (CovariantDerivative.leviCivitaConnection I M).hasParallelCurvature_of_curvatureTensor_eq_zero
    hR

variable {I M} in
/-- Every Riemannian manifold of constant sectional curvature `κ` is locally symmetric. -/
theorem isLocallySymmetric_of_hasConstantSectionalCurvature {κ : ℝ}
    (hκ : (CovariantDerivative.leviCivitaConnection I M).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) κ) :
    IsLocallySymmetric I M :=
  hκ.hasParallelCurvature (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)

end LocallySymmetric

section GlobalSymmetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Cartan's theorem:** every globally symmetric Riemannian space is locally symmetric. -/
theorem isLocallySymmetric_of_isRiemannianSymmetricSpace
    (hM : PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace I M) :
    IsLocallySymmetric I M :=
  hM.hasParallelCurvature

end GlobalSymmetric

/-- Euclidean space `ℝⁿ` is locally symmetric. -/
theorem isLocallySymmetric_euclideanSpace (n : ℕ) :
    IsLocallySymmetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  refine isLocallySymmetric_of_curvatureTensor_eq_zero fun x ↦ ?_
  ext u v w
  exact RiemannianGeometry.curvatureTensor_leviCivita_model_space_eq_zero x u v w

/-! ### 2. First-Order Bounded Geometry and Weak Bounded Geometry -/

section FirstOrderAndWeak

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold has **`(δ, Δ, Λ)`-bounded first-order geometry** when its
global injectivity radius is strictly positive, its sectional curvatures lie in `[δ, Δ]`, and the
covariant derivative `∇R` of its Riemann curvature tensor has pointwise operator norm bounded by
`Λ`. -/
structure HasBoundedFirstOrderGeometry (δ Δ Λ : ℝ) : Prop where
  /-- The global injectivity radius is strictly positive. -/
  injectivityRadius_pos : 0 < TauCeti.Manifold.injectivityRadius I M
  /-- Every tangent two-plane has sectional curvature at least `δ`. -/
  sectionalCurvature_ge :
    ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v
  /-- Every tangent two-plane has sectional curvature at most `Δ`. -/
  sectionalCurvature_le :
    ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ
  /-- The covariant derivative `∇R` satisfies `‖(∇_v R)(u, w)s‖ ≤ Λ ‖v‖ ‖u‖ ‖w‖ ‖s‖`. -/
  derivCurvature_bound :
    ∀ (p : M) (v u w s : TangentSpace I p),
      ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
        (CovariantDerivative.leviCivitaConnection I M) p v u w s‖ ≤
        Λ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖

/-- Unfolding equivalence for `HasBoundedFirstOrderGeometry`. -/
theorem hasBoundedFirstOrderGeometry_iff (δ Δ Λ : ℝ) :
    HasBoundedFirstOrderGeometry I M δ Δ Λ ↔
      0 < TauCeti.Manifold.injectivityRadius I M ∧
      (∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v) ∧
      (∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) ∧
      (∀ (p : M) (v u w s : TangentSpace I p),
        ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
          (CovariantDerivative.leviCivitaConnection I M) p v u w s‖ ≤
          Λ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

variable {I M}

/-- Weakening the sectional curvature bounds and curvature-derivative bound preserves
`HasBoundedFirstOrderGeometry`. -/
theorem HasBoundedFirstOrderGeometry.mono {δ δ' Δ Δ' Λ Λ' : ℝ}
    (hδ : δ' ≤ δ) (hΔ : Δ ≤ Δ') (hΛ : Λ ≤ Λ')
    (h : HasBoundedFirstOrderGeometry I M δ Δ Λ) :
    HasBoundedFirstOrderGeometry I M δ' Δ' Λ' where
  injectivityRadius_pos := h.injectivityRadius_pos
  sectionalCurvature_ge p u v huv := hδ.trans (h.sectionalCurvature_ge p u v huv)
  sectionalCurvature_le p u v huv := (h.sectionalCurvature_le p u v huv).trans hΔ
  derivCurvature_bound p v u w s := by
    refine (h.derivCurvature_bound p v u w s).trans ?_
    have hnonneg : 0 ≤ ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg u)) (norm_nonneg w))
        (norm_nonneg s)
    calc Λ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖
        = Λ * (‖v‖ * ‖u‖ * ‖w‖ * ‖s‖) := by ring
      _ ≤ Λ' * (‖v‖ * ‖u‖ * ‖w‖ * ‖s‖) := mul_le_mul_of_nonneg_right hΛ hnonneg
      _ = Λ' * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖ := by ring

/-- Increasing `Λ` preserves `HasBoundedFirstOrderGeometry`. -/
theorem HasBoundedFirstOrderGeometry.mono_lambda {δ Δ Λ Λ' : ℝ} (hΛ : Λ ≤ Λ')
    (h : HasBoundedFirstOrderGeometry I M δ Δ Λ) :
    HasBoundedFirstOrderGeometry I M δ Δ Λ' :=
  h.mono le_rfl le_rfl hΛ

/-- Widening `[δ, Δ]` preserves `HasBoundedFirstOrderGeometry`. -/
theorem HasBoundedFirstOrderGeometry.mono_sectional {δ δ' Δ Δ' Λ : ℝ}
    (hδ : δ' ≤ δ) (hΔ : Δ ≤ Δ')
    (h : HasBoundedFirstOrderGeometry I M δ Δ Λ) :
    HasBoundedFirstOrderGeometry I M δ' Δ' Λ :=
  h.mono hδ hΔ le_rfl

private theorem riemannCurvatureTensor_abs_le_of_sectional_bounds
    {δ Δ : ℝ}
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ)
    (p : M) (u v w z : TangentSpace I p) :
    |(CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor p u v w z| ≤
      (112 / 3 : ℝ) * max |δ| |Δ| * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  let K : ℝ := max |δ| |Δ|
  have hK : 0 ≤ K := le_trans (abs_nonneg δ) (le_max_left _ _)
  let T := cov.riemannCurvatureTensor p
  have hdiag : ∀ a b : TangentSpace I p, |T a b b a| ≤ K * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    intro a b
    by_cases hab : LinearIndependent ℝ ![a, b]
    · have hdet_pos : 0 < (Matrix.gram ℝ ![a, b]).det :=
        (Matrix.posDef_gram_of_linearIndependent hab).det_pos
      have hdet_le : (Matrix.gram ℝ ![a, b]).det ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        linarith [sq_nonneg (inner ℝ a b)]
      have hsec_eq : cov.sectionalCurvature hcov p a b =
          T a b b a / (Matrix.gram ℝ ![a, b]).det := by
        rw [CovariantDerivative.sectionalCurvature_apply,
          CovariantDerivative.riemannCurvatureTensor_apply]
      have hsec_abs : |cov.sectionalCurvature hcov p a b| ≤ K := by
        rw [abs_le]
        exact ⟨by
            have h1 := le_abs_self (-δ)
            rw [abs_neg] at h1
            linarith [hge p a b hab, le_max_left |δ| |Δ|],
          (hle p a b hab).trans ((le_abs_self Δ).trans (le_max_right _ _))⟩
      have hTab : T a b b a =
          cov.sectionalCurvature hcov p a b * (Matrix.gram ℝ ![a, b]).det :=
        (div_eq_iff hdet_pos.ne').mp hsec_eq.symm
      rw [hTab, abs_mul, abs_of_pos hdet_pos, mul_assoc]
      exact (mul_le_mul_of_nonneg_right hsec_abs hdet_pos.le).trans
        (mul_le_mul_of_nonneg_left hdet_le hK)
    · have h0 : T a b b a = 0 :=
        LinearMap.apply_apply_apply_apply_eq_zero_of_not_linearIndependent two_ne_zero
          (cov.riemannCurvatureTensor_antisymm_first p) hab
      rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg hK (sq_nonneg _)) (sq_nonneg _)
  have hunit : ∀ a b c d : TangentSpace I p,
      ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → |T a b c d| ≤ (112 / 3 : ℝ) * K := by
    intro a b c d ha hb hc hd
    have hpol := LinearMap.six_mul_apply_eq_of_cyclic_eq_zero
      (cov.riemannCurvatureTensor_antisymm_first p)
      (CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov p)
      (cov.riemannCurvatureTensor_cyclic_eq_zero
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) p) a b c d
    have hsub : ∀ x y : TangentSpace I p, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |T x y y x| ≤ 16 * K := by
      intro x y hx hy
      refine (hdiag x y).trans ?_
      have hx2 : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
      have hy2 : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
      calc K * ‖x‖ ^ 2 * ‖y‖ ^ 2
          ≤ K * 4 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hK) (sq_nonneg _)
        _ ≤ K * 4 * 4 := mul_le_mul_of_nonneg_left hy2 (mul_nonneg hK (by norm_num))
        _ = 16 * K := by ring
    have hadd_abs : ∀ x y r s : ℝ, |x| ≤ r → |y| ≤ s → |x + y| ≤ r + s :=
      fun x y r s hx hy ↦ (abs_add_le x y).trans (add_le_add hx hy)
    have hsub_abs : ∀ x y r s : ℝ, |x| ≤ r → |y| ≤ s → |x - y| ≤ r + s :=
      fun x y r s hx hy ↦ (abs_sub x y).trans (add_le_add hx hy)
    have h6 : |6 * T a b c d| ≤ 14 * (16 * K) := by
      rw [hpol]
      have h1 := hsub (a + d) (b + c) (by linarith [norm_add_le a d])
        (by linarith [norm_add_le b c])
      have h2 := hsub (a + c) (b + d) (by linarith [norm_add_le a c])
        (by linarith [norm_add_le b d])
      have h3 := hsub a (b + c) (by linarith) (by linarith [norm_add_le b c])
      have h4 := hsub d (b + c) (by linarith) (by linarith [norm_add_le b c])
      have h5 := hsub a (b + d) (by linarith) (by linarith [norm_add_le b d])
      have h6' := hsub c (b + d) (by linarith) (by linarith [norm_add_le b d])
      have h7 := hsub (a + d) b (by linarith [norm_add_le a d]) (by linarith)
      have h8 := hsub (a + c) b (by linarith [norm_add_le a c]) (by linarith)
      have h9 := hsub (a + d) c (by linarith [norm_add_le a d]) (by linarith)
      have h10 := hsub (a + c) d (by linarith [norm_add_le a c]) (by linarith)
      have h11 := hsub d b (by linarith) (by linarith)
      have h12 := hsub c b (by linarith) (by linarith)
      have h13 := hsub a c (by linarith) (by linarith)
      have h14 := hsub a d (by linarith) (by linarith)
      have hsum := hsub_abs _ _ _ _ (hadd_abs _ _ _ _ (hsub_abs _ _ _ _ (hadd_abs _ _ _ _
        (hadd_abs _ _ _ _ (hsub_abs _ _ _ _ (hadd_abs _ _ _ _ (hsub_abs _ _ _ _
        (hadd_abs _ _ _ _ (hadd_abs _ _ _ _ (hsub_abs _ _ _ _ (hsub_abs _ _ _ _
        (hsub_abs _ _ _ _ h1 h2) h3) h4) h5) h6') h7) h8) h9) h10) h11) h12) h13) h14
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h6
    linarith
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  by_cases hz : z = 0
  · simp [hz]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu' : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hv' : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hw' : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hz' : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  have hunit_apply := hunit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (‖z‖⁻¹ • z) hu' hv' hw' hz'
  have hhomog :
      T (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (‖z‖⁻¹ • z) =
        (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖)⁻¹ * T u v w z := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne', hz_pos.ne']
  have hmul : 0 < ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ :=
    mul_pos (mul_pos (mul_pos hu_pos hv_pos) hw_pos) hz_pos
  rw [hhomog, abs_mul, abs_of_pos (inv_pos.mpr hmul), inv_mul_le_iff₀ hmul] at hunit_apply
  calc |T u v w z|
      ≤ (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖) * ((112 / 3 : ℝ) * K) := hunit_apply
    _ = (112 / 3 : ℝ) * K * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by ring

private theorem curvatureTensor_norm_le_of_sectional_bounds
    {δ Δ : ℝ}
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ)
    (p : M) (u v w : TangentSpace I p) :
    ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v w‖ ≤
      (112 / 3 : ℝ) * max |δ| |Δ| * ‖u‖ * ‖v‖ * ‖w‖ := by
  set R := (CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v w
  by_cases hR : R = 0
  · rw [hR, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (le_trans (abs_nonneg δ) (le_max_left _ _))) (norm_nonneg u)) (norm_nonneg v))
      (norm_nonneg w)
  · have hR_pos : 0 < ‖R‖ := norm_pos_iff.mpr hR
    have hinner : inner ℝ R R = ‖R‖ ^ 2 := real_inner_self_eq_norm_sq R
    have hbound := riemannCurvatureTensor_abs_le_of_sectional_bounds hge hle p u v w R
    rw [CovariantDerivative.riemannCurvatureTensor_apply] at hbound
    change |inner ℝ R R| ≤ (112 / 3 : ℝ) * max |δ| |Δ| * ‖u‖ * ‖v‖ * ‖w‖ * ‖R‖ at hbound
    rw [hinner, abs_of_pos (pow_pos hR_pos 2), sq] at hbound
    exact le_of_mul_le_mul_right hbound hR_pos

/-- First-order bounded geometry implies a uniform bound on the Riemann curvature tensor `R`. -/
theorem HasBoundedFirstOrderGeometry.curvatureTensor_bound {δ Δ Λ : ℝ}
    (h : HasBoundedFirstOrderGeometry I M δ Δ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : M) (u v w : TangentSpace I p),
      ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v w‖ ≤
        C * ‖u‖ * ‖v‖ * ‖w‖ :=
  ⟨(112 / 3 : ℝ) * max |δ| |Δ|, by positivity,
    curvatureTensor_norm_le_of_sectional_bounds h.sectionalCurvature_ge h.sectionalCurvature_le⟩

/-- First-order bounded geometry implies `0`-bounded geometry (`HasKBoundedGeometry I M 0`). -/
theorem HasBoundedFirstOrderGeometry.hasKBoundedGeometry_zero {δ Δ Λ : ℝ}
    (h : HasBoundedFirstOrderGeometry I M δ Δ Λ) :
    RiemannianGeometry.HasKBoundedGeometry I M 0 := by
  refine ⟨h.injectivityRadius_pos, fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  rw [RiemannianGeometry.hasBoundedCurvatureDeriv_iff]
  obtain ⟨C, hC, hR⟩ := h.curvatureTensor_bound
  refine ⟨C, hC, fun x u v₁ v₂ v₃ _ hv₁ hv₂ hv₃ ↦ ?_⟩
  rw [CovariantDerivative.evalIteratedCurvatureDeriv_zero]
  refine (hR x v₁ v₂ v₃).trans ?_
  calc C * ‖v₁‖ * ‖v₂‖ * ‖v₃‖
      ≤ C * 1 * 1 * 1 := by gcongr
    _ = C := by ring

private theorem curvatureTensor_bound_of_unit_bound {C : ℝ}
    (hb : ∀ (x : M) (u : Fin 0 → TangentSpace I x) (v₁ v₂ v₃ : TangentSpace I x),
      (∀ i, ‖u i‖ ≤ 1) → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖v₃‖ ≤ 1 →
        ‖(CovariantDerivative.leviCivitaConnection I M).evalIteratedCurvatureDeriv
          0 x u v₁ v₂ v₃‖ ≤ C)
    (x : M) (v₁ v₂ v₃ : TangentSpace I x) :
    ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃‖ ≤
      C * ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := by
  by_cases h1 : v₁ = 0
  · simp [h1]
  by_cases h2 : v₂ = 0
  · simp [h2]
  by_cases h3 : v₃ = 0
  · simp [h3]
  have hp1 : 0 < ‖v₁‖ := norm_pos_iff.mpr h1
  have hp2 : 0 < ‖v₂‖ := norm_pos_iff.mpr h2
  have hp3 : 0 < ‖v₃‖ := norm_pos_iff.mpr h3
  have hu1 : ‖‖v₁‖⁻¹ • v₁‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp1.le), inv_mul_cancel₀ hp1.ne']
  have hu2 : ‖‖v₂‖⁻¹ • v₂‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp2.le), inv_mul_cancel₀ hp2.ne']
  have hu3 : ‖‖v₃‖⁻¹ • v₃‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp3.le), inv_mul_cancel₀ hp3.ne']
  have hunit := hb x Fin.elim0 (‖v₁‖⁻¹ • v₁) (‖v₂‖⁻¹ • v₂) (‖v₃‖⁻¹ • v₃)
    (fun i ↦ Fin.elim0 i) hu1 hu2 hu3
  rw [CovariantDerivative.evalIteratedCurvatureDeriv_zero] at hunit
  have hhom :
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (‖v₁‖⁻¹ • v₁) (‖v₂‖⁻¹ • v₂) (‖v₃‖⁻¹ • v₃) =
        (‖v₁‖ * ‖v₂‖ * ‖v₃‖)⁻¹ •
          (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃ := by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    congr 1
    field_simp [hp1.ne', hp2.ne', hp3.ne']
  rw [hhom, norm_smul, Real.norm_of_nonneg (by positivity)] at hunit
  have hmul : 0 < ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := mul_pos (mul_pos hp1 hp2) hp3
  rw [inv_mul_le_iff₀ hmul] at hunit
  calc ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃‖
      ≤ (‖v₁‖ * ‖v₂‖ * ‖v₃‖) * C := hunit
    _ = C * ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := by ring

/-- Every `k`-bounded Riemannian manifold (`HasKBoundedGeometry I M k`) has uniformly bounded
sectional curvature. -/
theorem HasKBoundedGeometry.exists_sectionalCurvature_bounds {k : ℕ}
    (h : RiemannianGeometry.HasKBoundedGeometry I M k) :
    ∃ δ Δ : ℝ,
      (∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v) ∧
      (∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) := by
  have hb0 := h.bounded_curvatureDeriv 0 (Nat.zero_le k)
  rw [RiemannianGeometry.hasBoundedCurvatureDeriv_iff] at hb0
  obtain ⟨C, _, hb⟩ := hb0
  have hR := curvatureTensor_bound_of_unit_bound hb
  refine ⟨-C, C, fun p u v huv ↦ ?_, fun p u v huv ↦ ?_⟩
  · have hu0 : u ≠ 0 := huv.ne_zero 0
    let a : ℝ := -(⟪u, v⟫_ℝ / ‖u‖ ^ 2)
    let v' : TangentSpace I p := v + a • u
    have huv' : LinearIndependent ℝ ![u, v'] := by
      rw [LinearIndependent.pair_iff] at huv ⊢
      intro s t hst
      have hst' : (s + t * a) • u + t • v = 0 := by
        calc (s + t * a) • u + t • v
            = s • u + t • (v + a • u) := by module
          _ = 0 := hst
      obtain ⟨hs', ht⟩ := huv (s + t * a) t hst'
      subst ht
      simp only [zero_mul, add_zero] at hs'
      exact ⟨hs', rfl⟩
    have hv'0 : v' ≠ 0 := huv'.ne_zero 1
    have horth : ⟪u, v'⟫_ℝ = 0 := by
      simp only [v', a, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
      field_simp [hu2]
      ring
    have hsec_eq :
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v =
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v' :=
      ((CovariantDerivative.leviCivitaConnection I M).sectionalCurvature_add_smul_right
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v a).symm
    have hdet : (Matrix.gram ℝ ![u, v']).det = ‖u‖ ^ 2 * ‖v'‖ ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, horth, zero_pow two_ne_zero, sub_zero,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hdet_pos : 0 < ‖u‖ ^ 2 * ‖v'‖ ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr hu0) 2) (pow_pos (norm_pos_iff.mpr hv'0) 2)
    have hnum_le :
        |⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v' v', u⟫_ℝ| ≤
          C * (‖u‖ ^ 2 * ‖v'‖ ^ 2) := by
      calc |⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v' v', u⟫_ℝ|
          ≤ ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v' v'‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (C * ‖u‖ * ‖v'‖ * ‖v'‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hR p u v' v') (norm_nonneg u)
        _ = C * (‖u‖ ^ 2 * ‖v'‖ ^ 2) := by ring
    rw [hsec_eq, CovariantDerivative.sectionalCurvature_apply, hdet, le_div_iff₀ hdet_pos]
    linarith [(abs_le.mp hnum_le).1]
  · have hu0 : u ≠ 0 := huv.ne_zero 0
    let a : ℝ := -(⟪u, v⟫_ℝ / ‖u‖ ^ 2)
    let v' : TangentSpace I p := v + a • u
    have huv' : LinearIndependent ℝ ![u, v'] := by
      rw [LinearIndependent.pair_iff] at huv ⊢
      intro s t hst
      have hst' : (s + t * a) • u + t • v = 0 := by
        calc (s + t * a) • u + t • v
            = s • u + t • (v + a • u) := by module
          _ = 0 := hst
      obtain ⟨hs', ht⟩ := huv (s + t * a) t hst'
      subst ht
      simp only [zero_mul, add_zero] at hs'
      exact ⟨hs', rfl⟩
    have hv'0 : v' ≠ 0 := huv'.ne_zero 1
    have horth : ⟪u, v'⟫_ℝ = 0 := by
      simp only [v', a, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
      field_simp [hu2]
      ring
    have hsec_eq :
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v =
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v' :=
      ((CovariantDerivative.leviCivitaConnection I M).sectionalCurvature_add_smul_right
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v a).symm
    have hdet : (Matrix.gram ℝ ![u, v']).det = ‖u‖ ^ 2 * ‖v'‖ ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, horth, zero_pow two_ne_zero, sub_zero,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hdet_pos : 0 < ‖u‖ ^ 2 * ‖v'‖ ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr hu0) 2) (pow_pos (norm_pos_iff.mpr hv'0) 2)
    have hnum_le :
        |⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v' v', u⟫_ℝ| ≤
          C * (‖u‖ ^ 2 * ‖v'‖ ^ 2) := by
      calc |⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v' v', u⟫_ℝ|
          ≤ ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor p u v' v'‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (C * ‖u‖ * ‖v'‖ * ‖v'‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hR p u v' v') (norm_nonneg u)
        _ = C * (‖u‖ ^ 2 * ‖v'‖ ^ 2) := by ring
    rw [hsec_eq, CovariantDerivative.sectionalCurvature_apply, hdet, div_le_iff₀ hdet_pos]
    linarith [(abs_le.mp hnum_le).2]

variable (I M)

/-- A smooth Riemannian manifold has **`(δ, Δ, Λ)`-weak bounded geometry** when its global
injectivity radius is strictly positive, its sectional curvatures lie in `[δ, Δ]`, and the
symmetrized first covariant curvature derivative satisfies
`‖(∇_x R)(y, x)y + (∇_y R)(y, x)x‖ ≤ 2 Λ ‖x‖² ‖y‖²`. -/
structure HasWeakBoundedGeometry (δ Δ Λ : ℝ) : Prop where
  /-- The global injectivity radius is strictly positive. -/
  injectivityRadius_pos : 0 < TauCeti.Manifold.injectivityRadius I M
  /-- Every tangent two-plane has sectional curvature at least `δ`. -/
  sectionalCurvature_ge :
    ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v
  /-- Every tangent two-plane has sectional curvature at most `Δ`. -/
  sectionalCurvature_le :
    ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ
  /-- Symmetrized first-order curvature-derivative bound
  `‖(∇_x R)(y, x)y + (∇_y R)(y, x)x‖ ≤ 2 Λ ‖x‖² ‖y‖²`. -/
  symmDerivCurvature_bound :
    ∀ (p : M) (x y : TangentSpace I p),
      ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
          (CovariantDerivative.leviCivitaConnection I M) p x y x y +
        (CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
          (CovariantDerivative.leviCivitaConnection I M) p y y x x‖ ≤
        2 * Λ * ‖x‖ ^ 2 * ‖y‖ ^ 2

/-- Unfolding equivalence for `HasWeakBoundedGeometry`. -/
theorem hasWeakBoundedGeometry_iff (δ Δ Λ : ℝ) :
    HasWeakBoundedGeometry I M δ Δ Λ ↔
      0 < TauCeti.Manifold.injectivityRadius I M ∧
      (∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v) ∧
      (∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) ∧
      (∀ (p : M) (x y : TangentSpace I p),
        ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
            (CovariantDerivative.leviCivitaConnection I M) p x y x y +
          (CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
            (CovariantDerivative.leviCivitaConnection I M) p y y x x‖ ≤
          2 * Λ * ‖x‖ ^ 2 * ‖y‖ ^ 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

variable {I M}

/-- Weakening the sectional curvature bounds and curvature-derivative bound preserves
`HasWeakBoundedGeometry`. -/
theorem HasWeakBoundedGeometry.mono {δ δ' Δ Δ' Λ Λ' : ℝ}
    (hδ : δ' ≤ δ) (hΔ : Δ ≤ Δ') (hΛ : Λ ≤ Λ')
    (h : HasWeakBoundedGeometry I M δ Δ Λ) :
    HasWeakBoundedGeometry I M δ' Δ' Λ' where
  injectivityRadius_pos := h.injectivityRadius_pos
  sectionalCurvature_ge p u v huv := hδ.trans (h.sectionalCurvature_ge p u v huv)
  sectionalCurvature_le p u v huv := (h.sectionalCurvature_le p u v huv).trans hΔ
  symmDerivCurvature_bound p x y := by
    refine (h.symmDerivCurvature_bound p x y).trans ?_
    have hnonneg : 0 ≤ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
    calc 2 * Λ * ‖x‖ ^ 2 * ‖y‖ ^ 2
        = Λ * (2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
      _ ≤ Λ' * (2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_right hΛ hnonneg
      _ = 2 * Λ' * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring

/-- Increasing `Λ` preserves `HasWeakBoundedGeometry`. -/
theorem HasWeakBoundedGeometry.mono_lambda {δ Δ Λ Λ' : ℝ} (hΛ : Λ ≤ Λ')
    (h : HasWeakBoundedGeometry I M δ Δ Λ) :
    HasWeakBoundedGeometry I M δ Δ Λ' :=
  h.mono le_rfl le_rfl hΛ

/-- Widening `[δ, Δ]` preserves `HasWeakBoundedGeometry`. -/
theorem HasWeakBoundedGeometry.mono_sectional {δ δ' Δ Δ' Λ : ℝ}
    (hδ : δ' ≤ δ) (hΔ : Δ ≤ Δ')
    (h : HasWeakBoundedGeometry I M δ Δ Λ) :
    HasWeakBoundedGeometry I M δ' Δ' Λ :=
  h.mono hδ hΔ le_rfl

/-- First-order `(δ, Δ, Λ)`-bounded geometry implies `(δ, Δ, Λ)`-weak bounded geometry. -/
theorem HasBoundedFirstOrderGeometry.to_hasWeakBoundedGeometry {δ Δ Λ : ℝ}
    (h : HasBoundedFirstOrderGeometry I M δ Δ Λ) :
    HasWeakBoundedGeometry I M δ Δ Λ where
  injectivityRadius_pos := h.injectivityRadius_pos
  sectionalCurvature_ge := h.sectionalCurvature_ge
  sectionalCurvature_le := h.sectionalCurvature_le
  symmDerivCurvature_bound p x y := by
    have h1 := h.derivCurvature_bound p x y x y
    have h2 := h.derivCurvature_bound p y y x x
    calc ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
            (CovariantDerivative.leviCivitaConnection I M) p x y x y +
          (CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
            (CovariantDerivative.leviCivitaConnection I M) p y y x x‖
        ≤ ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
            (CovariantDerivative.leviCivitaConnection I M) p x y x y‖ +
          ‖(CovariantDerivative.leviCivitaConnection I M).derivCurvatureTensor
            (CovariantDerivative.leviCivitaConnection I M) p y y x x‖ := norm_add_le _ _
      _ ≤ Λ * ‖x‖ * ‖y‖ * ‖x‖ * ‖y‖ + Λ * ‖y‖ * ‖y‖ * ‖x‖ * ‖x‖ := add_le_add h1 h2
      _ = 2 * Λ * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring

end FirstOrderAndWeak

/-! ### 3. Symmetric Spaces, Euclidean Witnesses, and Negative Counterexamples -/

section SymmetricAndEuclidean

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A locally symmetric Riemannian manifold with positive injectivity radius and sectional
curvatures in `[δ, Δ]` has `(δ, Δ, 0)`-bounded first-order geometry. -/
theorem hasBoundedFirstOrderGeometry_of_isLocallySymmetric {δ Δ : ℝ}
    (hloc : IsLocallySymmetric I M)
    (hinj : 0 < TauCeti.Manifold.injectivityRadius I M)
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) :
    HasBoundedFirstOrderGeometry I M δ Δ 0 where
  injectivityRadius_pos := hinj
  sectionalCurvature_ge := hge
  sectionalCurvature_le := hle
  derivCurvature_bound p v u w s := by
    have hp := (isLocallySymmetric_iff_derivCurvatureTensor_eq_zero I M).mp hloc p
    simp [hp]

/-- A locally symmetric Riemannian manifold with positive injectivity radius and sectional
curvatures in `[δ, Δ]` has `(δ, Δ, 0)`-weak bounded geometry. -/
theorem hasWeakBoundedGeometry_of_isLocallySymmetric {δ Δ : ℝ}
    (hloc : IsLocallySymmetric I M)
    (hinj : 0 < TauCeti.Manifold.injectivityRadius I M)
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) :
    HasWeakBoundedGeometry I M δ Δ 0 :=
  (hasBoundedFirstOrderGeometry_of_isLocallySymmetric hloc hinj hge hle).to_hasWeakBoundedGeometry

/-- A locally symmetric Riemannian manifold with positive injectivity radius and bounded sectional
curvature has `0`-bounded geometry (`RiemannianGeometry.HasKBoundedGeometry I M 0`). -/
theorem hasKBoundedGeometry_zero_of_isLocallySymmetric {δ Δ : ℝ}
    (hloc : IsLocallySymmetric I M)
    (hinj : 0 < TauCeti.Manifold.injectivityRadius I M)
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) :
    RiemannianGeometry.HasKBoundedGeometry I M 0 :=
  (hasBoundedFirstOrderGeometry_of_isLocallySymmetric
    hloc hinj hge hle).hasKBoundedGeometry_zero

/-- A globally symmetric Riemannian space with positive injectivity radius and sectional
curvatures in `[δ, Δ]` has `(δ, Δ, 0)`-bounded first-order geometry. -/
theorem hasBoundedFirstOrderGeometry_of_isRiemannianSymmetricSpace {δ Δ : ℝ}
    (hsym : PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace I M)
    (hinj : 0 < TauCeti.Manifold.injectivityRadius I M)
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) :
    HasBoundedFirstOrderGeometry I M δ Δ 0 :=
  hasBoundedFirstOrderGeometry_of_isLocallySymmetric
    (isLocallySymmetric_of_isRiemannianSymmetricSpace hsym) hinj hge hle

/-- A compact boundaryless globally symmetric Riemannian manifold with sectional curvatures in
`[δ, Δ]` automatically has `(δ, Δ, 0)`-bounded first-order geometry. -/
theorem hasBoundedFirstOrderGeometry_of_isRiemannianSymmetricSpace_of_compactSpace
    [I.Boundaryless] [IsRiemannianManifold I M] [CompactSpace M] {δ Δ : ℝ}
    (hsym : PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace I M)
    (hge : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      δ ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v)
    (hle : ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) p u v ≤ Δ) :
    HasBoundedFirstOrderGeometry I M δ Δ 0 :=
  hasBoundedFirstOrderGeometry_of_isRiemannianSymmetricSpace hsym
    TauCeti.Manifold.injectivityRadius_pos_of_compactSpace hge hle

/-- Euclidean space `ℝⁿ` has `(0, 0, 0)`-bounded first-order geometry for every dimension
`n : ℕ`. -/
theorem hasBoundedFirstOrderGeometry_euclideanSpace (n : ℕ) :
    HasBoundedFirstOrderGeometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) 0 0 0 := by
  refine hasBoundedFirstOrderGeometry_of_isLocallySymmetric
    (isLocallySymmetric_euclideanSpace n) ?_ ?_ ?_
  · rw [RiemannianGeometry.injectivityRadius_model_space_eq_top]
    exact ENNReal.zero_lt_top
  · intro p u v _
    rw [CovariantDerivative.sectionalCurvature_apply,
      RiemannianGeometry.curvatureTensor_leviCivita_model_space_eq_zero]
    simp
  · intro p u v _
    rw [CovariantDerivative.sectionalCurvature_apply,
      RiemannianGeometry.curvatureTensor_leviCivita_model_space_eq_zero]
    simp

/-- Euclidean space `ℝⁿ` has `(0, 0, 0)`-weak bounded geometry for every dimension `n : ℕ`. -/
theorem hasWeakBoundedGeometry_euclideanSpace (n : ℕ) :
    HasWeakBoundedGeometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) 0 0 0 :=
  (hasBoundedFirstOrderGeometry_euclideanSpace n).to_hasWeakBoundedGeometry

/-- Negative witness: `RiemannianGeometry.shrinkingBallsOpen` does not have
`(δ, Δ, Λ)`-bounded first-order geometry for any `δ, Δ, Λ`. -/
theorem not_hasBoundedFirstOrderGeometry_shrinkingBallsOpen (δ Δ Λ : ℝ) :
    ¬ HasBoundedFirstOrderGeometry
        𝓘(ℝ, ℝ) RiemannianGeometry.shrinkingBallsOpen δ Δ Λ := by
  intro h
  have hpos := h.injectivityRadius_pos
  rw [RiemannianGeometry.injectivityRadius_shrinkingBallsOpen_eq_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Negative witness: `RiemannianGeometry.shrinkingBallsOpen` does not have
`(δ, Δ, Λ)`-weak bounded geometry for any `δ, Δ, Λ`. -/
theorem not_hasWeakBoundedGeometry_shrinkingBallsOpen (δ Δ Λ : ℝ) :
    ¬ HasWeakBoundedGeometry
        𝓘(ℝ, ℝ) RiemannianGeometry.shrinkingBallsOpen δ Δ Λ := by
  intro h
  have hpos := h.injectivityRadius_pos
  rw [RiemannianGeometry.injectivityRadius_shrinkingBallsOpen_eq_zero] at hpos
  exact lt_irrefl 0 hpos

end SymmetricAndEuclidean

end Riemannian

end

end
