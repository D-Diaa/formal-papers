/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Product and Rescaled-Product Sectional Curvature

This module under standard Lean axioms develops the sectional curvature of Riemannian products `(M
× N, gM × gN)` and
one-factor rescaled products `(M × N, (ε • gM) × gN)` on genuine smooth finite-dimensional
Hausdorff Riemannian manifolds.

Given smooth Riemannian manifolds `(M, gM)` and `(N, gN)`, a point `p : M × N`, and tangent vectors
`u, v ∈ T_p (M × N)` with factor projections `(u₁, u₂)` and `(v₁, v₂)` under
`TauCeti.Manifold.tangentSpaceProdEquiv p`:

* The curvature numerator splits additively across factors:
  `⟪R^{M × N}(u, v) v, u⟫ = ⟪R^M(u₁, v₁) v₁, u₁⟫ + ⟪R^N(u₂, v₂) v₂, u₂⟫`.
* The `2 × 2` Gram determinant splits into the two factor Gram determinants plus a nonnegative
  cross term:
  `det Gram(u, v) = det Gram(u₁, v₁) + det Gram(u₂, v₂)`
  `+ (‖u₁‖²‖v₂‖² + ‖u₂‖²‖v₁‖² - 2⟪u₁, v₁⟫⟪u₂, v₂⟫)`.
* Consequently, the product sectional curvature is a weighted combination of the factor sectional
  curvatures with nonnegative extra denominator weight from the cross term:
  `K^{M × N}(u, v) = (K^M(u₁, v₁) det Gram(u₁, v₁)`
  `+ K^N(u₂, v₂) det Gram(u₂, v₂)) / det Gram(u, v)`.
* In particular, nonpositive (respectively nonnegative) sectional curvature is preserved by
  Riemannian products: if `K^M ≤ 0` and `K^N ≤ 0` at `p.1` and `p.2`, then `K^{M × N} ≤ 0` at `p`,
  and dually for `0 ≤ K`.
* For a one-factor rescaled product `(ε • gM) × gN` (`ε > 0`), the curvature numerator scales to
  `ε ⟪R^M(u₁, v₁) v₁, u₁⟫ + ⟪R^N(u₂, v₂) v₂, u₂⟫` while the Gram determinant is
  `ε² det Gram_M(u₁, v₁) + ε (‖u₁‖²‖v₂‖² + ‖u₂‖²‖v₁‖² - 2⟪u₁,v₁⟫⟪u₂,v₂⟫) + det Gram_N(u₂, v₂)`.
  Hence nonpositive (and nonnegative) sectional curvature is preserved for every `ε > 0`, and
  whenever `u₂, v₂` are linearly independent in `T_{p.2} N`, the sectional curvature of
  `(ε • gM) × gN` on `(u, v)` converges to `K^N(u₂, v₂)` as `ε → 0⁺`.

Concrete `[Nontrivial]` manifold witnesses are included on the hyperbolic product
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) × UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`
(`ℍ² × ℍ³`, where `K ≤ 0` on the product and `K^{ℍ²(ε) × ℍ³}(u, v) → -1` as `ε → 0⁺` for every
`u, v` with linearly independent `ℍ³`-projections) and on the flat Euclidean product
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` (`K = 0`).

## Main declarations

* `TauCeti.Manifold.inner_curvatureTensor_leviCivitaConnection_prod`:
  additive splitting of `⟪R^{M × N}(u, v) v, u⟫`.
* `TauCeti.Manifold.det_gram_tangentSpace_prod_cross_nonneg`,
  `TauCeti.Manifold.det_gram_tangentSpace_prod`:
  exact Gram determinant identity on `T_p (M × N)` and nonnegativity of the cross term.
* `TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram`,
  `TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod`:
  exact product sectional curvature formulas.
* `TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod_nonpos`,
  `TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod_nonneg`:
  preservation of nonpositive and nonnegative sectional curvature under Riemannian products.
* `Bundle.ContMDiffRiemannianMetric.sectionalCurvature`:
  sectional curvature of a smooth Riemannian metric via its Levi-Civita connection (with
  `sectionalCurvature_def` and `sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection`).
* `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_prodTangentSpace`,
  `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_prodTangentSpace_nonpos`,
  `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_prodTangentSpace_nonneg`:
  bundled-metric product sectional curvature formula and sign preservation.
* `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_rescale_prodTangentSpace`,
  `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_rescale_prodTangentSpace_nonpos`,
  `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_rescale_prodTangentSpace_nonneg`,
  `Bundle.ContMDiffRiemannianMetric.tendsto_sectionalCurvature_rescale_prodTangentSpace`:
  exact formula, sign preservation, and `ε → 0⁺` convergence to `K^N(u₂, v₂)` for
  `(ε • gM) × gN`.
* `TauCeti.Manifold.hyperbolic_prod_sectionalCurvature_nonpos_witness`,
  `TauCeti.Manifold.hyperbolic_prod_rescale_tendsto_neg_one_witness`,
  `TauCeti.Manifold.exists_hyperbolic_prod_rescale_tendsto_neg_one_witness`,
  `TauCeti.Manifold.euclidean_prod_sectionalCurvature_zero_witness`:
  concrete `[Nontrivial]` manifold witnesses on `ℍ² × ℍ³` and `ℝ² × ℝ²`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Matrix Set
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

namespace TauCeti.Manifold

/-! ### Curvature numerator, Gram determinant, and product sectional curvature -/

section ProductCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- On a Riemannian product `M × N`, the sectional-curvature numerator splits additively into the
sum of the factor curvature numerators. -/
theorem inner_curvatureTensor_leviCivitaConnection_prod (p : M × N)
    (u v : TangentSpace (I.prod J) p) :
    inner ℝ ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p u v v) u =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p v).1) (tangentSpaceProdEquiv p u).1 +
        inner ℝ ((leviCivitaConnection J N).curvatureTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p v).2) (tangentSpaceProdEquiv p u).2 := by
  rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- The cross term `‖u₁‖²‖v₂‖² + ‖u₂‖²‖v₁‖² - 2⟪u₁, v₁⟫⟪u₂, v₂⟫` in the product Gram determinant is
always nonnegative. -/
theorem det_gram_tangentSpace_prod_cross_nonneg (p : M × N)
    (u v : TangentSpace (I.prod J) p) :
    0 ≤ ‖(tangentSpaceProdEquiv p u).1‖ ^ 2 * ‖(tangentSpaceProdEquiv p v).2‖ ^ 2 +
        ‖(tangentSpaceProdEquiv p u).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p v).1‖ ^ 2 -
        2 * inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  set u₁ := (tangentSpaceProdEquiv p u).1
  set u₂ := (tangentSpaceProdEquiv p u).2
  set v₁ := (tangentSpaceProdEquiv p v).1
  set v₂ := (tangentSpaceProdEquiv p v).2
  have h1 : |inner ℝ u₁ v₁| ≤ ‖u₁‖ * ‖v₁‖ := abs_real_inner_le_norm u₁ v₁
  have h2 : |inner ℝ u₂ v₂| ≤ ‖u₂‖ * ‖v₂‖ := abs_real_inner_le_norm u₂ v₂
  have hprod : inner ℝ u₁ v₁ * inner ℝ u₂ v₂ ≤ ‖u₁‖ * ‖v₁‖ * (‖u₂‖ * ‖v₂‖) := by
    calc inner ℝ u₁ v₁ * inner ℝ u₂ v₂
        ≤ |inner ℝ u₁ v₁ * inner ℝ u₂ v₂| := le_abs_self _
      _ = |inner ℝ u₁ v₁| * |inner ℝ u₂ v₂| := abs_mul _ _
      _ ≤ (‖u₁‖ * ‖v₁‖) * (‖u₂‖ * ‖v₂‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq : 0 ≤ (‖u₁‖ * ‖v₂‖ - ‖u₂‖ * ‖v₁‖) ^ 2 := sq_nonneg _
  nlinarith

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Exact Gram determinant formula on the tangent space of a Riemannian product: it equals the sum
of the two factor Gram determinants plus the nonnegative cross term
`‖u₁‖²‖v₂‖² + ‖u₂‖²‖v₁‖² - 2⟪u₁, v₁⟫⟪u₂, v₂⟫`. -/
theorem det_gram_tangentSpace_prod (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (Matrix.gram ℝ ![u, v]).det =
      (Matrix.gram ℝ ![(tangentSpaceProdEquiv p u).1, (tangentSpaceProdEquiv p v).1]).det +
        (Matrix.gram ℝ ![(tangentSpaceProdEquiv p u).2, (tangentSpaceProdEquiv p v).2]).det +
        (‖(tangentSpaceProdEquiv p u).1‖ ^ 2 * ‖(tangentSpaceProdEquiv p v).2‖ ^ 2 +
          ‖(tangentSpaceProdEquiv p u).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p v).1‖ ^ 2 -
          2 * inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 *
            inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2) := by
  rw [Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two,
    inner_tangentSpace_prod, inner_tangentSpace_prod, inner_tangentSpace_prod]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- The product sectional curvature numerator divided by the product Gram determinant splits into
the sum of the factor curvature numerators over the product Gram determinant. -/
theorem sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram (p : M × N)
    (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p u v =
      (inner ℝ ((leviCivitaConnection I M).curvatureTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p v).1) (tangentSpaceProdEquiv p u).1 +
        inner ℝ ((leviCivitaConnection J N).curvatureTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p v).2) (tangentSpaceProdEquiv p u).2) /
        (Matrix.gram ℝ ![u, v]).det := by
  rw [sectionalCurvature_apply, inner_curvatureTensor_leviCivitaConnection_prod]

/-- On any Riemannian manifold, the curvature numerator equals the sectional curvature times the
Gram determinant, including on linearly dependent pairs (where both sides vanish). -/
private theorem inner_curvatureTensor_eq_sectionalCurvature_mul_det_gram
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun x : M₀ ↦ TangentSpace I₀ x)]
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x : M₀ ↦ TangentSpace I₀ x)]
    (x : M₀) (u v : TangentSpace I₀ x) :
    inner ℝ ((leviCivitaConnection I₀ M₀).curvatureTensor x u v v) u =
      (leviCivitaConnection I₀ M₀).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I₀) x u v *
        (Matrix.gram ℝ ![u, v]).det := by
  by_cases huv : LinearIndependent ℝ ![u, v]
  · have hdet : (Matrix.gram ℝ ![u, v]).det ≠ 0 :=
      Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv
    rw [sectionalCurvature_apply, div_mul_cancel₀ _ hdet]
  · have hdet : (Matrix.gram ℝ ![u, v]).det = 0 :=
      not_not.mp (Matrix.det_gram_ne_zero_iff_linearIndependent.not.mpr huv)
    rw [hdet, mul_zero]
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨c, hc⟩ := not_forall.mp ((LinearIndependent.pair_iff' hu).not.mp huv)
      rw [← not_not.mp hc]
      simp [(leviCivitaConnection I₀ M₀).curvatureTensor_self]

/-- **Product sectional curvature formula**: the sectional curvature of `M × N` on `(u, v)` is the
Gram-determinant-weighted combination of the factor sectional curvatures divided by the product
Gram determinant. -/
theorem sectionalCurvature_leviCivitaConnection_prod (p : M × N)
    (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p u v =
      ((leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) p.1
            (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 *
          (Matrix.gram ℝ ![(tangentSpaceProdEquiv p u).1, (tangentSpaceProdEquiv p v).1]).det +
        (leviCivitaConnection J N).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection J) p.2
            (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 *
          (Matrix.gram ℝ ![(tangentSpaceProdEquiv p u).2, (tangentSpaceProdEquiv p v).2]).det) /
        (Matrix.gram ℝ ![u, v]).det := by
  rw [sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram,
    inner_curvatureTensor_eq_sectionalCurvature_mul_det_gram,
    inner_curvatureTensor_eq_sectionalCurvature_mul_det_gram]

/-- On any smooth Riemannian manifold, nonpositive sectional curvature on all linearly independent
pairs at `x` implies every curvature numerator at `x` is nonpositive. -/
private theorem inner_curvatureTensor_nonpos_of_sectionalCurvature_nonpos
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun x : M₀ ↦ TangentSpace I₀ x)]
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x : M₀ ↦ TangentSpace I₀ x)]
    {x : M₀}
    (hK : ∀ u v : TangentSpace I₀ x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I₀ M₀).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I₀) x u v ≤ 0)
    (u v : TangentSpace I₀ x) :
    inner ℝ ((leviCivitaConnection I₀ M₀).curvatureTensor x u v v) u ≤ 0 := by
  have h := (CovariantDerivative.forall_sectionalCurvature_le_iff
    (leviCivitaConnection I₀ M₀) (isMetricCompatible_leviCivitaConnection I₀) x 0).mp hK u v
  simpa only [zero_mul] using h

/-- On any smooth Riemannian manifold, nonnegative sectional curvature on all linearly independent
pairs at `x` implies every curvature numerator at `x` is nonnegative. -/
private theorem inner_curvatureTensor_nonneg_of_sectionalCurvature_nonneg
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun x : M₀ ↦ TangentSpace I₀ x)]
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x : M₀ ↦ TangentSpace I₀ x)]
    {x : M₀}
    (hK : ∀ u v : TangentSpace I₀ x, LinearIndependent ℝ ![u, v] →
      0 ≤ (leviCivitaConnection I₀ M₀).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I₀) x u v)
    (u v : TangentSpace I₀ x) :
    0 ≤ inner ℝ ((leviCivitaConnection I₀ M₀).curvatureTensor x u v v) u := by
  have h := (CovariantDerivative.forall_le_sectionalCurvature_fixed_iff
    (leviCivitaConnection I₀ M₀) (isMetricCompatible_leviCivitaConnection I₀) x v 0).mp
    (fun w hw ↦ hK w v hw) u
  simpa only [zero_mul] using h

/-- Nonnegativity of the `2 × 2` real Gram determinant. -/
private theorem det_gram_fin_two_nonneg {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u v : V) : 0 ≤ (Matrix.gram ℝ ![u, v]).det := by
  rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcs : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have hsq : inner ℝ u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  nlinarith

/-- **Nonpositive sectional curvature of Riemannian products**: if `M` and `N` have nonpositive
sectional curvature at `p.1` and `p.2`, then `M × N` has nonpositive sectional curvature at `p`. -/
theorem sectionalCurvature_leviCivitaConnection_prod_nonpos (p : M × N)
    (hM : ∀ u₁ v₁ : TangentSpace I p.1, LinearIndependent ℝ ![u₁, v₁] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p.1 u₁ v₁ ≤ 0)
    (hN : ∀ u₂ v₂ : TangentSpace J p.2, LinearIndependent ℝ ![u₂, v₂] →
      (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) p.2 u₂ v₂ ≤ 0)
    (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p u v ≤ 0 := by
  rw [sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram]
  have hnum :
      inner ℝ ((leviCivitaConnection I M).curvatureTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p v).1) (tangentSpaceProdEquiv p u).1 +
        inner ℝ ((leviCivitaConnection J N).curvatureTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p v).2) (tangentSpaceProdEquiv p u).2 ≤ 0 :=
    add_nonpos
      (inner_curvatureTensor_nonpos_of_sectionalCurvature_nonpos hM _ _)
      (inner_curvatureTensor_nonpos_of_sectionalCurvature_nonpos hN _ _)
  exact div_nonpos_of_nonpos_of_nonneg hnum (det_gram_fin_two_nonneg u v)

/-- **Nonnegative sectional curvature of Riemannian products**: if `M` and `N` have nonnegative
sectional curvature at `p.1` and `p.2`, then `M × N` has nonnegative sectional curvature at `p`. -/
theorem sectionalCurvature_leviCivitaConnection_prod_nonneg (p : M × N)
    (hM : ∀ u₁ v₁ : TangentSpace I p.1, LinearIndependent ℝ ![u₁, v₁] →
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p.1 u₁ v₁)
    (hN : ∀ u₂ v₂ : TangentSpace J p.2, LinearIndependent ℝ ![u₂, v₂] →
      0 ≤ (leviCivitaConnection J N).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) p.2 u₂ v₂)
    (u v : TangentSpace (I.prod J) p) :
    0 ≤ (leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p u v := by
  rw [sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram]
  have hnum :
      0 ≤ inner ℝ ((leviCivitaConnection I M).curvatureTensor p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p v).1) (tangentSpaceProdEquiv p u).1 +
        inner ℝ ((leviCivitaConnection J N).curvatureTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p v).2) (tangentSpaceProdEquiv p u).2 :=
    add_nonneg
      (inner_curvatureTensor_nonneg_of_sectionalCurvature_nonneg hM _ _)
      (inner_curvatureTensor_nonneg_of_sectionalCurvature_nonneg hN _ _)
  exact div_nonneg hnum (det_gram_fin_two_nonneg u v)

end ProductCurvature

end TauCeti.Manifold

/-! ### Bundled smooth metrics: products and one-factor rescaled products -/

namespace Bundle.ContMDiffRiemannianMetric

section BundledSectional

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The sectional curvature of a smooth Riemannian metric `g` on a pair of tangent vectors `u, v`
at `x`, defined via its Levi-Civita connection with `g` installed as the fibre metric. -/
def sectionalCurvature (x : M) (u v : TangentSpace I x) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v

/-- Definitional unfolding of `Bundle.ContMDiffRiemannianMetric.sectionalCurvature`. -/
theorem sectionalCurvature_def (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature x u v =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) := by
  rfl

/-- If the installed `RiemannianBundle` instance has metric `g`, then `g.sectionalCurvature` agrees
with the sectional curvature of `leviCivitaConnection I M`. -/
theorem sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature x u v =
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v := by
  obtain ⟨_⟩ := inst
  subst hg
  rfl

/-- Constant positive rescaling scales `g.sectionalCurvature` by `c⁻¹`. -/
@[simp]
theorem sectionalCurvature_rescale_const {c : ℝ} (hc : 0 < c) (x : M) (u v : TangentSpace I x) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).sectionalCurvature x u v =
      c⁻¹ * g.sectionalCurvature x u v :=
  sectionalCurvature_leviCivitaConnection_rescale_const g hc x u v

end BundledSectional

section BundledProdAndRescale

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- Helper identifying the sectional curvature of `g₁.prodTangentSpace g₂` with the sectional
curvature of the Levi-Civita connection under the installed product `RiemannianBundle` instance. -/
private theorem sectionalCurvature_prodTangentSpace_eq_leviCivita
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (g₁.prodTangentSpace g₂).sectionalCurvature p u v =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
       (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)).sectionalCurvature
         (CovariantDerivative.isMetricCompatible_leviCivitaConnection (I.prod J)) p u v) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  exact sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
    (g₁.prodTangentSpace g₂)
    (TauCeti.Manifold.riemannianBundleProd_g.trans (prodTangentSpace_toRiemannianMetric g₁ g₂).symm)
    p u v

/-- **Product sectional curvature for bundled smooth metrics**: `g₁ × g₂` has sectional curvature
given by the Gram-weighted combination of `g₁` and `g₂`. -/
theorem sectionalCurvature_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (g₁.prodTangentSpace g₂).sectionalCurvature p u v =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
       (g₁.sectionalCurvature p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 *
          (Matrix.gram ℝ ![(TauCeti.Manifold.tangentSpaceProdEquiv p u).1,
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1]).det +
        g₂.sectionalCurvature p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 *
          (Matrix.gram ℝ ![(TauCeti.Manifold.tangentSpaceProdEquiv p u).2,
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).2]).det) /
        (Matrix.gram ℝ ![u, v]).det) := by
  rw [sectionalCurvature_prodTangentSpace_eq_leviCivita]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  rw [TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod,
    sectionalCurvature_def, sectionalCurvature_def]

/-- **Nonpositive sectional curvature of a bundled product metric**: if `g₁` and `g₂` have
nonpositive sectional curvature at `p.1` and `p.2`, then `g₁.prodTangentSpace g₂` has nonpositive
sectional curvature at `p`. -/
theorem sectionalCurvature_prodTangentSpace_nonpos
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N)
    (h₁ : ∀ u₁ v₁ : TangentSpace I p.1, LinearIndependent ℝ ![u₁, v₁] →
      g₁.sectionalCurvature p.1 u₁ v₁ ≤ 0)
    (h₂ : ∀ u₂ v₂ : TangentSpace J p.2, LinearIndependent ℝ ![u₂, v₂] →
      g₂.sectionalCurvature p.2 u₂ v₂ ≤ 0)
    (u v : TangentSpace (I.prod J) p) :
    (g₁.prodTangentSpace g₂).sectionalCurvature p u v ≤ 0 := by
  rw [sectionalCurvature_prodTangentSpace_eq_leviCivita]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  exact TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod_nonpos p h₁ h₂ u v

/-- **Nonnegative sectional curvature of a bundled product metric**: if `g₁` and `g₂` have
nonnegative sectional curvature at `p.1` and `p.2`, then `g₁.prodTangentSpace g₂` has nonnegative
sectional curvature at `p`. -/
theorem sectionalCurvature_prodTangentSpace_nonneg
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N)
    (h₁ : ∀ u₁ v₁ : TangentSpace I p.1, LinearIndependent ℝ ![u₁, v₁] →
      0 ≤ g₁.sectionalCurvature p.1 u₁ v₁)
    (h₂ : ∀ u₂ v₂ : TangentSpace J p.2, LinearIndependent ℝ ![u₂, v₂] →
      0 ≤ g₂.sectionalCurvature p.2 u₂ v₂)
    (u v : TangentSpace (I.prod J) p) :
    0 ≤ (g₁.prodTangentSpace g₂).sectionalCurvature p u v := by
  rw [sectionalCurvature_prodTangentSpace_eq_leviCivita]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  exact TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod_nonneg p h₁ h₂ u v

/-- **Closed-form sectional curvature of a one-factor rescaled product `(ε • gM) × gN`**:
for `ε > 0`, the numerator is `ε ⟪R^M(u₁, v₁) v₁, u₁⟫ + ⟪R^N(u₂, v₂) v₂, u₂⟫` and the denominator
is `ε² det Gram_M(u₁, v₁) + ε (‖u₁‖²‖v₂‖² + ‖u₂‖²‖v₁‖² - 2⟪u₁, v₁⟫⟪u₂, v₂⟫) + det Gram_N(u₂, v₂)`,
all evaluated with respect to the unrescaled metrics `gM` and `gN`. -/
theorem sectionalCurvature_rescale_prodTangentSpace
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gN : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {ε : ℝ} (hε : 0 < ε) (p : M × N) (u v : TangentSpace (I.prod J) p) :
    ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace gN).sectionalCurvature
        p u v =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
       let u₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
       let u₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
       let v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
       let v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
       (ε * Inner.inner ℝ
            ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1 u₁ v₁ v₁) u₁ +
          Inner.inner ℝ
            ((CovariantDerivative.leviCivitaConnection J N).curvatureTensor p.2 u₂ v₂ v₂) u₂) /
        (ε ^ 2 * (Matrix.gram ℝ ![u₁, v₁]).det +
          ε * (‖u₁‖ ^ 2 * ‖v₂‖ ^ 2 + ‖u₂‖ ^ 2 * ‖v₁‖ ^ 2 -
            2 * Inner.inner ℝ u₁ v₁ * Inner.inner ℝ u₂ v₂) +
          (Matrix.gram ℝ ![u₂, v₂]).det)) := by
  set gε := gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε
  set u₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
  set u₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  -- First express the curvature of `gε × gN` via the product formula with `gε` and `gN` installed.
  have hprod :
      (gε.prodTangentSpace gN).sectionalCurvature p u v =
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
         let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
         (Inner.inner ℝ
              ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1 u₁ v₁ v₁) u₁ +
            Inner.inner ℝ
              ((CovariantDerivative.leviCivitaConnection J N).curvatureTensor p.2 u₂ v₂ v₂) u₂) /
          (Matrix.gram ℝ ![u, v]).det) := by
    rw [sectionalCurvature_prodTangentSpace_eq_leviCivita]
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
    exact TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram p u v
  rw [hprod]
  -- Simplify the `gε` numerator: the `(1, 3)` curvature tensor is invariant under constant scaling,
  -- while the inner product scales by `ε`.
  have hnum :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
       Inner.inner ℝ
         ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1 u₁ v₁ v₁) u₁) =
      ε * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
        Inner.inner ℝ
          ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1 u₁ v₁ v₁) u₁) := by
    have hcurv := curvatureTensor_leviCivitaConnection_rescale_const gM hε p.1
    change gε.inner p.1
      ((let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1) u₁ v₁ v₁) u₁ =
      ε * gM.inner p.1
      ((let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1) u₁ v₁ v₁) u₁
    rw [hcurv, rescale_inner]
  -- Simplify the Gram determinant of `gε × gN` in terms of `gM` and `gN`.
  have hden :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
       (Matrix.gram ℝ ![u, v]).det) =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
       ε ^ 2 * (Matrix.gram ℝ ![u₁, v₁]).det +
         ε * (‖u₁‖ ^ 2 * ‖v₂‖ ^ 2 + ‖u₂‖ ^ 2 * ‖v₁‖ ^ 2 -
           2 * Inner.inner ℝ u₁ v₁ * Inner.inner ℝ u₂ v₂) +
         (Matrix.gram ℝ ![u₂, v₂]).det) := by
    have hinner (a b : TangentSpace I p.1) :
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
         Inner.inner ℝ a b) =
        ε * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
         Inner.inner ℝ a b) := by
      rw [inner_riemannianBundle, inner_riemannianBundle, rescale_inner]
    have hnorm (a : TangentSpace I p.1) :
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
         ‖a‖ ^ 2) =
        ε * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
         ‖a‖ ^ 2) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
      rw [← real_inner_self_eq_norm_sq]
      change gε.inner p.1 a a = _
      rw [rescale_inner]
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
      rw [← real_inner_self_eq_norm_sq]
      rfl
    have hdetM :
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
         (Matrix.gram ℝ ![u₁, v₁]).det) =
        ε ^ 2 * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
         (Matrix.gram ℝ ![u₁, v₁]).det) := by
      have h1 : (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
          (Matrix.gram ℝ ![u₁, v₁]).det) =
          (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
           Inner.inner ℝ u₁ u₁ * Inner.inner ℝ v₁ v₁ - Inner.inner ℝ u₁ v₁ ^ 2) := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
        exact Matrix.real_det_gram_fin_two u₁ v₁
      have h2 : (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
          (Matrix.gram ℝ ![u₁, v₁]).det) =
          (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
           Inner.inner ℝ u₁ u₁ * Inner.inner ℝ v₁ v₁ - Inner.inner ℝ u₁ v₁ ^ 2) := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
        exact Matrix.real_det_gram_fin_two u₁ v₁
      rw [h1, h2]
      dsimp only
      rw [hinner u₁ u₁, hinner v₁ v₁, hinner u₁ v₁]
      ring
    have hsplit :
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
         let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
         (Matrix.gram ℝ ![u, v]).det) =
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
         let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
         (Matrix.gram ℝ ![u₁, v₁]).det + (Matrix.gram ℝ ![u₂, v₂]).det +
           (‖u₁‖ ^ 2 * ‖v₂‖ ^ 2 + ‖u₂‖ ^ 2 * ‖v₁‖ ^ 2 -
             2 * Inner.inner ℝ u₁ v₁ * Inner.inner ℝ u₂ v₂)) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gε.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
      exact TauCeti.Manifold.det_gram_tangentSpace_prod p u v
    rw [hsplit]
    dsimp only
    rw [hdetM, hnorm u₁, hnorm v₁, hinner u₁ v₁]
    ring
  exact congrArg₂ (· / ·) (congrArg₂ (· + ·) hnum rfl) hden

/-- **Nonpositive sectional curvature of a rescaled product `(ε • gM) × gN`**: if `gM` and `gN`
have nonpositive sectional curvature at `p.1` and `p.2`, then `(ε • gM) × gN` has nonpositive
sectional curvature at `p` for every `ε > 0`. -/
theorem sectionalCurvature_rescale_prodTangentSpace_nonpos
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gN : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {ε : ℝ} (hε : 0 < ε) (p : M × N)
    (hM : ∀ u₁ v₁ : TangentSpace I p.1, LinearIndependent ℝ ![u₁, v₁] →
      gM.sectionalCurvature p.1 u₁ v₁ ≤ 0)
    (hN : ∀ u₂ v₂ : TangentSpace J p.2, LinearIndependent ℝ ![u₂, v₂] →
      gN.sectionalCurvature p.2 u₂ v₂ ≤ 0)
    (u v : TangentSpace (I.prod J) p) :
    ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace gN).sectionalCurvature
        p u v ≤ 0 := by
  refine sectionalCurvature_prodTangentSpace_nonpos _ gN p (fun u₁ v₁ huv₁ ↦ ?_) hN u v
  rw [sectionalCurvature_rescale_const gM hε]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) (hM u₁ v₁ huv₁)

/-- **Nonnegative sectional curvature of a rescaled product `(ε • gM) × gN`**: if `gM` and `gN`
have nonnegative sectional curvature at `p.1` and `p.2`, then `(ε • gM) × gN` has nonnegative
sectional curvature at `p` for every `ε > 0`. -/
theorem sectionalCurvature_rescale_prodTangentSpace_nonneg
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gN : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {ε : ℝ} (hε : 0 < ε) (p : M × N)
    (hM : ∀ u₁ v₁ : TangentSpace I p.1, LinearIndependent ℝ ![u₁, v₁] →
      0 ≤ gM.sectionalCurvature p.1 u₁ v₁)
    (hN : ∀ u₂ v₂ : TangentSpace J p.2, LinearIndependent ℝ ![u₂, v₂] →
      0 ≤ gN.sectionalCurvature p.2 u₂ v₂)
    (u v : TangentSpace (I.prod J) p) :
    0 ≤ ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace gN).sectionalCurvature
        p u v := by
  refine sectionalCurvature_prodTangentSpace_nonneg _ gN p (fun u₁ v₁ huv₁ ↦ ?_) hN u v
  rw [sectionalCurvature_rescale_const gM hε]
  exact mul_nonneg (inv_nonneg.mpr hε.le) (hM u₁ v₁ huv₁)

/-- **Rescaled-product sectional curvature limit (`ε → 0⁺`)**: if the `N`-projections `u₂, v₂` of
`u, v ∈ T_p (M × N)` are linearly independent in `T_{p.2} N`, then the sectional curvature of
`(ε • gM) × gN` on `(u, v)` converges to `gN.sectionalCurvature p.2 u₂ v₂` as `ε → 0⁺`. -/
theorem tendsto_sectionalCurvature_rescale_prodTangentSpace
    (gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gN : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N) (u v : TangentSpace (I.prod J) p)
    (huv₂ : LinearIndependent ℝ ![(TauCeti.Manifold.tangentSpaceProdEquiv p u).2,
      (TauCeti.Manifold.tangentSpaceProdEquiv p v).2]) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace
            gN).sectionalCurvature p u v
        else 0)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (gN.sectionalCurvature p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.toRiemannianMetric⟩
  set u₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
  set u₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  set aM : ℝ := Inner.inner ℝ
    ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor p.1 u₁ v₁ v₁) u₁
  set aN : ℝ := Inner.inner ℝ
    ((CovariantDerivative.leviCivitaConnection J N).curvatureTensor p.2 u₂ v₂ v₂) u₂
  set dM : ℝ := (Matrix.gram ℝ ![u₁, v₁]).det
  set dN : ℝ := (Matrix.gram ℝ ![u₂, v₂]).det
  set cMN : ℝ :=
    ‖u₁‖ ^ 2 * ‖v₂‖ ^ 2 + ‖u₂‖ ^ 2 * ‖v₁‖ ^ 2 - 2 * Inner.inner ℝ u₁ v₁ * Inner.inner ℝ u₂ v₂
  have hdN_ne : dN ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv₂
  -- On `Ioi 0`, the function agrees with `(ε * aM + aN) / (ε^2 * dM + ε * cMN + dN)`.
  have heq :
      (fun ε : ℝ ↦ (ε * aM + aN) / (ε ^ 2 * dM + ε * cMN + dN)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace
            gN).sectionalCurvature p u v
        else 0) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    simp only [hε', ↓reduceDIte]
    exact (sectionalCurvature_rescale_prodTangentSpace gM gN hε' p u v).symm
  refine Tendsto.congr' heq ?_
  have hnum : Tendsto (fun ε : ℝ ↦ ε * aM + aN) (nhdsWithin 0 (Ioi 0)) (𝓝 aN) := by
    have hc : Continuous (fun ε : ℝ ↦ ε * aM + aN) := by fun_prop
    simpa only [zero_mul, zero_add] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ε : ℝ ↦ ε ^ 2 * dM + ε * cMN + dN) (nhdsWithin 0 (Ioi 0)) (𝓝 dN) := by
    have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 * dM + ε * cMN + dN) := by fun_prop
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : gN.sectionalCurvature p.2 u₂ v₂ = aN / dN := by
    rw [sectionalCurvature_def, CovariantDerivative.sectionalCurvature_apply]
  rw [hlim]
  exact hnum.div hden hdN_ne

end BundledProdAndRescale

end Bundle.ContMDiffRiemannianMetric

/-! ### Concrete `[Nontrivial]` manifold witnesses -/

namespace TauCeti.Manifold

section Witnesses

/-- Concrete `[Nontrivial]` hyperbolic product witness on `ℍ² × ℍ³`: using the upper half-space
models `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` and `UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`,
every tangent pair `(u, v)` on `ℍ² × ℍ³` has nonpositive sectional curvature. -/
theorem hyperbolic_prod_sectionalCurvature_nonpos_witness
    (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) × UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    (u v : TangentSpace
      (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).prod
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) p) :
    (leviCivitaConnection
        (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).prod
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ×
          UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection _) p u v ≤ 0 := by
  refine sectionalCurvature_leviCivitaConnection_prod_nonpos p (fun u₁ v₁ huv₁ ↦ ?_)
    (fun u₂ v₂ huv₂ ↦ ?_) u v
  · rw [(UpperHalfSpace.hasConstantSectionalCurvature
      (E := EuclideanSpace ℝ (Fin 1))).hasSectionalCurvatureAt p.1 |>.sectionalCurvature_eq
      u₁ v₁ huv₁]
    norm_num
  · rw [(UpperHalfSpace.hasConstantSectionalCurvature
      (E := EuclideanSpace ℝ (Fin 2))).hasSectionalCurvatureAt p.2 |>.sectionalCurvature_eq
      u₂ v₂ huv₂]
    norm_num

/-- Concrete `[Nontrivial]` rescaled hyperbolic product limit witness on `ℍ²(ε) × ℍ³`: for any
tangent pair `(u, v)` whose `ℍ³`-projections are linearly independent, the sectional curvature of
`(ε • g_{ℍ²}) × g_{ℍ³}` on `(u, v)` is nonpositive for every `ε > 0` and converges to `-1` as
`ε → 0⁺`. -/
theorem hyperbolic_prod_rescale_tendsto_neg_one_witness
    (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) × UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    (u v : TangentSpace
      (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).prod
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) p)
    (huv₂ : LinearIndependent ℝ ![(tangentSpaceProdEquiv p u).2, (tangentSpaceProdEquiv p v).2]) :
    let gM := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 1))).ofLE le_top
    let gN := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 2))).ofLE le_top
    (∀ (ε : ℝ) (hε : 0 < ε),
      ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace gN).sectionalCurvature
        p u v ≤ 0) ∧
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then
          ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace
            gN).sectionalCurvature p u v
        else 0)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (-1 : ℝ)) := by
  intro gM gN
  have hgM : ∀ u₁ v₁ : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) p.1,
      LinearIndependent ℝ ![u₁, v₁] → gM.sectionalCurvature p.1 u₁ v₁ = -1 := by
    intro u₁ v₁ huv₁
    rw [ContMDiffRiemannianMetric.sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection gM
      (UpperHalfSpace.riemannianBundle_g.trans
        (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm)]
    exact ((UpperHalfSpace.hasConstantSectionalCurvature
      (E := EuclideanSpace ℝ (Fin 1))).hasSectionalCurvatureAt p.1).sectionalCurvature_eq u₁ v₁ huv₁
  have hgN : ∀ u₂ v₂ : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) p.2,
      LinearIndependent ℝ ![u₂, v₂] → gN.sectionalCurvature p.2 u₂ v₂ = -1 := by
    intro u₂ v₂ huv₂
    rw [ContMDiffRiemannianMetric.sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection gN
      (UpperHalfSpace.riemannianBundle_g.trans
        (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm)]
    exact ((UpperHalfSpace.hasConstantSectionalCurvature
      (E := EuclideanSpace ℝ (Fin 2))).hasSectionalCurvatureAt p.2).sectionalCurvature_eq u₂ v₂ huv₂
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · exact ContMDiffRiemannianMetric.sectionalCurvature_rescale_prodTangentSpace_nonpos gM gN hε p
      (fun u₁ v₁ huv₁ ↦ by rw [hgM u₁ v₁ huv₁]; norm_num)
      (fun u₂ v₂ huv₂ ↦ by rw [hgN u₂ v₂ huv₂]; norm_num) u v
  · rw [← hgN (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 huv₂]
    exact ContMDiffRiemannianMetric.tendsto_sectionalCurvature_rescale_prodTangentSpace
      gM gN p u v huv₂

/-- Concrete `[Nontrivial]` existence witness on `ℍ² × ℍ³`: there exist a point `p ∈ ℍ² × ℍ³` and
tangent vectors `u, v ∈ T_p(ℍ² × ℍ³)` with linearly independent `ℍ³`-projections such that
`K^{ℍ²(ε) × ℍ³}(u, v) ≤ 0` for every `ε > 0` and `K^{ℍ²(ε) × ℍ³}(u, v) → -1` as `ε → 0⁺`. -/
theorem exists_hyperbolic_prod_rescale_tendsto_neg_one_witness :
    let gM := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 1))).ofLE le_top
    let gN := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 2))).ofLE le_top
    ∃ (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ×
        UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
      (u v : TangentSpace
        (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).prod
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) p),
      LinearIndependent ℝ ![(tangentSpaceProdEquiv p u).2, (tangentSpaceProdEquiv p v).2] ∧
      (∀ (ε : ℝ) (hε : 0 < ε),
        ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace
          gN).sectionalCurvature p u v ≤ 0) ∧
      Tendsto
        (fun ε : ℝ ↦
          if hε : 0 < ε then
            ((gM.rescale (fun _ ↦ ε) contMDiff_const fun _ ↦ hε).prodTangentSpace
              gN).sectionalCurvature p u v
          else 0)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (-1 : ℝ)) := by
  intro gM gN
  let p₁ : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) :=
    UpperHalfSpace.mk (WithLp.toLp 2 (0, (1 : ℝ))) (by simp)
  let p₂ : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
    UpperHalfSpace.mk (WithLp.toLp 2 (0, (1 : ℝ))) (by simp)
  let p := (p₁, p₂)
  let e₂ := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) p₂
  let u₂ : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) p₂ :=
    e₂.symm (WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], 0))
  let v₂ : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) p₂ :=
    e₂.symm (WithLp.toLp 2 (WithLp.toLp 2 ![0, 1], 0))
  have huv₂ : LinearIndependent ℝ ![u₂, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap : e₂ (∑ i : Fin 2, c i • ![u₂, v₂] i) = 0 := by
      rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      u₂, v₂, ContinuousLinearEquiv.apply_symm_apply] at hmap
    have h0 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ z.fst.ofLp 0) hmap
    have h1 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ z.fst.ofLp 1) hmap
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  let I₁ := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
  let I₂ := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
  let u : TangentSpace (I₁.prod I₂) p := (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (0, u₂)
  let v : TangentSpace (I₁.prod I₂) p := (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (0, v₂)
  have huv₂' : LinearIndependent ℝ ![(tangentSpaceProdEquiv (I := I₁) (J := I₂) p u).2,
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) p v).2] := by
    simpa only [u, v, ContinuousLinearEquiv.apply_symm_apply] using huv₂
  obtain ⟨hle, htend⟩ := hyperbolic_prod_rescale_tendsto_neg_one_witness p u v huv₂'
  exact ⟨p, u, v, huv₂', hle, htend⟩

/-- Concrete `[Nontrivial]` flat product witness on `ℝ² × ℝ²`: every tangent pair on the Euclidean
product `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` has sectional curvature `0`. -/
theorem euclidean_prod_sectionalCurvature_zero_witness
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p) :
    (leviCivitaConnection
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection _) p u v = 0 := by
  rw [sectionalCurvature_leviCivitaConnection_prod_eq_div_det_gram,
    curvatureTensor_leviCivitaConnection_model_space,
    curvatureTensor_leviCivitaConnection_model_space]
  simp

end Witnesses

end TauCeti.Manifold
