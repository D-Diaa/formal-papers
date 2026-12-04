/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian
public import PaperLib.Geometry.Riemannian.BallAnnulusBounds
public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.PolyLaplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Non-Negative Laplace–Beltrami Operator, Shifted Polyharmonic Powers, and Covariant Norms

This module develops the non-negative analyst's Laplace–Beltrami operator `Δ_g := -div_g ∘ ∇`,
bridges it to `Manifold.iteratedNegLaplaceBeltrami` from
`PaperLib.Geometry.Riemannian.PolyLaplacian.Basic`, defines the half-order Laplacian norms,
`L^p` energy sums, and the Sobolev `H^k_0` bridge, and studies the shifted polyharmonic operator
`(Δ_g + α)^k`, the polyharmonic Green's function predicate, the real injectivity radius on
compact Riemannian manifolds, and the pointwise iterated covariant derivative norm `|∇^l f|_g`.

All results are proved under standard Lean axioms (`0` `sorry`, `0` custom axioms).

## Main declarations

* `Manifold.negLaplaceBeltrami`: the non-negative Laplace–Beltrami operator `Δ_g f = -div_g (∇ f)`
  with linearity, regularity, Green's identities, and bridge lemmas to
  `Manifold.iteratedNegLaplaceBeltrami`.
* `Manifold.halfIteratedLaplacianNorm`, `Manifold.halfIteratedLaplacianL2Sq`,
  `Manifold.halfIteratedLaplacianLpPow`: the pointwise half-order norm `|Δ_g^{m/2} f|` (even `m`) or
  `‖∇ Δ_g^{(m-1)/2} f‖` (odd `m`), its squared `L²` integral, the `p`-th power energy sum, and the
  Sobolev bridge to `‖Manifold.SobolevHp0.ofSmoothCompact u‖ ^ 2`.
* `Manifold.shiftedLaplaceBeltrami`, `Manifold.polyShiftedLaplaceBeltrami`: the shifted operator
  `Δ_g + α` and its `k`-th power `(Δ_g + α)^k`, with binomial expansion, symmetry, quadratic form
  identity, coercivity bounds for `α > 0`, and uniqueness of smooth solutions.
* `Manifold.IsPolyharmonicGreenFunction`, `Manifold.not_isPolyharmonicGreenFunction_zero`:
  distributional fundamental-solution predicate for `(Δ_g + α)^k` and refutation of the zero kernel.
* `Manifold.realInjectivityRadius`, `Manifold.injectivityRadius_lt_top_of_compactSpace`,
  `Manifold.realInjectivityRadius_pos_of_compactSpace`, `Manifold.ofReal_realInjectivityRadius`,
  `Manifold.isNormalDomain_ball_of_lt_realInjectivityRadius`: finiteness and strict positivity of
  the real injectivity radius on compact nonempty Riemannian manifolds of dimension `≥ 1`.
* `Manifold.iteratedCovTensorDeriv`, `Manifold.iteratedCovDerivNorm`: the `l`-th iterated
  covariant derivative `∇^l f` as a `(0, l)`-tensor field and its pointwise Frobenius norm
  `|∇^l f|_g`, recovering `|f|` at `l = 0` and `‖∇ f‖` at `l = 1`.
* `Manifold.flatRiemannian_three_positive_witness`,
  `Manifold.flatRiemannian_three_negative_witness`: domain-authentic positive and negative witnesses
  on the flat `3`-torus `UnitAddTorus.FlatRiemannian 3`.
-/

public noncomputable section

open Bundle MeasureTheory Metric Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace Manifold

/-! ### 1. Non-Negative Laplace–Beltrami Operator and Iterated Bridges -/

section NegLaplaceBeltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The non-negative (geometer's) Laplace–Beltrami operator `Δ_g f = -div_g (grad f)`,
opposite in sign to `TauCeti.Manifold.laplaceBeltrami`. -/
def negLaplaceBeltrami (f : M → ℝ) (x : M) : ℝ :=
  -laplaceBeltrami I f x

/-- Definitional formula for `negLaplaceBeltrami`. -/
theorem negLaplaceBeltrami_def (f : M → ℝ) (x : M) :
    negLaplaceBeltrami I f x = -laplaceBeltrami I f x := by
  rfl

/-- The non-negative Laplace–Beltrami operator annihilates the zero function. -/
@[simp]
theorem negLaplaceBeltrami_zero (x : M) : negLaplaceBeltrami I (0 : M → ℝ) x = 0 := by
  rw [negLaplaceBeltrami_def, laplaceBeltrami_zero, neg_zero]

/-- The non-negative Laplace–Beltrami operator annihilates constant functions. -/
@[simp]
theorem negLaplaceBeltrami_const (c : ℝ) (x : M) :
    negLaplaceBeltrami I (fun _ : M ↦ c) x = 0 := by
  rw [negLaplaceBeltrami_def, laplaceBeltrami_const, neg_zero]

/-- Additivity of `negLaplaceBeltrami` on `C²` functions. -/
theorem negLaplaceBeltrami_add {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    negLaplaceBeltrami I (f + g) x =
      negLaplaceBeltrami I f x + negLaplaceBeltrami I g x := by
  rw [negLaplaceBeltrami_def, laplaceBeltrami_add I hf hg x, neg_add,
    ← negLaplaceBeltrami_def, ← negLaplaceBeltrami_def]

/-- Subtractivity of `negLaplaceBeltrami` on `C²` functions. -/
theorem negLaplaceBeltrami_sub {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    negLaplaceBeltrami I (f - g) x =
      negLaplaceBeltrami I f x - negLaplaceBeltrami I g x := by
  rw [negLaplaceBeltrami_def, negLaplaceBeltrami_def, negLaplaceBeltrami_def,
    laplaceBeltrami_sub I hf hg x]
  ring

/-- Negation law for `negLaplaceBeltrami` on `C²` functions. -/
theorem negLaplaceBeltrami_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    negLaplaceBeltrami I (-f) x = -negLaplaceBeltrami I f x := by
  rw [negLaplaceBeltrami_def, laplaceBeltrami_neg I hf x, ← negLaplaceBeltrami_def]

/-- Homogeneity of `negLaplaceBeltrami` on `C²` functions. -/
theorem negLaplaceBeltrami_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    negLaplaceBeltrami I (c • f) x = c * negLaplaceBeltrami I f x := by
  rw [negLaplaceBeltrami_def, laplaceBeltrami_smul I c hf x, ← mul_neg,
    ← negLaplaceBeltrami_def]

/-- Regularity of `negLaplaceBeltrami`: it maps `C^(n+2)` functions to `C^n` functions. -/
theorem contMDiff_negLaplaceBeltrami {n m k : ℕ∞ω} [IsManifold I m M]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (n + 2) f) :
    ContMDiff I 𝓘(ℝ) n (negLaplaceBeltrami I f) := by
  have hfun : negLaplaceBeltrami I f = fun x ↦ -laplaceBeltrami I f x := by
    funext x; exact negLaplaceBeltrami_def I f x
  rw [hfun]
  exact (contMDiff_laplaceBeltrami hm hk hf).neg

/-- Continuity of `negLaplaceBeltrami` on `C²` functions. -/
theorem continuous_negLaplaceBeltrami {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Continuous (negLaplaceBeltrami I f) := by
  have hfun : negLaplaceBeltrami I f = fun x ↦ -laplaceBeltrami I f x := by
    funext x; exact negLaplaceBeltrami_def I f x
  rw [hfun]
  exact (continuous_laplaceBeltrami hf).neg

end NegLaplaceBeltrami

section IteratedNegLaplaceBeltramiBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Bridge relating the recursive step of `iteratedNegLaplaceBeltrami` to `negLaplaceBeltrami`. -/
theorem iteratedNegLaplaceBeltrami_succ_eq_negLaplaceBeltrami (m : ℕ) (f : M → ℝ) :
    iteratedNegLaplaceBeltrami I (m + 1) f =
      negLaplaceBeltrami I (iteratedNegLaplaceBeltrami I m f) := by
  funext x
  rw [iteratedNegLaplaceBeltrami_succ, negLaplaceBeltrami_def]

/-- First iterate `iteratedNegLaplaceBeltrami I 1 f x` equals `negLaplaceBeltrami I f x`. -/
theorem iteratedNegLaplaceBeltrami_one_apply (f : M → ℝ) (x : M) :
    iteratedNegLaplaceBeltrami I 1 f x = negLaplaceBeltrami I f x := by
  rw [iteratedNegLaplaceBeltrami_succ, iteratedNegLaplaceBeltrami_zero_order,
    negLaplaceBeltrami_def]

/-- Bridge identifying `iteratedNegLaplaceBeltrami I m` with `m`-fold iteration of
`negLaplaceBeltrami I`. -/
theorem iteratedNegLaplaceBeltrami_eq_iterate_negLaplaceBeltrami (m : ℕ) (f : M → ℝ) :
    iteratedNegLaplaceBeltrami I m f = (negLaplaceBeltrami I)^[m] f := by
  induction m with
  | zero =>
    simp only [iteratedNegLaplaceBeltrami_zero_order, Function.iterate_zero, id_eq]
  | succ m ih =>
    rw [iteratedNegLaplaceBeltrami_succ_eq_negLaplaceBeltrami, ih, Function.iterate_succ_apply']

/-- Left-recursive step `Δ_g^{m+1} f = Δ_g^m (Δ_g f)`. -/
theorem iteratedNegLaplaceBeltrami_succ_left (m : ℕ) (f : M → ℝ) :
    iteratedNegLaplaceBeltrami I (m + 1) f =
      iteratedNegLaplaceBeltrami I m (negLaplaceBeltrami I f) := by
  rw [iteratedNegLaplaceBeltrami_eq_iterate_negLaplaceBeltrami,
    iteratedNegLaplaceBeltrami_eq_iterate_negLaplaceBeltrami, Function.iterate_succ_apply]

/-- Every positive iterate of `iteratedNegLaplaceBeltrami` annihilates constant functions. -/
theorem iteratedNegLaplaceBeltrami_succ_const (m : ℕ) (c : ℝ) (x : M) :
    iteratedNegLaplaceBeltrami I (m + 1) (fun _ : M ↦ c) x = 0 := by
  rw [iteratedNegLaplaceBeltrami_succ_left]
  have h0 : negLaplaceBeltrami I (fun _ : M ↦ c) = 0 := by
    funext y
    exact negLaplaceBeltrami_const I c y
  rw [h0, iteratedNegLaplaceBeltrami_zero]

end IteratedNegLaplaceBeltramiBridge

section CompactNegLaplaceBeltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Green's first identity** for `negLaplaceBeltrami` on a compact boundaryless manifold:
`∫ f (Δ_g g) dV = ∫ ⟪∇ f, ∇ g⟫ dV`. -/
theorem integral_mul_negLaplaceBeltrami {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    ∫ x, f x * negLaplaceBeltrami I g x ∂riemannianVolume I M =
      ∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have h := integral_mul_laplaceBeltrami (I := I) hf (HasCompactSupport.of_compactSpace f) hg
  have hfun : (fun x ↦ f x * negLaplaceBeltrami I g x) =
      fun x ↦ -(f x * laplaceBeltrami I g x) := by
    funext x
    rw [negLaplaceBeltrami_def, mul_neg]
  rw [hfun, integral_neg, h, neg_neg]

/-- **Dirichlet energy identity** for `negLaplaceBeltrami` on a compact boundaryless manifold:
`∫ f (Δ_g f) dV = ∫ ‖∇ f‖² dV`. -/
theorem integral_mul_negLaplaceBeltrami_self {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∫ x, f x * negLaplaceBeltrami I f x ∂riemannianVolume I M =
      ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  rw [integral_mul_negLaplaceBeltrami I (hf.of_le (by norm_num)) hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)

/-- **Green's second identity** (symmetry) for `negLaplaceBeltrami` on a compact boundaryless
manifold: `∫ f (Δ_g g) dV = ∫ (Δ_g f) g dV`. -/
theorem integral_mul_negLaplaceBeltrami_right_eq_left {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    ∫ x, f x * negLaplaceBeltrami I g x ∂riemannianVolume I M =
      ∫ x, negLaplaceBeltrami I f x * g x ∂riemannianVolume I M := by
  have h := integral_mul_laplaceBeltrami_right_eq_left (I := I)
    hf (HasCompactSupport.of_compactSpace f) hg
  have h1 : (fun x ↦ f x * negLaplaceBeltrami I g x) =
      fun x ↦ -(f x * laplaceBeltrami I g x) := by
    funext x; rw [negLaplaceBeltrami_def, mul_neg]
  have h2 : (fun x ↦ negLaplaceBeltrami I f x * g x) =
      fun x ↦ -(laplaceBeltrami I f x * g x) := by
    funext x; rw [negLaplaceBeltrami_def, neg_mul]
  rw [h1, h2, integral_neg, integral_neg, h]

/-- Symmetry of the iterated non-negative Laplace–Beltrami operator `Δ_g^m` on smooth functions
on a compact boundaryless manifold: `∫ f (Δ_g^m g) dV = ∫ (Δ_g^m f) g dV`. -/
theorem integral_mul_iteratedNegLaplaceBeltrami_right_eq_left
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (m : ℕ) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ∫ x, f x * iteratedNegLaplaceBeltrami I m g x ∂riemannianVolume I M =
      ∫ x, iteratedNegLaplaceBeltrami I m f x * g x ∂riemannianVolume I M := by
  induction m generalizing f g with
  | zero =>
    simp only [iteratedNegLaplaceBeltrami_zero_order]
  | succ m ih =>
    have hf1 : ContMDiff I 𝓘(ℝ) ∞ (negLaplaceBeltrami I f) := by
      have h1 : negLaplaceBeltrami I f = iteratedNegLaplaceBeltrami I 1 f := by
        funext x; exact (iteratedNegLaplaceBeltrami_one_apply I f x).symm
      rw [h1]
      exact contMDiff_iteratedNegLaplaceBeltrami hf 1
    have hgm : ContMDiff I 𝓘(ℝ) ∞ (iteratedNegLaplaceBeltrami I m g) :=
      contMDiff_iteratedNegLaplaceBeltrami hg m
    calc
      ∫ x, f x * iteratedNegLaplaceBeltrami I (m + 1) g x ∂riemannianVolume I M
        = ∫ x, f x * negLaplaceBeltrami I (iteratedNegLaplaceBeltrami I m g) x
            ∂riemannianVolume I M := by
          simp_rw [iteratedNegLaplaceBeltrami_succ_eq_negLaplaceBeltrami]
      _ = ∫ x, negLaplaceBeltrami I f x * iteratedNegLaplaceBeltrami I m g x
            ∂riemannianVolume I M :=
          integral_mul_negLaplaceBeltrami_right_eq_left I
            (hf.of_le (by simp)) (hgm.of_le (by simp))
      _ = ∫ x, iteratedNegLaplaceBeltrami I m (negLaplaceBeltrami I f) x * g x
            ∂riemannianVolume I M := ih hf1 hg
      _ = ∫ x, iteratedNegLaplaceBeltrami I (m + 1) f x * g x ∂riemannianVolume I M := by
          simp_rw [iteratedNegLaplaceBeltrami_succ_left]

end CompactNegLaplaceBeltrami

/-! ### 2. Half-Iterated Laplacian Norms, `L^p` Energies, and Sobolev Bridge -/

section HalfIteratedLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The pointwise half-order Laplacian norm: `|Δ_g^{m/2} f(x)|` when `m` is even, and
`‖∇(Δ_g^{(m-1)/2} f)(x)‖` when `m` is odd. -/
def halfIteratedLaplacianNorm (m : ℕ) (f : M → ℝ) (x : M) : ℝ :=
  if m % 2 = 0 then |iteratedNegLaplaceBeltrami I (m / 2) f x|
  else ‖mgradient I (iteratedNegLaplaceBeltrami I (m / 2) f) x‖

/-- Definitional formula for `halfIteratedLaplacianNorm`. -/
theorem halfIteratedLaplacianNorm_def (m : ℕ) (f : M → ℝ) (x : M) :
    halfIteratedLaplacianNorm I m f x =
      if m % 2 = 0 then |iteratedNegLaplaceBeltrami I (m / 2) f x|
      else ‖mgradient I (iteratedNegLaplaceBeltrami I (m / 2) f) x‖ := by
  rfl

/-- For even order `2 * i`, `halfIteratedLaplacianNorm` equals `|Δ_g^i f(x)|`. -/
@[simp]
theorem halfIteratedLaplacianNorm_even (i : ℕ) (f : M → ℝ) (x : M) :
    halfIteratedLaplacianNorm I (2 * i) f x = |iteratedNegLaplaceBeltrami I i f x| := by
  simp [halfIteratedLaplacianNorm_def]

/-- For order `0`, `halfIteratedLaplacianNorm` equals `|f(x)|`. -/
@[simp]
theorem halfIteratedLaplacianNorm_zero (f : M → ℝ) (x : M) :
    halfIteratedLaplacianNorm I 0 f x = |f x| := by
  simpa using halfIteratedLaplacianNorm_even I 0 f x

/-- For odd order `2 * i + 1`, `halfIteratedLaplacianNorm` equals `‖∇(Δ_g^i f)(x)‖`. -/
@[simp]
theorem halfIteratedLaplacianNorm_odd (i : ℕ) (f : M → ℝ) (x : M) :
    halfIteratedLaplacianNorm I (2 * i + 1) f x =
      ‖mgradient I (iteratedNegLaplaceBeltrami I i f) x‖ := by
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [halfIteratedLaplacianNorm_def, hmod, hdiv]

/-- Nonnegativity of `halfIteratedLaplacianNorm`. -/
theorem halfIteratedLaplacianNorm_nonneg (m : ℕ) (f : M → ℝ) (x : M) :
    0 ≤ halfIteratedLaplacianNorm I m f x := by
  rw [halfIteratedLaplacianNorm_def]
  split_ifs
  · exact abs_nonneg _
  · exact norm_nonneg _

/-- Continuity of `halfIteratedLaplacianNorm` for smooth functions. -/
theorem continuous_halfIteratedLaplacianNorm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (m : ℕ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Continuous (halfIteratedLaplacianNorm I m f) := by
  have hfun : halfIteratedLaplacianNorm I m f =
      if m % 2 = 0 then fun x ↦ |iteratedNegLaplaceBeltrami I (m / 2) f x|
      else fun x ↦ ‖mgradient I (iteratedNegLaplaceBeltrami I (m / 2) f) x‖ := by
    funext x
    rw [halfIteratedLaplacianNorm_def]
    split_ifs <;> rfl
  rw [hfun]
  split_ifs
  · exact (contMDiff_iteratedNegLaplaceBeltrami hf (m / 2)).continuous.abs
  · exact continuous_norm_mgradient
      ((contMDiff_iteratedNegLaplaceBeltrami hf (m / 2)).of_le (by simp))

section HalfIteratedEnergies

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The squared `L²` norm of the half-order Laplacian `∫ |Δ_g^{m/2} f|² dV`. -/
def halfIteratedLaplacianL2Sq (m : ℕ) (f : M → ℝ) : ℝ :=
  ∫ x, halfIteratedLaplacianNorm I m f x ^ 2 ∂riemannianVolume I M

/-- Definitional formula for `halfIteratedLaplacianL2Sq`. -/
theorem halfIteratedLaplacianL2Sq_def (m : ℕ) (f : M → ℝ) :
    halfIteratedLaplacianL2Sq I m f =
      ∫ x, halfIteratedLaplacianNorm I m f x ^ 2 ∂riemannianVolume I M := by
  rfl

/-- Nonnegativity of `halfIteratedLaplacianL2Sq`. -/
theorem halfIteratedLaplacianL2Sq_nonneg (m : ℕ) (f : M → ℝ) :
    0 ≤ halfIteratedLaplacianL2Sq I m f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The `p`-th power energy sum of half-order Laplacian norms up to order `l`:
`∑_{m=0}^l ∫ |Δ_g^{m/2} f|^p dV`. -/
def halfIteratedLaplacianLpPow (l : ℕ) (p : ℝ) (f : M → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (l + 1),
    ∫ x, halfIteratedLaplacianNorm I m f x ^ p ∂riemannianVolume I M

/-- Definitional formula for `halfIteratedLaplacianLpPow`. -/
theorem halfIteratedLaplacianLpPow_def (l : ℕ) (p : ℝ) (f : M → ℝ) :
    halfIteratedLaplacianLpPow I l p f =
      ∑ m ∈ Finset.range (l + 1),
        ∫ x, halfIteratedLaplacianNorm I m f x ^ p ∂riemannianVolume I M := by
  rfl

/-- Nonnegativity of `halfIteratedLaplacianLpPow`. -/
theorem halfIteratedLaplacianLpPow_nonneg (l : ℕ) (p : ℝ) (f : M → ℝ) :
    0 ≤ halfIteratedLaplacianLpPow I l p f :=
  Finset.sum_nonneg fun m _ ↦ integral_nonneg fun x ↦
    Real.rpow_nonneg (halfIteratedLaplacianNorm_nonneg I m f x) p

/-- At exponent `p = 2`, `halfIteratedLaplacianLpPow` reduces to the sum of squared `L²`
half-order energies `∑_{m=0}^l ‖Δ_g^{m/2} f‖_{L²}²`. -/
@[simp]
theorem halfIteratedLaplacianLpPow_two (l : ℕ) (f : M → ℝ) :
    halfIteratedLaplacianLpPow I l 2 f =
      ∑ m ∈ Finset.range (l + 1), halfIteratedLaplacianL2Sq I m f := by
  rw [halfIteratedLaplacianLpPow_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [halfIteratedLaplacianL2Sq_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.rpow_two _)

/-- Identification of `halfIteratedLaplacianL2Sq` with the canonical `orderEnergyBilinForm`
diagonal energy from `PaperLib.Geometry.Riemannian.PolyLaplacian.Basic`. -/
theorem halfIteratedLaplacianL2Sq_eq_orderEnergyBilinForm {Ω : Opens M}
    (m : ℕ) (u : SmoothCompactSupport I Ω) :
    halfIteratedLaplacianL2Sq I m (u : M → ℝ) = orderEnergyBilinForm I Ω m u u := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [halfIteratedLaplacianL2Sq_def, orderEnergyBilinForm_even]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [halfIteratedLaplacianNorm_even, sq_abs,
      iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul u.contMDiff i x, mul_pow, ← pow_mul,
      mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul, sq]
  · rw [halfIteratedLaplacianL2Sq_def, orderEnergyBilinForm_odd]
    have hfun : iteratedNegLaplaceBeltrami I i (u : M → ℝ) =
        (-1 : ℝ) ^ i • iteratedLaplaceBeltrami I i (u : M → ℝ) := by
      funext x
      exact iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul u.contMDiff i x
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [halfIteratedLaplacianNorm_odd, hfun, mgradient_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, real_inner_self_eq_norm_sq]

/-- Sobolev bridge on an arbitrary open domain `Ω`: the sum of squared `L²` half-order Laplacian
energies of `u : SmoothCompactSupport I Ω` equals the squared `H^k_0(Ω)` Sobolev norm. -/
theorem sum_halfIteratedLaplacianL2Sq_eq_sobolevHp0_norm_sq {Ω : Opens M}
    (k : ℕ) (u : SmoothCompactSupport I Ω) :
    ∑ m ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I m (u : M → ℝ) =
      ‖SobolevHp0.ofSmoothCompact (I := I) (Ω := Ω) (p := k) u‖ ^ 2 := by
  simp_rw [halfIteratedLaplacianL2Sq_eq_orderEnergyBilinForm, ← SobolevHp0.norm_ofSmoothCompact_sq]

/-- Sobolev bridge on the whole manifold `Ω = ⊤`: the sum of squared `L²` half-order Laplacian
energies equals `‖SobolevHp0.ofSmoothCompact (Ω := ⊤) (p := k) u‖ ^ 2`. -/
theorem sum_halfIteratedLaplacianL2Sq_top_eq_sobolevHp0_norm_sq (k : ℕ)
    (u : SmoothCompactSupport I (⊤ : Opens M)) :
    ∑ m ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I m (u : M → ℝ) =
      ‖SobolevHp0.ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k) u‖ ^ 2 :=
  sum_halfIteratedLaplacianL2Sq_eq_sobolevHp0_norm_sq I k u

/-- Identification of `halfIteratedLaplacianLpPow I k 2 (u : M → ℝ)` with the squared `H^k_0`
Sobolev norm on `SmoothCompactSupport I (⊤ : Opens M)`. -/
theorem halfIteratedLaplacianLpPow_two_eq_sobolevHp0_norm_sq (k : ℕ)
    (u : SmoothCompactSupport I (⊤ : Opens M)) :
    halfIteratedLaplacianLpPow I k 2 (u : M → ℝ) =
      ‖SobolevHp0.ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k) u‖ ^ 2 := by
  rw [halfIteratedLaplacianLpPow_two, sum_halfIteratedLaplacianL2Sq_top_eq_sobolevHp0_norm_sq]

end HalfIteratedEnergies

end HalfIteratedLaplacian

/-! ### 3. Shifted Polyharmonic Operator `(Δ_g + α)^k` -/

section ShiftedLaplaceBeltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The shifted non-negative Laplace–Beltrami operator `(Δ_g + α) f = Δ_g f + α f`. -/
def shiftedLaplaceBeltrami (α : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  negLaplaceBeltrami I f x + α * f x

/-- Definitional formula for `shiftedLaplaceBeltrami`. -/
theorem shiftedLaplaceBeltrami_def (α : ℝ) (f : M → ℝ) (x : M) :
    shiftedLaplaceBeltrami I α f x = negLaplaceBeltrami I f x + α * f x := by
  rfl

/-- The shifted Laplacian annihilates the zero function. -/
@[simp]
theorem shiftedLaplaceBeltrami_zero (α : ℝ) (x : M) :
    shiftedLaplaceBeltrami I α (0 : M → ℝ) x = 0 := by
  simp [shiftedLaplaceBeltrami_def]

/-- Action of `shiftedLaplaceBeltrami` on constant functions. -/
@[simp]
theorem shiftedLaplaceBeltrami_const (α c : ℝ) (x : M) :
    shiftedLaplaceBeltrami I α (fun _ : M ↦ c) x = α * c := by
  simp [shiftedLaplaceBeltrami_def]

/-- Additivity of `shiftedLaplaceBeltrami` on `C²` functions. -/
theorem shiftedLaplaceBeltrami_add (α : ℝ) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    shiftedLaplaceBeltrami I α (f + g) x =
      shiftedLaplaceBeltrami I α f x + shiftedLaplaceBeltrami I α g x := by
  rw [shiftedLaplaceBeltrami_def, negLaplaceBeltrami_add I hf hg x, Pi.add_apply,
    shiftedLaplaceBeltrami_def, shiftedLaplaceBeltrami_def]
  ring

/-- Homogeneity of `shiftedLaplaceBeltrami` on `C²` functions. -/
theorem shiftedLaplaceBeltrami_smul (α c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    shiftedLaplaceBeltrami I α (c • f) x = c * shiftedLaplaceBeltrami I α f x := by
  rw [shiftedLaplaceBeltrami_def, negLaplaceBeltrami_smul I c hf x, Pi.smul_apply,
    smul_eq_mul, shiftedLaplaceBeltrami_def]
  ring

/-- Negation law for `shiftedLaplaceBeltrami` on `C²` functions. -/
theorem shiftedLaplaceBeltrami_neg (α : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    shiftedLaplaceBeltrami I α (-f) x = -shiftedLaplaceBeltrami I α f x := by
  rw [shiftedLaplaceBeltrami_def, negLaplaceBeltrami_neg I hf x, Pi.neg_apply,
    shiftedLaplaceBeltrami_def]
  ring

/-- Subtractivity of `shiftedLaplaceBeltrami` on `C²` functions. -/
theorem shiftedLaplaceBeltrami_sub (α : ℝ) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    shiftedLaplaceBeltrami I α (f - g) x =
      shiftedLaplaceBeltrami I α f x - shiftedLaplaceBeltrami I α g x := by
  rw [shiftedLaplaceBeltrami_def, negLaplaceBeltrami_sub I hf hg x, Pi.sub_apply,
    shiftedLaplaceBeltrami_def, shiftedLaplaceBeltrami_def]
  ring

/-- The shifted polyharmonic operator `(Δ_g + α)^k`. -/
def polyShiftedLaplaceBeltrami (k : ℕ) (α : ℝ) (f : M → ℝ) : M → ℝ :=
  (shiftedLaplaceBeltrami I α)^[k] f

/-- Definitional formula for `polyShiftedLaplaceBeltrami`. -/
theorem polyShiftedLaplaceBeltrami_def (k : ℕ) (α : ℝ) (f : M → ℝ) :
    polyShiftedLaplaceBeltrami I k α f = (shiftedLaplaceBeltrami I α)^[k] f := by
  rfl

/-- Zero-th power `(Δ_g + α)^0 f = f`. -/
@[simp]
theorem polyShiftedLaplaceBeltrami_zero (α : ℝ) (f : M → ℝ) :
    polyShiftedLaplaceBeltrami I 0 α f = f := by
  rfl

/-- First power `(Δ_g + α)^1 f = (Δ_g + α) f`. -/
@[simp]
theorem polyShiftedLaplaceBeltrami_one (α : ℝ) (f : M → ℝ) :
    polyShiftedLaplaceBeltrami I 1 α f = shiftedLaplaceBeltrami I α f := by
  rfl

/-- Recursive step `(Δ_g + α)^{k+1} f = (Δ_g + α)((Δ_g + α)^k f)`. -/
theorem polyShiftedLaplaceBeltrami_succ (k : ℕ) (α : ℝ) (f : M → ℝ) :
    polyShiftedLaplaceBeltrami I (k + 1) α f =
      shiftedLaplaceBeltrami I α (polyShiftedLaplaceBeltrami I k α f) :=
  Function.iterate_succ_apply' (shiftedLaplaceBeltrami I α) k f

/-- Recursive step `(Δ_g + α)^{k+1} f = (Δ_g + α)^k ((Δ_g + α) f)`. -/
theorem polyShiftedLaplaceBeltrami_succ' (k : ℕ) (α : ℝ) (f : M → ℝ) :
    polyShiftedLaplaceBeltrami I (k + 1) α f =
      polyShiftedLaplaceBeltrami I k α (shiftedLaplaceBeltrami I α f) :=
  Function.iterate_succ_apply (shiftedLaplaceBeltrami I α) k f

/-- Every power `(Δ_g + α)^k` annihilates the zero function. -/
@[simp]
theorem polyShiftedLaplaceBeltrami_zero_fun (k : ℕ) (α : ℝ) :
    polyShiftedLaplaceBeltrami I k α (0 : M → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyShiftedLaplaceBeltrami_succ, ih]
    funext x
    exact shiftedLaplaceBeltrami_zero I α x

private theorem polyShiftedLaplaceBeltrami_const_fun (k : ℕ) (α c : ℝ) :
    polyShiftedLaplaceBeltrami I k α (fun _ : M ↦ c) = fun _ : M ↦ α ^ k * c := by
  induction k with
  | zero => ext y; simp
  | succ k ih =>
    rw [polyShiftedLaplaceBeltrami_succ, ih]
    ext y
    rw [shiftedLaplaceBeltrami_const, pow_succ]
    ring

/-- Action of `(Δ_g + α)^k` on constant functions: `((Δ_g + α)^k c)(x) = α^k c`. -/
@[simp]
theorem polyShiftedLaplaceBeltrami_const (k : ℕ) (α c : ℝ) (x : M) :
    polyShiftedLaplaceBeltrami I k α (fun _ : M ↦ c) x = α ^ k * c :=
  congrFun (polyShiftedLaplaceBeltrami_const_fun I k α c) x

end ShiftedLaplaceBeltrami

section ShiftedLaplaceBeltramiSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of `shiftedLaplaceBeltrami`. -/
theorem contMDiff_shiftedLaplaceBeltrami
    (α : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (shiftedLaplaceBeltrami I α f) := by
  have hfun : shiftedLaplaceBeltrami I α f =
      fun x ↦ negLaplaceBeltrami I f x + α * f x := by
    funext x; exact shiftedLaplaceBeltrami_def I α f x
  rw [hfun]
  exact (contMDiff_negLaplaceBeltrami (I := I) (n := ∞) (m := ∞) (k := ∞)
    (by simp) (by simp) (hf.of_le (by simp))).add (contMDiff_const.mul hf)

/-- Smoothness of `(Δ_g + α)^k f` for smooth `f`. -/
theorem contMDiff_polyShiftedLaplaceBeltrami
    (k : ℕ) (α : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (polyShiftedLaplaceBeltrami I k α f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [polyShiftedLaplaceBeltrami_succ]
    exact contMDiff_shiftedLaplaceBeltrami I α ih

/-- Additivity of `(Δ_g + α)^k` on smooth functions. -/
theorem polyShiftedLaplaceBeltrami_add
    (k : ℕ) (α : ℝ) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    polyShiftedLaplaceBeltrami I k α (f + g) =
      polyShiftedLaplaceBeltrami I k α f + polyShiftedLaplaceBeltrami I k α g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyShiftedLaplaceBeltrami_succ, polyShiftedLaplaceBeltrami_succ,
      polyShiftedLaplaceBeltrami_succ, ih]
    funext x
    exact shiftedLaplaceBeltrami_add I α
      ((contMDiff_polyShiftedLaplaceBeltrami I k α hf).of_le (by simp))
      ((contMDiff_polyShiftedLaplaceBeltrami I k α hg).of_le (by simp)) x

/-- Homogeneity of `(Δ_g + α)^k` on smooth functions. -/
theorem polyShiftedLaplaceBeltrami_smul
    (k : ℕ) (α c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    polyShiftedLaplaceBeltrami I k α (c • f) = c • polyShiftedLaplaceBeltrami I k α f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyShiftedLaplaceBeltrami_succ, polyShiftedLaplaceBeltrami_succ, ih]
    funext x
    exact shiftedLaplaceBeltrami_smul I α c
      ((contMDiff_polyShiftedLaplaceBeltrami I k α hf).of_le (by simp)) x

/-- Negation law for `(Δ_g + α)^k` on smooth functions. -/
theorem polyShiftedLaplaceBeltrami_neg
    (k : ℕ) (α : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    polyShiftedLaplaceBeltrami I k α (-f) = -polyShiftedLaplaceBeltrami I k α f := by
  have h := polyShiftedLaplaceBeltrami_smul I k α (-1 : ℝ) hf
  simpa only [neg_one_smul] using h

/-- Subtractivity of `(Δ_g + α)^k` on smooth functions. -/
theorem polyShiftedLaplaceBeltrami_sub
    (k : ℕ) (α : ℝ) {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    polyShiftedLaplaceBeltrami I k α (f - g) =
      polyShiftedLaplaceBeltrami I k α f - polyShiftedLaplaceBeltrami I k α g := by
  have hg_neg : ContMDiff I 𝓘(ℝ) ∞ (-g) := hg.neg
  rw [sub_eq_add_neg, polyShiftedLaplaceBeltrami_add I k α hf hg_neg,
    polyShiftedLaplaceBeltrami_neg I k α hg, ← sub_eq_add_neg]

/-- **Binomial expansion** of the shifted polyharmonic operator on smooth functions:
`((Δ_g + α)^k f)(x) = ∑_{l=0}^k C(k, l) α^{k-l} (Δ_g^l f)(x)`. -/
theorem polyShiftedLaplaceBeltrami_eq_sum
    (k : ℕ) (α : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    polyShiftedLaplaceBeltrami I k α f x =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * α ^ (k - l) * iteratedNegLaplaceBeltrami I l f x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf1 : ContMDiff I 𝓘(ℝ) ∞ (negLaplaceBeltrami I f) := by
      have h1 : negLaplaceBeltrami I f = iteratedNegLaplaceBeltrami I 1 f := by
        funext y; exact (iteratedNegLaplaceBeltrami_one_apply I f y).symm
      rw [h1]
      exact contMDiff_iteratedNegLaplaceBeltrami hf 1
    have hshift : shiftedLaplaceBeltrami I α f = negLaplaceBeltrami I f + α • f := by
      funext y
      simp [shiftedLaplaceBeltrami_def]
    rw [polyShiftedLaplaceBeltrami_succ', hshift,
      polyShiftedLaplaceBeltrami_add I k α hf1 (hf.const_smul α),
      polyShiftedLaplaceBeltrami_smul I k α α hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ih hf1, ih hf]
    have hstep1 :
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) *
            iteratedNegLaplaceBeltrami I l (negLaplaceBeltrami I f) x =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) *
            iteratedNegLaplaceBeltrami I (l + 1) f x := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [iteratedNegLaplaceBeltrami_succ_left]
    have hstep2 :
        α * ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) * iteratedNegLaplaceBeltrami I l f x =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k + 1 - l) * iteratedNegLaplaceBeltrami I l f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsub : k + 1 - l = (k - l) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hstep1, hstep2]
    symm
    rw [Finset.sum_range_succ']
    have hpascal :
        ∑ l ∈ Finset.range (k + 1),
          ((k + 1).choose (l + 1) : ℝ) * α ^ (k + 1 - (l + 1)) *
            iteratedNegLaplaceBeltrami I (l + 1) f x =
        (∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) * iteratedNegLaplaceBeltrami I (l + 1) f x) +
        (∑ l ∈ Finset.range (k + 1),
          (k.choose (l + 1) : ℝ) * α ^ (k - l) * iteratedNegLaplaceBeltrami I (l + 1) f x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hch : ((k + 1).choose (l + 1) : ℝ) = (k.choose l : ℝ) + (k.choose (l + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ k l
      have hsub : k + 1 - (l + 1) = k - l := by omega
      rw [hch, hsub]
      ring
    rw [hpascal, add_assoc]
    congr 1
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    have h0 : ((k + 1).choose 0 : ℝ) = (k.choose 0 : ℝ) := by simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsub : k + 1 - (l + 1) = k - l := by omega
    rw [hsub]

end ShiftedLaplaceBeltramiSmooth

section CompactPolyShifted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Quadratic form identity for `Δ_g^m` on a compact boundaryless Riemannian manifold:
`∫ f (Δ_g^m f) dV = ∫ |Δ_g^{m/2} f|² dV`. -/
theorem integral_mul_iteratedNegLaplaceBeltrami_self (m : ℕ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∫ x, f x * iteratedNegLaplaceBeltrami I m f x ∂riemannianVolume I M =
      halfIteratedLaplacianL2Sq I m f := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have hfi : ContMDiff I 𝓘(ℝ) ∞ (iteratedNegLaplaceBeltrami I i f) :=
      contMDiff_iteratedNegLaplaceBeltrami hf i
    have hadd : 2 * i = i + i := two_mul i
    rw [hadd, halfIteratedLaplacianL2Sq_def]
    calc
      ∫ x, f x * iteratedNegLaplaceBeltrami I (i + i) f x ∂riemannianVolume I M
        = ∫ x, f x * iteratedNegLaplaceBeltrami I i (iteratedNegLaplaceBeltrami I i f) x
            ∂riemannianVolume I M := by
          simp_rw [iteratedNegLaplaceBeltrami_add_order]
      _ = ∫ x, iteratedNegLaplaceBeltrami I i f x * iteratedNegLaplaceBeltrami I i f x
            ∂riemannianVolume I M :=
          integral_mul_iteratedNegLaplaceBeltrami_right_eq_left I i hf hfi
      _ = ∫ x, halfIteratedLaplacianNorm I (i + i) f x ^ 2 ∂riemannianVolume I M := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← hadd, halfIteratedLaplacianNorm_even, sq_abs, sq]
  · have hfi : ContMDiff I 𝓘(ℝ) ∞ (iteratedNegLaplaceBeltrami I i f) :=
      contMDiff_iteratedNegLaplaceBeltrami hf i
    have hfi1 : ContMDiff I 𝓘(ℝ) ∞ (iteratedNegLaplaceBeltrami I (i + 1) f) :=
      contMDiff_iteratedNegLaplaceBeltrami hf (i + 1)
    have hadd : 2 * i + 1 = i + (i + 1) := by omega
    rw [halfIteratedLaplacianL2Sq_def]
    calc
      ∫ x, f x * iteratedNegLaplaceBeltrami I (2 * i + 1) f x ∂riemannianVolume I M
        = ∫ x, f x * iteratedNegLaplaceBeltrami I i (iteratedNegLaplaceBeltrami I (i + 1) f) x
            ∂riemannianVolume I M := by
          rw [hadd]
          simp_rw [iteratedNegLaplaceBeltrami_add_order]
      _ = ∫ x, iteratedNegLaplaceBeltrami I i f x * iteratedNegLaplaceBeltrami I (i + 1) f x
            ∂riemannianVolume I M :=
          integral_mul_iteratedNegLaplaceBeltrami_right_eq_left I i hf hfi1
      _ = ∫ x, iteratedNegLaplaceBeltrami I i f x *
            negLaplaceBeltrami I (iteratedNegLaplaceBeltrami I i f) x
            ∂riemannianVolume I M := by
          simp_rw [iteratedNegLaplaceBeltrami_succ_eq_negLaplaceBeltrami]
      _ = ∫ x, ‖mgradient I (iteratedNegLaplaceBeltrami I i f) x‖ ^ 2
            ∂riemannianVolume I M :=
          integral_mul_negLaplaceBeltrami_self I (hfi.of_le (by simp))
      _ = ∫ x, halfIteratedLaplacianNorm I (2 * i + 1) f x ^ 2 ∂riemannianVolume I M := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [halfIteratedLaplacianNorm_odd]

/-- Symmetry of `(Δ_g + α)^k` on smooth functions on a compact boundaryless manifold:
`∫ f ((Δ_g + α)^k g) dV = ∫ ((Δ_g + α)^k f) g dV`. -/
theorem integral_mul_polyShiftedLaplaceBeltrami_right_eq_left (k : ℕ) (α : ℝ)
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ∫ x, f x * polyShiftedLaplaceBeltrami I k α g x ∂riemannianVolume I M =
      ∫ x, polyShiftedLaplaceBeltrami I k α f x * g x ∂riemannianVolume I M := by
  have hint_r (l : ℕ) :
      Integrable (fun x ↦ (k.choose l : ℝ) * α ^ (k - l) *
        (f x * iteratedNegLaplaceBeltrami I l g x)) (riemannianVolume I M) :=
    (continuous_const.mul
      (hf.continuous.mul
        (contMDiff_iteratedNegLaplaceBeltrami hg l).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_l (l : ℕ) :
      Integrable (fun x ↦ (k.choose l : ℝ) * α ^ (k - l) *
        (iteratedNegLaplaceBeltrami I l f x * g x)) (riemannianVolume I M) :=
    (continuous_const.mul
      ((contMDiff_iteratedNegLaplaceBeltrami hf l).continuous.mul
        hg.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : (fun x ↦ f x * polyShiftedLaplaceBeltrami I k α g x) =
      fun x ↦ ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * α ^ (k - l) * (f x * iteratedNegLaplaceBeltrami I l g x) := by
    funext x
    rw [polyShiftedLaplaceBeltrami_eq_sum I k α hg x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : (fun x ↦ polyShiftedLaplaceBeltrami I k α f x * g x) =
      fun x ↦ ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * α ^ (k - l) * (iteratedNegLaplaceBeltrami I l f x * g x) := by
    funext x
    rw [polyShiftedLaplaceBeltrami_eq_sum I k α hf x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, h2, integral_finsetSum _ fun l _ ↦ hint_r l,
    integral_finsetSum _ fun l _ ↦ hint_l l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    integral_mul_iteratedNegLaplaceBeltrami_right_eq_left I l hf hg]

/-- Quadratic form identity for `(Δ_g + α)^k` on a compact boundaryless manifold:
`∫ f ((Δ_g + α)^k f) dV = ∑_{l=0}^k C(k, l) α^{k-l} ‖Δ_g^{l/2} f‖_{L²}²`. -/
theorem integral_mul_polyShiftedLaplaceBeltrami_self (k : ℕ) (α : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * α ^ (k - l) * halfIteratedLaplacianL2Sq I l f := by
  have hint (l : ℕ) :
      Integrable (fun x ↦ (k.choose l : ℝ) * α ^ (k - l) *
        (f x * iteratedNegLaplaceBeltrami I l f x)) (riemannianVolume I M) :=
    (continuous_const.mul
      (hf.continuous.mul
        (contMDiff_iteratedNegLaplaceBeltrami hf l).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun x ↦ f x * polyShiftedLaplaceBeltrami I k α f x) =
      fun x ↦ ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * α ^ (k - l) * (f x * iteratedNegLaplaceBeltrami I l f x) := by
    funext x
    rw [polyShiftedLaplaceBeltrami_eq_sum I k α hf x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun l _ ↦ hint l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_mul_iteratedNegLaplaceBeltrami_self I l hf]

/-- Coercivity of `(Δ_g + α)^k` when `1 ≤ α`. -/
theorem coercivity_polyShiftedLaplaceBeltrami_of_one_le (k : ℕ) {α : ℝ} (hα : 1 ≤ α)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f ≤
      ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M := by
  rw [integral_mul_polyShiftedLaplaceBeltrami_self I k α hf]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch : (1 : ℝ) ≤ (k.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hle
  have hpow : (1 : ℝ) ≤ α ^ (k - l) := one_le_pow₀ hα
  have hcoeff : (1 : ℝ) ≤ (k.choose l : ℝ) * α ^ (k - l) := one_le_mul_of_one_le_of_one_le hch hpow
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff
    (halfIteratedLaplacianL2Sq_nonneg I l f)

/-- Coercivity of `(Δ_g + α)^k` when `0 < α < 1`. -/
theorem coercivity_polyShiftedLaplaceBeltrami_of_lt_one (k : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f ≤
      α⁻¹ ^ k * ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M := by
  have hbound :
      α ^ k * (∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f) ≤
        ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M := by
    rw [integral_mul_polyShiftedLaplaceBeltrami_self I k α hf, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hch : (1 : ℝ) ≤ (k.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hle
    have hpow : α ^ k ≤ α ^ (k - l) := pow_le_pow_of_le_one hα0.le hα1.le (Nat.sub_le k l)
    have hcoeff : α ^ k ≤ (k.choose l : ℝ) * α ^ (k - l) := by
      calc
        α ^ k ≤ α ^ (k - l) := hpow
        _ = 1 * α ^ (k - l) := (one_mul _).symm
        _ ≤ (k.choose l : ℝ) * α ^ (k - l) :=
          mul_le_mul_of_nonneg_right hch (pow_nonneg hα0.le _)
    exact mul_le_mul_of_nonneg_right hcoeff (halfIteratedLaplacianL2Sq_nonneg I l f)
  have hmul := mul_le_mul_of_nonneg_left hbound (pow_nonneg (inv_nonneg.mpr hα0.le) k)
  have hcancel : α⁻¹ ^ k * (α ^ k * ∑ l ∈ Finset.range (k + 1),
      halfIteratedLaplacianL2Sq I l f) =
      ∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα0.ne', one_pow, one_mul]
  rwa [hcancel] at hmul

/-- Unified coercivity bound for `(Δ_g + α)^k` for all `α > 0`. -/
theorem coercivity_polyShiftedLaplaceBeltrami (k : ℕ) {α : ℝ} (hα : 0 < α)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    min 1 (α ^ k) * (∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f) ≤
      ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M := by
  rcases le_or_gt 1 α with h1 | h1
  · have hmin : min 1 (α ^ k) = 1 := min_eq_left (one_le_pow₀ h1)
    rw [hmin, one_mul]
    exact coercivity_polyShiftedLaplaceBeltrami_of_one_le I k h1 hf
  · have hmin : min 1 (α ^ k) = α ^ k := min_eq_right (pow_le_one₀ hα.le h1.le)
    rw [hmin]
    have h := coercivity_polyShiftedLaplaceBeltrami_of_lt_one I k hα h1 hf
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hα.le k)
    have hcancel : α ^ k * (α⁻¹ ^ k * ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x
        ∂riemannianVolume I M) =
        ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα.ne', one_pow, one_mul]
    rwa [hcancel] at hmul

/-- Sobolev-norm form of coercivity for `(Δ_g + α)^k` (`α > 0`) on a compact boundaryless
manifold, linking `polyShiftedLaplaceBeltrami` to `SobolevHp0.ofSmoothCompact`. -/
theorem coercivity_polyShiftedLaplaceBeltrami_sobolevHp0 (k : ℕ) {α : ℝ} (hα : 0 < α)
    (u : SmoothCompactSupport I (⊤ : Opens M)) :
    min 1 (α ^ k) *
        ‖SobolevHp0.ofSmoothCompact (I := I) (Ω := (⊤ : Opens M)) (p := k) u‖ ^ 2 ≤
      ∫ x, u x * polyShiftedLaplaceBeltrami I k α (u : M → ℝ) x ∂riemannianVolume I M := by
  rw [← sum_halfIteratedLaplacianL2Sq_top_eq_sobolevHp0_norm_sq I k u]
  exact coercivity_polyShiftedLaplaceBeltrami I k hα u.contMDiff

/-- Smooth kernel triviality for `(Δ_g + α)^k` (`α > 0`) on a compact boundaryless manifold:
if `(Δ_g + α)^k f = 0`, then `f = 0`. -/
theorem eq_zero_of_polyShiftedLaplaceBeltrami_eq_zero (k : ℕ) {α : ℝ} (hα : 0 < α)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hzero : polyShiftedLaplaceBeltrami I k α f = 0) :
    f = 0 := by
  have hcoerc := coercivity_polyShiftedLaplaceBeltrami I k hα hf
  have hint_zero :
      ∫ x, f x * polyShiftedLaplaceBeltrami I k α f x ∂riemannianVolume I M = 0 := by
    simp [hzero]
  rw [hint_zero] at hcoerc
  have hc_pos : 0 < min 1 (α ^ k) := lt_min zero_lt_one (pow_pos hα k)
  have hsum_le : ∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f ≤ 0 :=
    nonpos_of_mul_nonpos_right hcoerc hc_pos
  have h0_le : halfIteratedLaplacianL2Sq I 0 f ≤
      ∑ l ∈ Finset.range (k + 1), halfIteratedLaplacianL2Sq I l f :=
    Finset.single_le_sum (fun l _ ↦ halfIteratedLaplacianL2Sq_nonneg I l f)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  have h0_eq : halfIteratedLaplacianL2Sq I 0 f = 0 :=
    le_antisymm (h0_le.trans hsum_le) (halfIteratedLaplacianL2Sq_nonneg I 0 f)
  have hsq_zero : ∫ x, f x ^ 2 ∂riemannianVolume I M = 0 := by
    rw [halfIteratedLaplacianL2Sq_def] at h0_eq
    simpa only [halfIteratedLaplacianNorm_zero, sq_abs] using h0_eq
  have hint_sq : Integrable (fun x ↦ f x ^ 2) (riemannianVolume I M) :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  funext x
  by_contra hfx
  have hpos : 0 < ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂riemannianVolume I M :=
    TauCeti.lintegral_riemannianVolume_pos (I := I) (hf.continuous.pow 2)
      ⟨x, sq_pos_of_ne_zero hfx⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hsq_zero, ENNReal.ofReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Uniqueness of smooth solutions to `(Δ_g + α)^k f = (Δ_g + α)^k g` (`α > 0`) on a compact
boundaryless manifold. -/
theorem eq_of_polyShiftedLaplaceBeltrami_eq (k : ℕ) {α : ℝ} (hα : 0 < α)
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (heq : polyShiftedLaplaceBeltrami I k α f = polyShiftedLaplaceBeltrami I k α g) :
    f = g := by
  have hsub : polyShiftedLaplaceBeltrami I k α (f - g) = 0 := by
    rw [polyShiftedLaplaceBeltrami_sub I k α hf hg, heq, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_polyShiftedLaplaceBeltrami_eq_zero I k hα (hf.sub hg) hsub)

end CompactPolyShifted

/-! ### 4. Polyharmonic Green's Function Predicate and Real Injectivity Radius -/

section GreenFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Predicate stating that `G : M → M → ℝ` is a Green's function (distributional fundamental
solution) for the shifted polyharmonic operator `(Δ_g + α)^k`: each slice `G x` is integrable
with respect to Riemannian volume, and `∫ G(x, y) ((Δ_g + α)^k φ)(y) dV(y) = φ(x)` for every
smooth test function `φ`. -/
def IsPolyharmonicGreenFunction (k : ℕ) (α : ℝ) (G : M → M → ℝ) : Prop :=
  (∀ x : M, Integrable (G x) (riemannianVolume I M)) ∧
  (∀ (x : M) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ →
    ∫ y, G x y * polyShiftedLaplaceBeltrami I k α φ y ∂riemannianVolume I M = φ x)

/-- Definitional formula for `IsPolyharmonicGreenFunction`. -/
theorem isPolyharmonicGreenFunction_def (k : ℕ) (α : ℝ) (G : M → M → ℝ) :
    IsPolyharmonicGreenFunction I k α G =
      ((∀ x : M, Integrable (G x) (riemannianVolume I M)) ∧
      (∀ (x : M) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ →
        ∫ y, G x y * polyShiftedLaplaceBeltrami I k α φ y ∂riemannianVolume I M = φ x)) := by
  rfl

/-- Characterization of `IsPolyharmonicGreenFunction`. -/
@[simp]
theorem isPolyharmonicGreenFunction_iff (k : ℕ) (α : ℝ) (G : M → M → ℝ) :
    IsPolyharmonicGreenFunction I k α G ↔
      (∀ x : M, Integrable (G x) (riemannianVolume I M)) ∧
      (∀ (x : M) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ →
        ∫ y, G x y * polyShiftedLaplaceBeltrami I k α φ y ∂riemannianVolume I M = φ x) :=
  Iff.rfl

/-- Each slice `G x` of a polyharmonic Green's function is integrable. -/
theorem IsPolyharmonicGreenFunction.integrable {k : ℕ} {α : ℝ} {G : M → M → ℝ}
    (hG : IsPolyharmonicGreenFunction I k α G) (x : M) :
    Integrable (G x) (riemannianVolume I M) :=
  hG.1 x

/-- Reproducing identity for a polyharmonic Green's function against smooth test functions. -/
theorem IsPolyharmonicGreenFunction.integral_eq {k : ℕ} {α : ℝ} {G : M → M → ℝ}
    (hG : IsPolyharmonicGreenFunction I k α G) (x : M) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ∫ y, G x y * polyShiftedLaplaceBeltrami I k α φ y ∂riemannianVolume I M = φ x :=
  hG.2 x φ hφ

/-- Negative witness: on any nonempty smooth Riemannian manifold, the zero kernel `G ≡ 0` is
never a polyharmonic Green's function for `(Δ_g + α)^k` (testing against `φ ≡ 1` gives `0 = 1`).
-/
theorem not_isPolyharmonicGreenFunction_zero [Nonempty M] (k : ℕ) (α : ℝ) :
    ¬ IsPolyharmonicGreenFunction I (M := M) k α (fun _ _ : M ↦ (0 : ℝ)) := by
  intro hG
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have h := hG.integral_eq I x₀ (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (1 : ℝ)))
  simp only [zero_mul, integral_zero] at h
  exact zero_ne_one h

end GreenFunction

section RealInjectivityRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The real-valued global injectivity radius of `M`, defined as `(injectivityRadius I M).toReal`.
-/
def realInjectivityRadius : ℝ :=
  (injectivityRadius I M).toReal

/-- Definitional formula for `realInjectivityRadius`. -/
theorem realInjectivityRadius_def :
    realInjectivityRadius I M = (injectivityRadius I M).toReal := by
  rfl

/-- Nonnegativity of `realInjectivityRadius`. -/
theorem realInjectivityRadius_nonneg : 0 ≤ realInjectivityRadius I M :=
  ENNReal.toReal_nonneg

/-- On a compact nonempty boundaryless smooth Riemannian manifold of dimension at least `1`,
the global injectivity radius is finite (`< ⊤`). -/
theorem injectivityRadius_lt_top_of_compactSpace [I.Boundaryless] [IsRiemannianManifold I M]
    [CompactSpace M] [Nonempty M] (hdim : 1 ≤ Module.finrank ℝ E) :
    injectivityRadius I M < ⊤ := by
  let p : M := Classical.arbitrary M
  have hfin_pos : 0 < Module.finrank ℝ (TangentSpace I p) := by
    change 0 < Module.finrank ℝ E
    omega
  have hnt : Nontrivial (TangentSpace I p) := Module.nontrivial_of_finrank_pos hfin_pos
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I p)
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : TangentSpace I p := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
  let D : ℝ := Metric.diam (Set.univ : Set M) + 1
  have hD_pos : 0 < D := by
    have := Metric.diam_nonneg (s := (Set.univ : Set M))
    linarith
  have hdist_lt : dist p (riemannianExp I M p (D • v)) < D := by
    have hle : dist p (riemannianExp I M p (D • v)) ≤ Metric.diam (Set.univ : Set M) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    linarith
  have hcut_le : cutTime I M p v ≤ ENNReal.ofReal D := by
    by_contra hlt
    push Not at hlt
    have heq := dist_riemannianExp_eq_of_le_cutTime hv hD_pos.le hlt.le
    linarith
  exact (injectivityRadius_le_cutTime p hv).trans_lt (hcut_le.trans_lt ENNReal.ofReal_lt_top)

/-- On a compact nonempty boundaryless smooth Riemannian manifold of dimension at least `1`,
the real injectivity radius is strictly positive. -/
theorem realInjectivityRadius_pos_of_compactSpace [I.Boundaryless] [IsRiemannianManifold I M]
    [CompactSpace M] [Nonempty M] (hdim : 1 ≤ Module.finrank ℝ E) :
    0 < realInjectivityRadius I M :=
  ENNReal.toReal_pos
    (injectivityRadius_pos_of_compactSpace (I := I) (M := M)).ne'
    (injectivityRadius_lt_top_of_compactSpace I M hdim).ne

/-- On a compact nonempty boundaryless smooth Riemannian manifold of dimension at least `1`,
coercing `realInjectivityRadius I M` back to `ℝ≥0∞` recovers `injectivityRadius I M`. -/
theorem ofReal_realInjectivityRadius [I.Boundaryless] [IsRiemannianManifold I M]
    [CompactSpace M] [Nonempty M] (hdim : 1 ≤ Module.finrank ℝ E) :
    ENNReal.ofReal (realInjectivityRadius I M) = injectivityRadius I M :=
  ENNReal.ofReal_toReal (injectivityRadius_lt_top_of_compactSpace I M hdim).ne

/-- Any tangent ball `Metric.ball 0 r` with `0 < r < realInjectivityRadius I M` is a normal
domain at every point `p : M` of a complete boundaryless smooth Riemannian manifold. -/
theorem isNormalDomain_ball_of_lt_realInjectivityRadius [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (p : M) {r : ℝ} (hr : 0 < r) (hlt : r < realInjectivityRadius I M) :
    IsNormalDomain I M p (Metric.ball 0 r) := by
  have hlt' : ENNReal.ofReal r < injectivityRadiusAt I M p :=
    ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hlt)).mpr hlt).trans_le
      (ENNReal.ofReal_toReal_le.trans (injectivityRadius_le_injectivityRadiusAt p))
  exact isNormalDomain_ball_of_lt_injectivityRadiusAt hr hlt'

end RealInjectivityRadius

/-! ### 5. Iterated Covariant Derivative Norm `|∇^l f|_g` -/

section IteratedCovariantDeriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The `l`-th iterated Levi-Civita covariant derivative `∇^l f` of a scalar function `f : M → ℝ`,
valued in covariant `(0, l)`-tensors `TauCeti.Manifold.CovTensor I M l x`. -/
def iteratedCovTensorDeriv : (l : ℕ) → (M → ℝ) → (x : M) → CovTensor I M l x
  | 0 => fun f x ↦ f x
  | l + 1 => fun f x ↦ covTensorDeriv I M l (iteratedCovTensorDeriv l f) x

/-- The `0`-th iterated covariant derivative of `f` is `f` itself. -/
@[simp]
theorem iteratedCovTensorDeriv_zero (f : M → ℝ) (x : M) :
    iteratedCovTensorDeriv I M 0 f x = f x := by
  rfl

/-- The `(l + 1)`-th iterated covariant derivative of `f` is `∇ (∇^l f)`. -/
@[simp]
theorem iteratedCovTensorDeriv_succ (l : ℕ) (f : M → ℝ) (x : M) :
    iteratedCovTensorDeriv I M (l + 1) f x =
      covTensorDeriv I M l (iteratedCovTensorDeriv I M l f) x := by
  rfl

/-- The pointwise Frobenius norm `|∇^l f(x)|_g` of the `l`-th iterated covariant derivative of
`f : M → ℝ`. -/
def iteratedCovDerivNorm (l : ℕ) (f : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (covTensorNormSq I M l (iteratedCovTensorDeriv I M l f x))

/-- Definitional formula for `iteratedCovDerivNorm`. -/
theorem iteratedCovDerivNorm_def (l : ℕ) (f : M → ℝ) (x : M) :
    iteratedCovDerivNorm I M l f x =
      Real.sqrt (covTensorNormSq I M l (iteratedCovTensorDeriv I M l f x)) := by
  rfl

/-- Nonnegativity of `iteratedCovDerivNorm`. -/
theorem iteratedCovDerivNorm_nonneg (l : ℕ) (f : M → ℝ) (x : M) :
    0 ≤ iteratedCovDerivNorm I M l f x :=
  Real.sqrt_nonneg _

/-- At order `0`, `|∇^0 f(x)|_g = |f(x)|`. -/
@[simp]
theorem iteratedCovDerivNorm_zero (f : M → ℝ) (x : M) :
    iteratedCovDerivNorm I M 0 f x = |f x| := by
  rw [iteratedCovDerivNorm_def, iteratedCovTensorDeriv_zero, covTensorNormSq_def,
    covTensorInner_zero, Real.sqrt_mul_self_eq_abs]

/-- At order `1`, `|∇^1 f(x)|_g = ‖mgradient I f x‖`. -/
@[simp]
theorem iteratedCovDerivNorm_one (f : M → ℝ) (x : M) :
    iteratedCovDerivNorm I M 1 f x = ‖mgradient I f x‖ := by
  rw [iteratedCovDerivNorm_def, iteratedCovTensorDeriv_succ, covTensorNormSq_def]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covTensorInner_succ_eq_sum I M 0 b]
  have hsum :
      ∑ i, covTensorInner I M 0 (x := x)
        (covTensorDeriv I M 0 (iteratedCovTensorDeriv I M 0 f) x (b i))
        (covTensorDeriv I M 0 (iteratedCovTensorDeriv I M 0 f) x (b i)) =
      ‖mgradient I f x‖ ^ 2 := by
    have hfun : iteratedCovTensorDeriv I M 0 f = f := by
      funext y
      exact iteratedCovTensorDeriv_zero I M f y
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        covTensorInner I M 0 (x := x)
          (covTensorDeriv I M 0 (iteratedCovTensorDeriv I M 0 f) x (b i))
          (covTensorDeriv I M 0 (iteratedCovTensorDeriv I M 0 f) x (b i)) =
        ‖inner ℝ (b i) (mgradient I f x)‖ ^ 2 := by
      rw [covTensorInner_zero I M (x := x), covTensorDeriv_apply, hfun, covTensorConn_zero_apply,
        ← inner_mgradient_right, Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hterm]
    exact b.sum_sq_norm_inner_right (mgradient I f x)
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]

end IteratedCovariantDeriv

/-! ### 6. Domain-Authentic Witnesses on the Flat 3-Torus -/

section FlatTorusWitnesses

/-- Positive domain witness on the flat `3`-torus `UnitAddTorus.FlatRiemannian 3`:
its real injectivity radius is strictly positive, and `(Δ_g + α)^k` acts on any constant function
`c` by multiplication by `α ^ k`. -/
theorem flatRiemannian_three_positive_witness (k : ℕ) (α c : ℝ) :
    let I := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
    let M := UnitAddTorus.FlatRiemannian 3
    0 < realInjectivityRadius I M ∧
      ∀ x : M, polyShiftedLaplaceBeltrami I k α (fun _ ↦ c) x = α ^ k * c := by
  intro I M
  let _ : I.Boundaryless := ⟨by ext x; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨x, rfl⟩⟩⟩
  have hdim : 1 ≤ Module.finrank ℝ (Fin 3 → ℝ) := by
    simp
  refine ⟨realInjectivityRadius_pos_of_compactSpace I M hdim, fun x ↦ ?_⟩
  exact polyShiftedLaplaceBeltrami_const I k α c x

/-- Negative witness specialized to the compact flat `3`-torus `UnitAddTorus.FlatRiemannian 3`:
the zero kernel is not a polyharmonic Green's function for `(Δ_g + α)^k`. -/
theorem flatRiemannian_three_negative_witness (k : ℕ) (α : ℝ) :
    let I := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
    let M := UnitAddTorus.FlatRiemannian 3
    ¬ IsPolyharmonicGreenFunction I (M := M) k α (fun _ _ : M ↦ (0 : ℝ)) := by
  intro I M
  exact not_isPolyharmonicGreenFunction_zero I k α

end FlatTorusWitnesses

end Manifold
