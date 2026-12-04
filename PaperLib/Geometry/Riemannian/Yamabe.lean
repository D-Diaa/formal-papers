/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Meta.Megatheorem
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sum
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-!
# The Yamabe Theorem and Conformal Scalar Curvature Obstructions

This module develops conformal scalar curvature sign obstructions and zero-scalar conformal rigidity
on closed Riemannian manifolds of dimension `n ≥ 2` (under standard Lean axioms), states the
canonical **Yamabe Theorem** in dimension `n ≥ 3` as a `megatheorem`, derives normalized,
sign-uniqueness, prescribed-curvature, conformal-class, and diffeomorphism-transfer consequences
of a constant-scalar-curvature representative (bundled in the `@[megatheorem_corollary]` theorem
`yamabe_corollaries`), and constructs base-case and connectedness-sharpness witnesses (under
standard Lean axioms).

## Main definitions
- `PaperLib.Geometry.Riemannian.Yamabe.flatTorusThreeProdMetric`: flat product Riemannian metric on
  `Circle × Circle × Circle` in product charts.
- `PaperLib.Geometry.Riemannian.Yamabe.torusThreeChartedSpace`: Euclidean `3`-manifold charted space
  structure on `Circle × Circle × Circle` (kept `@[instance_reducible]`).
- `PaperLib.Geometry.Riemannian.Yamabe.flatTorusThreeMetric`: flat Riemannian metric on
  `Circle × Circle × Circle` in the Euclidean `3`-manifold charts.

## Main results
- Conformal scalar curvature sign obstructions, rigidity, and invariance (under standard Lean
  axioms):
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_ge_inv_mul_scalarCurvature_rescale`
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_le_inv_mul_scalarCurvature_rescale`
  - `PaperLib.Geometry.Riemannian.Yamabe.not_forall_scalarCurvature_rescale_nonpos_of_pos`
  - `PaperLib.Geometry.Riemannian.Yamabe.not_forall_scalarCurvature_rescale_nonneg_of_neg`
  - `PaperLib.Geometry.Riemannian.Yamabe.eq_and_scalarCurvature_rescale_eq_zero_of_nonneg`
  - `PaperLib.Geometry.Riemannian.Yamabe.eq_and_scalarCurvature_rescale_eq_zero_of_nonpos`
  - `PaperLib.Geometry.Riemannian.Yamabe.conformal_const_scalarCurvature_sign_unique`
  - `exists_rescale_scalarCurvature_eq_iff_of_mem_conformalClass`
    (in `PaperLib.Geometry.Riemannian.Yamabe`)
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_scalarCurvature_eq_pullback_iff`
- The Yamabe theorem (`megatheorem`) and its constant-scalar-curvature consequences:
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_const_scalarCurvature_yamabe`
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_const_scalarCurvature_normalized_of_const`
  - `PaperLib.Geometry.Riemannian.Yamabe.existsUnique_yamabeSign_of_const`
  - `exists_rescale_scalarCurvature_eq_of_yamabeSign_pos_of_const`
    (in `PaperLib.Geometry.Riemannian.Yamabe`)
  - `exists_rescale_scalarCurvature_eq_of_yamabeSign_neg_of_const`
    (in `PaperLib.Geometry.Riemannian.Yamabe`)
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_mem_conformalClass_const_scalarCurvature_of_const`
  - `exists_rescale_const_scalarCurvature_of_diffeomorph_of_const`
    (in `PaperLib.Geometry.Riemannian.Yamabe`)
  - `PaperLib.Geometry.Riemannian.Yamabe.yamabe_corollaries` (`@[megatheorem_corollary]`)
- Base-case witnesses and connectedness-sharpness counterexamples (under standard Lean axioms):
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_const_scalarCurvature_sphere`
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_scalarCurvature_eq_of_pos_sphere`
  - `PaperLib.Geometry.Riemannian.Yamabe.scalarCurvature_eq_zero_of_finrank_le_one`
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_const_scalarCurvature_of_finrank_le_one`
  - `PaperLib.Geometry.Riemannian.Yamabe.scalarCurvature_flatTorusThreeProdMetric`
  - `PaperLib.Geometry.Riemannian.Yamabe.exists_rescale_const_scalarCurvature_flatTorusThree`
  - `PaperLib.Geometry.Riemannian.Yamabe.not_exists_rescale_const_scalarCurvature_sumTangentSpace`
  - `PaperLib.Geometry.Riemannian.Yamabe.isManifold_torusThreeChartedSpace`
  - `PaperLib.Geometry.Riemannian.Yamabe.scalarCurvature_flatTorusThreeMetric`
  - `PaperLib.Geometry.Riemannian.Yamabe.not_connectedSpace_sphereThree_sum_torusThree`
  - `not_exists_rescale_const_scalarCurvature_sphereThree_sum_flatTorusThree`
    (in `PaperLib.Geometry.Riemannian.Yamabe`)

## References
- H. Yamabe, *On a deformation of Riemannian structures on compact manifolds*, Osaka Math. J. 12
  (1960), 21–37. doi:10.18910/8577
- N. S. Trudinger, *Remarks concerning the conformal deformation of Riemannian structures on compact
  manifolds*, Ann. Scuola Norm. Sup. Pisa (3) 22 (1968), 265–274.
- T. Aubin, *Équations différentielles non linéaires et problème de Yamabe concernant la courbure
  scalaire*, J. Math. Pures Appl. (9) 55 (1976), no. 3, 269–296.
- R. Schoen, *Conformal deformation of a Riemannian metric to constant scalar curvature*,
  J. Differential Geom. 20 (1984), no. 2, 479–495. doi:10.4310/jdg/1214439291
- J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. (N.S.) 17 (1987), no. 1,
  37–91. doi:10.1090/s0273-0979-1987-15514-5
- T. Aubin, *Nonlinear Analysis on Manifolds. Monge–Ampère Equations*, Grundlehren der
  mathematischen Wissenschaften, Vol. 252, Springer-Verlag, New York, 1982.
  doi:10.1007/978-1-4612-5734-9

## Tags
Riemannian geometry, scalar curvature, conformal metric, Yamabe problem, maximum principle
-/

public section

open Bundle Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian.Yamabe

/-! ### 1. Conformal Scalar Curvature Sign Obstructions and Rigidity (under standard Lean axioms) -/

section ConformalObstructions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma contMDiff_half_log {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.log (f y) / 2) :=
  (hf.log fun y ↦ (hf_pos y).ne').div_const 2

omit [TopologicalSpace M] [T2Space M] in
private lemma eq_exp_two_mul_half_log {f : M → ℝ} (hf_pos : ∀ x, 0 < f x) (y : M) :
    f y = Real.exp (2 * (Real.log (f y) / 2)) := by
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log (hf_pos y)]

/-- On a closed boundaryless smooth Riemannian manifold, any `C²` function with nonpositive
Laplace–Beltrami operator is harmonic. -/
private lemma laplaceBeltrami_eq_zero_of_nonpos [I.Boundaryless] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hnonpos : ∀ x,
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami I φ x) ≤ 0) :
    ∀ x,
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami I φ x) = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont : Continuous fun x ↦ -TauCeti.Manifold.laplaceBeltrami I φ x :=
    (TauCeti.Manifold.continuous_laplaceBeltrami hφ).neg
  have hint : ∫ x, -TauCeti.Manifold.laplaceBeltrami I φ x ∂riemannianVolume I M = 0 := by
    rw [integral_neg,
      TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hφ (HasCompactSupport.of_compactSpace φ),
      neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ neg_nonneg.mpr (hnonpos x))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  exact fun x ↦ neg_eq_zero.mp (congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) x)

/-- Constant-factor rescaling of a metric with constant scalar curvature `c₀` to scalar curvature
`c`, whenever `c₀` and `c` have the same strict sign (`0 < c₀ / c`). -/
private lemma exists_rescale_const_div
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {c₀ c : ℝ} (hc₀ : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c₀)
    (hratio : 0 < c₀ / c) (hc₀_ne : c₀ ≠ 0) (hc_ne : c ≠ 0) :
    ∃ (f' : M → ℝ) (hf' : ContMDiff I 𝓘(ℝ) ∞ f') (hf'_pos : ∀ x, 0 < f' x),
      ∀ x : M, (g.rescale f' hf' hf'_pos).scalarCurvature x = c := by
  refine ⟨fun x ↦ (c₀ / c) * f x, contMDiff_const.mul hf,
    fun x ↦ mul_pos hratio (hf_pos x), fun x ↦ ?_⟩
  rw [← ContMDiffRiemannianMetric.rescale_rescale g (hf := hf) (hf_pos := hf_pos)
    (fun _ ↦ c₀ / c) contMDiff_const (fun _ ↦ hratio),
    ContMDiffRiemannianMetric.scalarCurvature_rescale_const, hc₀ x]
  field_simp [hc₀_ne, hc_ne]

/-- **Maximum-principle lower bound under conformal change.** On a nonempty compact Hausdorff
boundaryless smooth manifold of dimension at least `2`, any smooth positive conformal rescaling
`f g` attains a scalar curvature at least `(f x)⁻¹ * g.scalarCurvature x` at some point `x`
(namely a global maximum of `log f / 2`). -/
theorem exists_ge_inv_mul_scalarCurvature_rescale [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    ∃ x : M, (f x)⁻¹ * g.scalarCurvature x ≤ (g.rescale f hf hf_pos).scalarCurvature x := by
  let φ : M → ℝ := fun y ↦ Real.log (f y) / 2
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_half_log hf hf_pos
  have hfφ : ∀ y, f y = Real.exp (2 * φ y) := eq_exp_two_mul_half_log hf_pos
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.continuous.continuousOn
  have hmax : IsLocalMax φ x := hx.isLocalMax Filter.univ_mem
  refine ⟨x, ?_⟩
  rw [g.scalarCurvature_rescale hf hf_pos hfφ x]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hΔ : TauCeti.Manifold.laplaceBeltrami I φ x ≤ 0 :=
    TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax (hφ.of_le (by simp)).contMDiffAt hmax
  have hgrad : TauCeti.Manifold.mgradient I φ x = 0 :=
    TauCeti.Manifold.mgradient_eq_zero_iff.mpr
      (mem_criticalPoints.mp (hmax.mem_criticalPoints (I := I)))
  have hn1 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hterm : 2 * ((Module.finrank ℝ E : ℝ) - 1) * TauCeti.Manifold.laplaceBeltrami I φ x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hΔ
  rw [hgrad, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr (hf_pos x)).le

/-- **Minimum-principle upper bound under conformal change.** On a nonempty compact Hausdorff
boundaryless smooth manifold of dimension at least `2`, any smooth positive conformal rescaling
`f g` attains a scalar curvature at most `(f x)⁻¹ * g.scalarCurvature x` at some point `x`
(namely a global minimum of `log f / 2`). -/
theorem exists_le_inv_mul_scalarCurvature_rescale [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    ∃ x : M, (g.rescale f hf hf_pos).scalarCurvature x ≤ (f x)⁻¹ * g.scalarCurvature x := by
  let φ : M → ℝ := fun y ↦ Real.log (f y) / 2
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_half_log hf hf_pos
  have hfφ : ∀ y, f y = Real.exp (2 * φ y) := eq_exp_two_mul_half_log hf_pos
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hφ.continuous.continuousOn
  have hmin : IsLocalMin φ x := hx.isLocalMin Filter.univ_mem
  refine ⟨x, ?_⟩
  rw [g.scalarCurvature_rescale hf hf_pos hfφ x]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hΔ : 0 ≤ TauCeti.Manifold.laplaceBeltrami I φ x :=
    TauCeti.Manifold.laplaceBeltrami_nonneg_of_isLocalMin (hφ.of_le (by simp)).contMDiffAt hmin
  have hgrad : TauCeti.Manifold.mgradient I φ x = 0 :=
    TauCeti.Manifold.mgradient_eq_zero_iff.mpr
      (mem_criticalPoints.mp (hmin.mem_criticalPoints (I := I)))
  have hn1 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hterm : 0 ≤ 2 * ((Module.finrank ℝ E : ℝ) - 1) * TauCeti.Manifold.laplaceBeltrami I φ x :=
    mul_nonneg (by linarith) hΔ
  rw [hgrad, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr (hf_pos x)).le

/-- **Positive scalar curvature sign obstruction.** On a nonempty compact Hausdorff boundaryless
smooth manifold of dimension at least `2`, a metric of strictly positive scalar curvature cannot be
conformally rescaled to a metric of everywhere nonpositive scalar curvature. -/
theorem not_forall_scalarCurvature_rescale_nonpos_of_pos [I.Boundaryless] [CompactSpace M]
    [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hpos : ∀ x, 0 < g.scalarCurvature x)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    ¬ ∀ x, (g.rescale f hf hf_pos).scalarCurvature x ≤ 0 := by
  intro hle
  obtain ⟨x, hx⟩ := exists_ge_inv_mul_scalarCurvature_rescale hdim g hf hf_pos
  have h1 : 0 < (f x)⁻¹ * g.scalarCurvature x := mul_pos (inv_pos.mpr (hf_pos x)) (hpos x)
  linarith [hle x]

/-- **Negative scalar curvature sign obstruction.** On a nonempty compact Hausdorff boundaryless
smooth manifold of dimension at least `2`, a metric of strictly negative scalar curvature cannot be
conformally rescaled to a metric of everywhere nonnegative scalar curvature. -/
theorem not_forall_scalarCurvature_rescale_nonneg_of_neg [I.Boundaryless] [CompactSpace M]
    [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hneg : ∀ x, g.scalarCurvature x < 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    ¬ ∀ x, 0 ≤ (g.rescale f hf hf_pos).scalarCurvature x := by
  intro hge
  obtain ⟨x, hx⟩ := exists_le_inv_mul_scalarCurvature_rescale hdim g hf hf_pos
  have h1 : (f x)⁻¹ * g.scalarCurvature x < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr (hf_pos x)) (hneg x)
  linarith [hge x]

/-- **Zero-scalar conformal rigidity (nonnegative rescaling).** On a compact preconnected Hausdorff
boundaryless smooth manifold of dimension at least `2`, if `g` has identically zero scalar
curvature and a smooth positive conformal rescaling `f g` has nonnegative scalar curvature, then
`f` is constant and `f g` has identically zero scalar curvature. -/
theorem eq_and_scalarCurvature_rescale_eq_zero_of_nonneg [I.Boundaryless] [CompactSpace M]
    [PreconnectedSpace M] (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hzero : ∀ x, g.scalarCurvature x = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hnonneg : ∀ x, 0 ≤ (g.rescale f hf hf_pos).scalarCurvature x) :
    (∀ x y, f x = f y) ∧ ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = 0 := by
  let φ : M → ℝ := fun y ↦ Real.log (f y) / 2
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_half_log hf hf_pos
  have hfφ : ∀ y, f y = Real.exp (2 * φ y) := eq_exp_two_mul_half_log hf_pos
  have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hΔ_nonpos : ∀ x,
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami I φ x) ≤ 0 := fun x ↦ by
    have hx := hnonneg x
    rw [g.scalarCurvature_rescale hf hf_pos hfφ x, hzero x] at hx
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    have hinner := nonneg_of_mul_nonneg_right hx (inv_pos.mpr (hf_pos x))
    have hgrad_nonneg : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
        ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 := by
      have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 := by linarith
      positivity
    nlinarith
  have hΔ_zero := laplaceBeltrami_eq_zero_of_nonpos g (hφ.of_le (by simp)) hΔ_nonpos
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hφ_const := TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero (hφ.of_le (by simp)) hΔ_zero
  have hgrad_zero :=
    TauCeti.Manifold.mgradient_eq_zero_of_laplaceBeltrami_eq_zero (hφ.of_le (by simp)) hΔ_zero
  refine ⟨fun x y ↦ by rw [hfφ x, hfφ y, hφ_const x y], fun x ↦ ?_⟩
  rw [g.scalarCurvature_rescale hf hf_pos hfφ x, hzero x, hΔ_zero x, hgrad_zero x]
  simp

/-- **Zero-scalar conformal rigidity (nonpositive rescaling).** On a compact preconnected Hausdorff
boundaryless smooth manifold of dimension at least `2`, if `g` has identically zero scalar
curvature and a smooth positive conformal rescaling `f g` has nonpositive scalar curvature, then
`f` is constant and `f g` has identically zero scalar curvature. -/
theorem eq_and_scalarCurvature_rescale_eq_zero_of_nonpos [I.Boundaryless] [CompactSpace M]
    [PreconnectedSpace M] (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hzero : ∀ x, g.scalarCurvature x = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hnonpos : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x ≤ 0) :
    (∀ x y, f x = f y) ∧ ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = 0 := by
  let g' := g.rescale f hf hf_pos
  let finv : M → ℝ := fun y ↦ (f y)⁻¹
  have hfinv : ContMDiff I 𝓘(ℝ) ∞ finv := hf.inv₀ fun y ↦ (hf_pos y).ne'
  have hfinv_pos : ∀ y, 0 < finv y := fun y ↦ inv_pos.mpr (hf_pos y)
  let ψ : M → ℝ := fun y ↦ Real.log (finv y) / 2
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := contMDiff_half_log hfinv hfinv_pos
  have hfψ : ∀ y, finv y = Real.exp (2 * ψ y) := eq_exp_two_mul_half_log hfinv_pos
  have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hscal_eq : ∀ x,
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩;
        g'.scalarCurvature x =
          2 * ((Module.finrank ℝ E : ℝ) - 1) * TauCeti.Manifold.laplaceBeltrami I ψ x +
            ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
              ‖TauCeti.Manifold.mgradient I ψ x‖ ^ 2) := fun x ↦ by
    have hx : (g'.rescale finv hfinv hfinv_pos).scalarCurvature x = 0 := by
      rw [g.rescale_inv_rescale, hzero x]
    rw [g'.scalarCurvature_rescale hfinv hfinv_pos hfψ x] at hx
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    have h0 := (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (hfinv_pos x).ne')
    linarith
  have hΔ_nonpos : ∀ x,
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩;
        TauCeti.Manifold.laplaceBeltrami I ψ x) ≤ 0 := fun x ↦ by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    have hx : g'.scalarCurvature x ≤ 0 := hnonpos x
    rw [hscal_eq x] at hx
    have hgrad_nonneg : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
        ‖TauCeti.Manifold.mgradient I ψ x‖ ^ 2 := by
      have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 := by linarith
      positivity
    nlinarith
  have hΔ_zero := laplaceBeltrami_eq_zero_of_nonpos g' (hψ.of_le (by simp)) hΔ_nonpos
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hψ_const := TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero (hψ.of_le (by simp)) hΔ_zero
  have hgrad_zero :=
    TauCeti.Manifold.mgradient_eq_zero_of_laplaceBeltrami_eq_zero (hψ.of_le (by simp)) hΔ_zero
  refine ⟨fun x y ↦ inv_injective (by change finv x = finv y; rw [hfψ x, hfψ y, hψ_const x y]),
    fun x ↦ ?_⟩
  change g'.scalarCurvature x = 0
  rw [hscal_eq x, hΔ_zero x, hgrad_zero x]
  simp

/-- **Uniqueness of the constant scalar curvature sign in a conformal class.** On a nonempty
compact Hausdorff boundaryless smooth manifold of dimension at least `2`, any two metrics in the
same conformal class with constant scalar curvatures `c₁` and `c₂` have the same sign. -/
theorem conformal_const_scalarCurvature_sign_unique [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {g g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg₁ : g₁ ∈ g.conformalClass) (hg₂ : g₂ ∈ g.conformalClass) {c₁ c₂ : ℝ}
    (hc₁ : ∀ x, g₁.scalarCurvature x = c₁) (hc₂ : ∀ x, g₂.scalarCurvature x = c₂) :
    (0 < c₁ ↔ 0 < c₂) ∧ (c₁ = 0 ↔ c₂ = 0) ∧ (c₁ < 0 ↔ c₂ < 0) := by
  have hpos_imp : ∀ {h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
      {a₁ a₂ : ℝ}, h₂ ∈ h₁.conformalClass → (∀ x, h₁.scalarCurvature x = a₁) →
      (∀ x, h₂.scalarCurvature x = a₂) → 0 < a₁ → 0 < a₂ := by
    intro h₁ h₂ a₁ a₂ hmem ha₁ ha₂ hpos
    obtain ⟨f, hf, hf_pos, rfl⟩ := ContMDiffRiemannianMetric.mem_conformalClass_iff.mp hmem
    by_contra hle
    exact not_forall_scalarCurvature_rescale_nonpos_of_pos hdim h₁
      (fun x ↦ ha₁ x ▸ hpos) hf hf_pos (fun x ↦ ha₂ x ▸ not_lt.mp hle)
  have hneg_imp : ∀ {h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
      {a₁ a₂ : ℝ}, h₂ ∈ h₁.conformalClass → (∀ x, h₁.scalarCurvature x = a₁) →
      (∀ x, h₂.scalarCurvature x = a₂) → a₁ < 0 → a₂ < 0 := by
    intro h₁ h₂ a₁ a₂ hmem ha₁ ha₂ hneg
    obtain ⟨f, hf, hf_pos, rfl⟩ := ContMDiffRiemannianMetric.mem_conformalClass_iff.mp hmem
    by_contra hge
    exact not_forall_scalarCurvature_rescale_nonneg_of_neg hdim h₁
      (fun x ↦ ha₁ x ▸ hneg) hf hf_pos (fun x ↦ ha₂ x ▸ not_lt.mp hge)
  have h12 : g₂ ∈ g₁.conformalClass :=
    ContMDiffRiemannianMetric.mem_conformalClass_trans
      (ContMDiffRiemannianMetric.mem_conformalClass_comm.mp hg₁) hg₂
  have h21 : g₁ ∈ g₂.conformalClass := ContMDiffRiemannianMetric.mem_conformalClass_comm.mp h12
  have hpos_iff : 0 < c₁ ↔ 0 < c₂ := ⟨hpos_imp h12 hc₁ hc₂, hpos_imp h21 hc₂ hc₁⟩
  have hneg_iff : c₁ < 0 ↔ c₂ < 0 := ⟨hneg_imp h12 hc₁ hc₂, hneg_imp h21 hc₂ hc₁⟩
  refine ⟨hpos_iff, ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩, hneg_iff⟩
  · rcases lt_trichotomy c₂ 0 with hlt | rfl | hgt
    · exact absurd (hneg_iff.mpr hlt) (by linarith)
    · rfl
    · exact absurd (hpos_iff.mpr hgt) (by linarith)
  · rcases lt_trichotomy c₁ 0 with hlt | rfl | hgt
    · exact absurd (hneg_iff.mp hlt) (by linarith)
    · rfl
    · exact absurd (hpos_iff.mp hgt) (by linarith)

/-- Existence of a conformal rescaling with prescribed constant scalar curvature `c` depends only
on the conformal class `[g]`. -/
theorem exists_rescale_scalarCurvature_eq_iff_of_mem_conformalClass
    {g g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg' : g' ∈ g.conformalClass) (c : ℝ) :
    (∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x, (g'.rescale f hf hf_pos).scalarCurvature x = c) ↔
    (∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c) := by
  have hfwd : ∀ {h₁ h₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)},
      h₂ ∈ h₁.conformalClass →
      (∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x, (h₂.rescale f hf hf_pos).scalarCurvature x = c) →
      (∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x, (h₁.rescale f hf hf_pos).scalarCurvature x = c) := by
    rintro h₁ h₂ hmem ⟨f, hf, hf_pos, hsc⟩
    obtain ⟨u, hu, hu_pos, rfl⟩ := ContMDiffRiemannianMetric.mem_conformalClass_iff.mp hmem
    refine ⟨fun x ↦ f x * u x, hf.mul hu, fun x ↦ mul_pos (hf_pos x) (hu_pos x), fun x ↦ ?_⟩
    simpa only [ContMDiffRiemannianMetric.rescale_rescale] using hsc x
  exact ⟨hfwd hg', hfwd (ContMDiffRiemannianMetric.mem_conformalClass_comm.mp hg')⟩

/-- Pulling back a smooth metric along a smooth diffeomorphism preserves and reflects the existence
of a conformal rescaling with prescribed constant scalar curvature `c`. -/
theorem exists_rescale_scalarCurvature_eq_pullback_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hΦ : ContMDiff I J (∞ + 1) Φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J Φ x)) (c : ℝ) :
    (∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x, ((g.pullback Φ hΦ hinj).rescale f hf hf_pos).scalarCurvature x = c) ↔
    (∃ (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y),
      ∀ y, (g.rescale f hf hf_pos).scalarCurvature y = c) := by
  constructor
  · rintro ⟨f, hf, hf_pos, hsc⟩
    refine ⟨f ∘ Φ.symm, hf.comp Φ.symm.contMDiff, fun y ↦ hf_pos (Φ.symm y), fun y ↦ ?_⟩
    have hpull : (g.rescale (f ∘ Φ.symm) (hf.comp Φ.symm.contMDiff)
        (fun z ↦ hf_pos (Φ.symm z))).pullback Φ hΦ hinj =
        (g.pullback Φ hΦ hinj).rescale f hf hf_pos := by
      ext x v w; simp
    have h := ContMDiffRiemannianMetric.scalarCurvature_pullback
      (g.rescale (f ∘ Φ.symm) (hf.comp Φ.symm.contMDiff) (fun z ↦ hf_pos (Φ.symm z)))
      Φ hΦ hinj (Φ.symm y)
    rw [hpull, Φ.apply_symm_apply] at h
    exact h.symm.trans (hsc (Φ.symm y))
  · rintro ⟨f, hf, hf_pos, hsc⟩
    refine ⟨f ∘ Φ, hf.comp Φ.contMDiff, fun x ↦ hf_pos (Φ x), fun x ↦ ?_⟩
    have hpull : (g.rescale f hf hf_pos).pullback Φ hΦ hinj =
        (g.pullback Φ hΦ hinj).rescale (f ∘ Φ) (hf.comp Φ.contMDiff) (fun z ↦ hf_pos (Φ z)) := by
      ext z v w; simp
    rw [← hpull, ContMDiffRiemannianMetric.scalarCurvature_pullback]
    exact hsc (Φ x)

end ConformalObstructions

/-! ### 2. The Yamabe Theorem (`megatheorem`) and Corollaries -/

/-- **The Yamabe Theorem** (Yamabe 1960, *Osaka Math. J.* 12, 21–37; Trudinger 1968,
*Ann. Scuola Norm. Sup. Pisa* 22, 265–274; Aubin 1976, *J. Math. Pures Appl.* 55, 269–296;
Schoen 1984, *J. Differential Geom.* 20, 479–495): on every compact connected Hausdorff
boundaryless smooth manifold `M` of dimension at least `3`, every smooth Riemannian metric `g` is
conformally equivalent to a smooth Riemannian metric of constant scalar curvature. -/
megatheorem exists_rescale_const_scalarCurvature_yamabe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c

section YamabePureConsequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Normalized Yamabe trichotomy (under standard Lean axioms).** Any smooth Riemannian metric
admitting a smooth positive conformal rescaling of constant scalar curvature is conformally
equivalent to a smooth metric of constant scalar curvature `-1`, `0`, or `1`. -/
theorem exists_rescale_const_scalarCurvature_normalized_of_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    ∃ s ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = s := by
  obtain ⟨f, hf, hf_pos, c, hc⟩ := hconst
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · exact ⟨-1, by simp, exists_rescale_const_div g hf hf_pos hc
      (div_pos_of_neg_of_neg hlt (by norm_num)) hlt.ne (by norm_num)⟩
  · exact ⟨0, by simp, f, hf, hf_pos, hc⟩
  · exact ⟨1, by simp, exists_rescale_const_div g hf hf_pos hc
      (div_pos hgt one_pos) hgt.ne' one_ne_zero⟩

/-- **Uniqueness of the normalized Yamabe sign (under standard Lean axioms).** On a nonempty
compact Hausdorff boundaryless smooth manifold of dimension at least `2`, any smooth Riemannian
metric admitting a smooth positive conformal rescaling of constant scalar curvature admits a unique
normalized constant scalar curvature `s ∈ {-1, 0, 1}`. -/
theorem existsUnique_yamabeSign_of_const [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    ∃! s : ℝ, s ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) ∧
      ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = s := by
  obtain ⟨s, hs, f, hf, hf_pos, hsc⟩ :=
    exists_rescale_const_scalarCurvature_normalized_of_const g hconst
  refine ⟨s, ⟨hs, f, hf, hf_pos, hsc⟩, ?_⟩
  rintro s' ⟨hs', f', hf', hf'_pos, hsc'⟩
  have hsign := conformal_const_scalarCurvature_sign_unique hdim
    (ContMDiffRiemannianMetric.rescale_mem_conformalClass g (hf := hf') (hf_pos := hf'_pos))
    (ContMDiffRiemannianMetric.rescale_mem_conformalClass g (hf := hf) (hf_pos := hf_pos))
    hsc' hsc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hs'
  rcases hs' with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    simp_all <;> linarith

/-- **Prescribed positive constant scalar curvature (under standard Lean axioms).** On a nonempty
compact Hausdorff boundaryless smooth manifold of dimension at least `2`, any metric of strictly
positive scalar curvature admitting a constant-scalar-curvature conformal representative is
conformally equivalent to a metric of constant scalar curvature `c`, for every `c > 0`. -/
theorem exists_rescale_scalarCurvature_eq_of_yamabeSign_pos_of_const
    [I.Boundaryless] [CompactSpace M] [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c)
    (hpos : ∀ x, 0 < g.scalarCurvature x) {c : ℝ} (hc : 0 < c) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c := by
  obtain ⟨f, hf, hf_pos, c₀, hc₀⟩ := hconst
  have hc₀_pos : 0 < c₀ := by
    by_contra hle
    exact not_forall_scalarCurvature_rescale_nonpos_of_pos hdim g hpos hf hf_pos
      (fun x ↦ hc₀ x ▸ not_lt.mp hle)
  exact exists_rescale_const_div g hf hf_pos hc₀ (div_pos hc₀_pos hc) hc₀_pos.ne' hc.ne'

/-- **Prescribed negative constant scalar curvature (under standard Lean axioms).** On a nonempty
compact Hausdorff boundaryless smooth manifold of dimension at least `2`, any metric of strictly
negative scalar curvature admitting a constant-scalar-curvature conformal representative is
conformally equivalent to a metric of constant scalar curvature `c`, for every `c < 0`. -/
theorem exists_rescale_scalarCurvature_eq_of_yamabeSign_neg_of_const
    [I.Boundaryless] [CompactSpace M] [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c)
    (hneg : ∀ x, g.scalarCurvature x < 0) {c : ℝ} (hc : c < 0) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c := by
  obtain ⟨f, hf, hf_pos, c₀, hc₀⟩ := hconst
  have hc₀_neg : c₀ < 0 := by
    by_contra hge
    exact not_forall_scalarCurvature_rescale_nonneg_of_neg hdim g hneg hf hf_pos
      (fun x ↦ hc₀ x ▸ not_lt.mp hge)
  exact exists_rescale_const_div g hf hf_pos hc₀ (div_pos_of_neg_of_neg hc₀_neg hc)
    hc₀_neg.ne hc.ne

/-- **Conformal-class representative of constant scalar curvature (under standard Lean axioms).**
If a smooth Riemannian metric `g` admits a smooth positive conformal rescaling of constant scalar
curvature, then its conformal class contains a smooth metric of constant scalar curvature. -/
theorem exists_mem_conformalClass_const_scalarCurvature_of_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    ∃ g' ∈ g.conformalClass, ∃ c : ℝ, ∀ x : M, g'.scalarCurvature x = c := by
  obtain ⟨f, hf, hf_pos, c, hc⟩ := hconst
  exact ⟨g.rescale f hf hf_pos, ContMDiffRiemannianMetric.rescale_mem_conformalClass g, c, hc⟩

/-- **Diffeomorphism transfer of normalized Yamabe representatives (under standard Lean axioms).**
If a smooth Riemannian metric `g` on `M` admits a smooth positive conformal rescaling of constant
scalar curvature and `Φ : N ≃ₘ^∞⟮J, I⟯ M` is a smooth diffeomorphism, then the pullback of `g`
along `Φ` admits a smooth positive conformal rescaling with constant scalar curvature in
`{-1, 0, 1}`. -/
theorem exists_rescale_const_scalarCurvature_of_diffeomorph_of_const
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (c : ℝ),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c)
    (Φ : N ≃ₘ^∞⟮J, I⟯ M) (hΦ : ContMDiff J I (∞ + 1) Φ)
    (hinj : ∀ y, Function.Injective (mfderiv J I Φ y)) :
    ∃ s ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      ∃ (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y),
        ∀ y : N, ((g.pullback Φ hΦ hinj).rescale f hf hf_pos).scalarCurvature y = s := by
  obtain ⟨s, hs, f, hf, hf_pos, hsc⟩ :=
    exists_rescale_const_scalarCurvature_normalized_of_const g hconst
  exact ⟨s, hs, (exists_rescale_scalarCurvature_eq_pullback_iff g Φ hΦ hinj s).mpr
    ⟨f, hf, hf_pos, hsc⟩⟩

end YamabePureConsequences

/-- **Headline Yamabe corollaries.** On any compact connected Hausdorff boundaryless smooth
manifold `M` of dimension at least `3`, every smooth Riemannian metric `g` satisfies all six
unconditional consequences of the Yamabe theorem:
1. normalized constant scalar curvature `s ∈ {-1, 0, 1}` in the conformal class;
2. uniqueness of the normalized Yamabe sign `s ∈ {-1, 0, 1}`;
3. prescribed positive constant scalar curvature `c > 0` when `g.scalarCurvature > 0`;
4. prescribed negative constant scalar curvature `c < 0` when `g.scalarCurvature < 0`;
5. a constant-scalar-curvature metric in `g.conformalClass`; and
6. diffeomorphism transfer of normalized constant-scalar-curvature representatives to any
   smoothly diffeomorphic manifold `N`. -/
@[megatheorem_corollary]
theorem yamabe_corollaries.{u₁, u₂, u₃, v₁, v₂, v₃}
    {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u₃} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    (∃ s ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = s) ∧
    (∃! s : ℝ, s ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) ∧
      ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = s) ∧
    ((∀ x, 0 < g.scalarCurvature x) → ∀ {c : ℝ}, 0 < c →
      ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c) ∧
    ((∀ x, g.scalarCurvature x < 0) → ∀ {c : ℝ}, c < 0 →
      ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
        ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = c) ∧
    (∃ g' ∈ g.conformalClass, ∃ c : ℝ, ∀ x : M, g'.scalarCurvature x = c) ∧
    (∀ {F : Type v₁} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {H' : Type v₂} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
      {N : Type v₃} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
      (Φ : N ≃ₘ^∞⟮J, I⟯ M) (hΦ : ContMDiff J I (∞ + 1) Φ)
      (hinj : ∀ y, Function.Injective (mfderiv J I Φ y)),
      ∃ s ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
        ∃ (f : N → ℝ) (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y),
          ∀ y : N, ((g.pullback Φ hΦ hinj).rescale f hf hf_pos).scalarCurvature y = s) :=
  let h := exists_rescale_const_scalarCurvature_yamabe hdim g
  ⟨exists_rescale_const_scalarCurvature_normalized_of_const g h,
    existsUnique_yamabeSign_of_const (Nat.le_of_succ_le hdim) g h,
    exists_rescale_scalarCurvature_eq_of_yamabeSign_pos_of_const (Nat.le_of_succ_le hdim) g h,
    exists_rescale_scalarCurvature_eq_of_yamabeSign_neg_of_const (Nat.le_of_succ_le hdim) g h,
    exists_mem_conformalClass_const_scalarCurvature_of_const g h,
    fun Φ hΦ hinj ↦
      exists_rescale_const_scalarCurvature_of_diffeomorph_of_const g h Φ hΦ hinj⟩

/-! ### 3. Base-Case Witnesses (under standard Lean axioms) -/

section BaseCaseWitnesses

/-- **Yamabe witness on the round `n`-sphere (under standard Lean axioms).** The smooth round
metric on the unit sphere `Sⁿ` in an `(n + 1)`-dimensional real inner product space has constant
scalar curvature `n (n - 1)`, realized by the trivial conformal factor `1`. -/
theorem exists_rescale_const_scalarCurvature_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] :
    ∃ (f : sphere (0 : E) 1 → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x : sphere (0 : E) 1,
        (((sphereRoundMetric (E := E) (n := n)).ofLE le_top).rescale f hf hf_pos).scalarCurvature
          x = (n : ℝ) * ((n : ℝ) - 1) := by
  refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun x ↦ ?_⟩
  rw [ContMDiffRiemannianMetric.rescale_one, scalarCurvature_sphereRoundMetric_ofLE]

/-- **Prescribed positive scalar curvature on the round `n`-sphere (under standard Lean axioms).**
For `n ≥ 2` and every `c > 0`, the round metric on `Sⁿ` admits an explicit constant conformal
rescaling with scalar curvature `c` (and in particular `c = 1`). -/
theorem exists_rescale_scalarCurvature_eq_of_pos_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∃ (f : sphere (0 : E) 1 → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x : sphere (0 : E) 1,
        (((sphereRoundMetric (E := E) (n := n)).ofLE le_top).rescale f hf hf_pos).scalarCurvature
          x = c := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsc_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hratio : 0 < ((n : ℝ) * ((n : ℝ) - 1)) / c := div_pos hsc_pos hc
  refine ⟨fun _ ↦ ((n : ℝ) * ((n : ℝ) - 1)) / c, contMDiff_const, fun _ ↦ hratio, fun x ↦ ?_⟩
  rw [ContMDiffRiemannianMetric.scalarCurvature_rescale_const,
    scalarCurvature_sphereRoundMetric_ofLE]
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn0, hn1, hc.ne']

/-- **Low-dimensional vanishing of scalar curvature.** Every smooth Riemannian metric on a manifold
of dimension at most `1` has identically zero scalar curvature. -/
theorem scalarCurvature_eq_zero_of_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E ≤ 1)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.scalarCurvature x = 0 := by
  rw [ContMDiffRiemannianMetric.scalarCurvature_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor_eq_zero_of_finrank_le_one x
      hdim)

/-- **Low-dimensional Yamabe witness (under standard Lean axioms).** On any smooth manifold of
dimension at most `1`, every smooth Riemannian metric already has constant scalar curvature `0`
under the trivial rescaling `1`. -/
theorem exists_rescale_const_scalarCurvature_of_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E ≤ 1)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = 0 := by
  refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun x ↦ ?_⟩
  rw [ContMDiffRiemannianMetric.rescale_one, scalarCurvature_eq_zero_of_finrank_le_one hdim g x]

private local instance instFactFinrankComplexYamabe : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

private local instance instChartedSpaceCircleYamabe :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

private def circleSmoothMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  (sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top

/-- The flat product metric on the `3`-torus `Circle × Circle × Circle` in its standard product
charts `(𝓡 1).prod ((𝓡 1).prod (𝓡 1))`. -/
def flatTorusThreeProdMetric :
    ContMDiffRiemannianMetric ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞
      (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun p : Circle × Circle × Circle ↦ TangentSpace ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) p) :=
  circleSmoothMetric.prodTangentSpace (circleSmoothMetric.prodTangentSpace circleSmoothMetric)

/-- The flat product metric on `Circle × Circle × Circle` has identically zero scalar curvature. -/
@[simp]
theorem scalarCurvature_flatTorusThreeProdMetric (p : Circle × Circle × Circle) :
    flatTorusThreeProdMetric.scalarCurvature p = 0 := by
  have hC : ∀ z : Circle, circleSmoothMetric.scalarCurvature z = 0 := fun z ↦
    scalarCurvature_eq_zero_of_finrank_le_one (by rw [finrank_euclideanSpace_fin])
      circleSmoothMetric z
  simp [flatTorusThreeProdMetric, ContMDiffRiemannianMetric.scalarCurvature_prodTangentSpace, hC]

/-- **Yamabe witness on the flat `3`-torus (under standard Lean axioms).** The flat `3`-torus
`Circle × Circle × Circle` admits a smooth positive conformal rescaling (namely `1`) with constant
scalar curvature `0`. -/
theorem exists_rescale_const_scalarCurvature_flatTorusThree :
    ∃ (f : Circle × Circle × Circle → ℝ)
      (hf : ContMDiff ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ) ∞ f)
      (hf_pos : ∀ p, 0 < f p),
      ∀ p : Circle × Circle × Circle,
        (flatTorusThreeProdMetric.rescale f hf hf_pos).scalarCurvature p = 0 := by
  refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun p ↦ ?_⟩
  rw [ContMDiffRiemannianMetric.rescale_one, scalarCurvature_flatTorusThreeProdMetric]

end BaseCaseWitnesses

/-! ### 4. Connectedness-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- **General connectedness-sharpness obstruction for the Yamabe theorem.** On the disjoint union
`M₁ ⊕ M₂` of two nonempty compact Hausdorff boundaryless smooth manifolds of dimension at least `2`
modelled on the same space `I`, if `g₁` has strictly positive scalar curvature and `g₂` has
nonpositive scalar curvature, then the disjoint-union metric `g₁ ⊔ g₂` admits no smooth positive
conformal rescaling of constant scalar curvature. -/
theorem not_exists_rescale_const_scalarCurvature_sumTangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [Nonempty M₁]
    [ChartedSpace H M₁] [IsManifold I ∞ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [Nonempty M₂]
    [ChartedSpace H M₂] [IsManifold I ∞ M₂]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M₁ ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric I ∞ E (fun y : M₂ ↦ TangentSpace I y))
    (h₁ : ∀ x, 0 < g₁.scalarCurvature x) (h₂ : ∀ y, g₂.scalarCurvature y ≤ 0) :
    ¬ ∃ (f : M₁ ⊕ M₂ → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ p, 0 < f p) (c : ℝ),
        ∀ p : M₁ ⊕ M₂, ((g₁.sumTangentSpace g₂).rescale f hf hf_pos).scalarCurvature p = c := by
  rintro ⟨f, hf, hf_pos, c, hc⟩
  have hf₁ : ContMDiff I 𝓘(ℝ) ∞ (f ∘ Sum.inl) := hf.comp ContMDiff.inl
  have hf₂ : ContMDiff I 𝓘(ℝ) ∞ (f ∘ Sum.inr) := hf.comp ContMDiff.inr
  have hf₁_pos : ∀ x, 0 < (f ∘ Sum.inl) x := fun x ↦ hf_pos (Sum.inl x)
  have hf₂_pos : ∀ y, 0 < (f ∘ Sum.inr) y := fun y ↦ hf_pos (Sum.inr y)
  have hsum_eq : (g₁.sumTangentSpace g₂).rescale f hf hf_pos =
      (g₁.rescale (f ∘ Sum.inl) hf₁ hf₁_pos).sumTangentSpace
        (g₂.rescale (f ∘ Sum.inr) hf₂ hf₂_pos) := by
    ext p v w
    cases p with
    | inl x =>
      let v' : TangentSpace I x := v; let w' : TangentSpace I x := w
      rw [ContMDiffRiemannianMetric.rescale_inner,
        ContMDiffRiemannianMetric.sumTangentSpace_inner_inl g₁ g₂ x v' w',
        ContMDiffRiemannianMetric.sumTangentSpace_inner_inl _ _ x v' w',
        ContMDiffRiemannianMetric.rescale_inner]; rfl
    | inr y =>
      let v' : TangentSpace I y := v; let w' : TangentSpace I y := w
      rw [ContMDiffRiemannianMetric.rescale_inner,
        ContMDiffRiemannianMetric.sumTangentSpace_inner_inr g₁ g₂ y v' w',
        ContMDiffRiemannianMetric.sumTangentSpace_inner_inr _ _ y v' w',
        ContMDiffRiemannianMetric.rescale_inner]; rfl
  obtain ⟨x, hx⟩ := exists_ge_inv_mul_scalarCurvature_rescale hdim g₁ hf₁ hf₁_pos
  obtain ⟨y, hy⟩ := exists_le_inv_mul_scalarCurvature_rescale hdim g₂ hf₂ hf₂_pos
  dsimp only [Function.comp_apply] at hx hy
  have hc_pos : 0 < c := by
    have h1 : 0 < (f (Sum.inl x))⁻¹ * g₁.scalarCurvature x :=
      mul_pos (inv_pos.mpr (hf_pos (Sum.inl x))) (h₁ x)
    have hsc := hc (Sum.inl x)
    rw [hsum_eq, ContMDiffRiemannianMetric.scalarCurvature_sumTangentSpace_inl] at hsc
    linarith
  have hc_nonpos : c ≤ 0 := by
    have h2 : (f (Sum.inr y))⁻¹ * g₂.scalarCurvature y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hf_pos (Sum.inr y))).le (h₂ y)
    have hsc := hc (Sum.inr y)
    rw [hsum_eq, ContMDiffRiemannianMetric.scalarCurvature_sumTangentSpace_inr] at hsc
    linarith
  linarith

private def prodOneOneOneEquivThree :
    (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).prodCongr
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1)
        (m := 1)).symm.toContinuousLinearEquiv).trans
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 2)).symm.toContinuousLinearEquiv

private def prodOneOneOneDiffeomorphThree :
    ModelProd (EuclideanSpace ℝ (Fin 1))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      ≃ₘ^∞⟮(𝓡 1).prod ((𝓡 1).prod (𝓡 1)), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toEquiv := prodOneOneOneEquivThree.toEquiv
  contMDiff_toFun := by
    simpa [modelWithCornersSelf_prod] using prodOneOneOneEquivThree.contDiff.contMDiff (n := ∞)
  contMDiff_invFun := by
    simpa [modelWithCornersSelf_prod] using
      prodOneOneOneEquivThree.symm.contDiff.contMDiff (n := ∞)

/-- Euclidean charts on the `3`-torus `Circle × Circle × Circle` modelled on
`EuclideanSpace ℝ (Fin 3)`. Kept as an `@[instance_reducible]` definition rather than a global
instance so it does not conflict with Mathlib's product charts. -/
@[instance_reducible]
def torusThreeChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Circle × Circle × Circle) :=
  let _ := prodOneOneOneDiffeomorphThree.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  ChartedSpace.comp (EuclideanSpace ℝ (Fin 3))
    (ModelProd (EuclideanSpace ℝ (Fin 1))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
    (Circle × Circle × Circle)

/-- The Euclidean charts `torusThreeChartedSpace` make `Circle × Circle × Circle` a smooth
manifold modelled on `𝓡 3`. -/
theorem isManifold_torusThreeChartedSpace :
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin 3)) _ _ (EuclideanSpace ℝ (Fin 3)) _ (𝓡 3) ∞
      (Circle × Circle × Circle) _ torusThreeChartedSpace :=
  prodOneOneOneDiffeomorphThree.isManifold_chartedSpaceComp (Circle × Circle × Circle)

private def torusThreeIdDiffeomorph :
    let _ := torusThreeChartedSpace
    (Circle × Circle × Circle) ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod ((𝓡 1).prod (𝓡 1))⟯
      (Circle × Circle × Circle) :=
  let _ := torusThreeChartedSpace
  { toEquiv := Equiv.refl _
    contMDiff_toFun := fun x ↦ by
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_id, ?_⟩
      let c := chartAt (ModelProd (EuclideanSpace ℝ (Fin 1))
        (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) x
      have hev : (↑(extChartAt ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) x) ∘ id ∘
          ↑(extChartAt (𝓡 3) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 3) x x)]
          prodOneOneOneEquivThree.symm := by
        filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) x).open_target.mem_nhds
          (mem_chart_target (EuclideanSpace ℝ (Fin 3)) x)] with v hv
        exact c.right_inv hv.2
      exact prodOneOneOneEquivThree.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
    contMDiff_invFun := fun x ↦ by
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_id, ?_⟩
      let c := chartAt (ModelProd (EuclideanSpace ℝ (Fin 1))
        (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) x
      have hev : (↑(extChartAt (𝓡 3) x) ∘ id ∘
          ↑(extChartAt ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) x).symm) =ᶠ[
            𝓝 (extChartAt ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) x x)]
          prodOneOneOneEquivThree := by
        filter_upwards [c.open_target.mem_nhds (mem_chart_target _ x)] with v hv
        change prodOneOneOneEquivThree (c (c.symm v)) = prodOneOneOneEquivThree v
        rw [c.right_inv hv]
      exact prodOneOneOneEquivThree.contDiff.contDiffWithinAt.congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds }

/-- The flat smooth Riemannian metric on `Circle × Circle × Circle` modelled on `𝓡 3`, obtained by
pulling back `flatTorusThreeProdMetric` along the identity diffeomorphism. -/
def flatTorusThreeMetric :
    let _ := torusThreeChartedSpace
    let _ := isManifold_torusThreeChartedSpace
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun p : Circle × Circle × Circle ↦ TangentSpace (𝓡 3) p) :=
  let _ := torusThreeChartedSpace
  let _ := isManifold_torusThreeChartedSpace
  flatTorusThreeProdMetric.pullback torusThreeIdDiffeomorph
    (by simpa using torusThreeIdDiffeomorph.contMDiff)
    (fun p ↦ (torusThreeIdDiffeomorph.isInvertible_mfderiv (x := p) (by simp)).injective)

/-- The flat metric `flatTorusThreeMetric` on `Circle × Circle × Circle` has identically zero
scalar curvature. -/
theorem scalarCurvature_flatTorusThreeMetric (p : Circle × Circle × Circle) :
    let _ := torusThreeChartedSpace
    let _ := isManifold_torusThreeChartedSpace
    flatTorusThreeMetric.scalarCurvature p = 0 := by
  let _ := torusThreeChartedSpace
  let _ := isManifold_torusThreeChartedSpace
  dsimp only [flatTorusThreeMetric]
  rw [ContMDiffRiemannianMetric.scalarCurvature_pullback]
  exact scalarCurvature_flatTorusThreeProdMetric _

/-- The disjoint union `S³ ⊕ T³` is disconnected. -/
theorem not_connectedSpace_sphereThree_sum_torusThree :
    ¬ ConnectedSpace
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ (Circle × Circle × Circle)) := by
  intro hconn
  have : PreconnectedSpace
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ (Circle × Circle × Circle)) :=
    hconn.toPreconnectedSpace
  have hclopen : IsClopen (Set.range (Sum.inl :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ (Circle × Circle × Circle))) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hx : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
    have hmem : (Sum.inl ⟨EuclideanSpace.single 0 1, hx⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ (Circle × Circle × Circle)) ∈
        Set.range Sum.inl := ⟨_, rfl⟩
    rw [hemp] at hmem
    exact hmem
  · have hmem : (Sum.inr (1, 1, 1) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ (Circle × Circle × Circle)) ∈
        Set.range Sum.inl := by
      rw [huniv]; trivial
    obtain ⟨_, h⟩ := hmem
    exact Sum.inl_ne_inr h

/-- **Connectedness-sharpness counterexample in dimension `3` (`S³ ⊕ T³`).** On the compact
disconnected Hausdorff boundaryless smooth `3`-manifold `S³ ⊕ (Circle × Circle × Circle)`, the
disjoint-union metric of the round `3`-sphere (scalar curvature `6`) and the flat `3`-torus (scalar
curvature `0`) admits no smooth positive conformal rescaling of constant scalar curvature. -/
theorem not_exists_rescale_const_scalarCurvature_sphereThree_sum_flatTorusThree :
    let _ := torusThreeChartedSpace
    let _ := isManifold_torusThreeChartedSpace
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS3 : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      (sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE le_top
    ¬ ∃ (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ (Circle × Circle × Circle) → ℝ)
        (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hf_pos : ∀ p, 0 < f p) (c : ℝ),
        ∀ p, ((gS3.sumTangentSpace flatTorusThreeMetric).rescale f hf hf_pos).scalarCurvature p =
          c := by
  let _ := torusThreeChartedSpace
  let _ := isManifold_torusThreeChartedSpace
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact not_exists_rescale_const_scalarCurvature_sumTangentSpace hdim
    ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE le_top)
    flatTorusThreeMetric
    (fun x ↦ by rw [scalarCurvature_sphereRoundMetric_ofLE]; norm_num)
    (fun p ↦ by rw [scalarCurvature_flatTorusThreeMetric])

end SharpnessCounterexamples

end PaperLib.Geometry.Riemannian.Yamabe

end
