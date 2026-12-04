/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DiskUniformization.Uniformization

/-!
# Corollaries of Closed-Disk Uniformization for Arbitrary Smooth Disk Surfaces

Ergonomic consequences of `Manifold.smooth_closedDisk_uniformization` for arbitrary smooth manifolds
`M` diffeomorphic to the closed unit disk `Metric.closedBall (0 : ℂ) 1`:

* `Manifold.exists_conformalDiffeomorph_flatComplexDisk_reversing`: existence of a global smooth
  orientation-reversing conformal self-diffeomorphism of `Metric.closedBall (0 : ℂ) 1` for any
  smooth metric `g`.
* `Manifold.exists_conformalDiffeomorph_of_diffeomorph_closedBall`: any smooth manifold `M`
  diffeomorphic to `Metric.closedBall (0 : ℂ) 1` equipped with any smooth Riemannian metric `g`
  admits a global smooth conformal parameterization `ψ : closedBall (0 : ℂ) 1 ≃ₘ^∞ M` up to the
  boundary.
* `Manifold.exists_conformalDiffeomorph_of_diffeomorph_closedBall_oriented` and
  `Manifold.exists_conformalDiffeomorph_of_diffeomorph_closedBall_reversing`: orientation-prescribed
  refinements realizing either orientation class relative to any smooth manifold orientation `o` of
  `M`.
* `Manifold.exists_rescale_flatComplexDiskMetric_pullback`: equivalent metric-pullback form
  `ψ^* g = λ • flatComplexDiskMetric` with smooth strictly positive conformal factor `λ`.

## Main declarations

* `Manifold.exists_conformalDiffeomorph_flatComplexDisk_reversing`
* `Manifold.exists_conformalDiffeomorph_of_diffeomorph_closedBall`
* `Manifold.exists_conformalDiffeomorph_of_diffeomorph_closedBall_oriented`
* `Manifold.exists_conformalDiffeomorph_of_diffeomorph_closedBall_reversing`
* `Manifold.exists_rescale_flatComplexDiskMetric_pullback`
-/

public section

noncomputable section

open Bundle Manifold Metric TauCeti
open scoped ContDiff Manifold

namespace Manifold

private local instance instConnectedSpaceClosedBallComplexCor :
    ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
  connectedSpace_closedBall_complex

/-- Every smooth Riemannian metric `g` on `Metric.closedBall (0 : ℂ) 1` also admits a global smooth
**orientation-reversing** conformal parameterization from `flatComplexDiskMetric` up to the
boundary, obtained by precomposing with `complexConjDiskDiffeomorph`. -/
theorem exists_conformalDiffeomorph_flatComplexDisk_reversing
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2) : Metric.closedBall (0 : ℂ) 1 → Type _)) :
    ∃ φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Metric.closedBall (0 : ℂ) 1,
      IsConformalDiffeomorph flatComplexDiskMetric g φ ∧
      φ.IsOrientationReversing flatComplexDiskOrientation flatComplexDiskOrientation := by
  obtain ⟨φ₀, hconf₀, hor₀⟩ := smooth_closedDisk_uniformization g
  exact ⟨complexConjDiskDiffeomorph.trans φ₀,
    isConformalDiffeomorph_trans isConformalDiffeomorph_complexConjDiskDiffeomorph hconf₀,
    isOrientationReversing_complexConjDiskDiffeomorph.trans_isOrientationPreserving hor₀⟩

section GeneralDiskSurface

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Global conformal coordinates on any smooth surface diffeomorphic to the closed unit disk.**
Let `M` be a smooth manifold diffeomorphic via `Φ` to `Metric.closedBall (0 : ℂ) 1`, and let `g`
be any smooth Riemannian metric on `M`. Then there exists a global smooth diffeomorphism
`ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M` up to the boundary that is conformal from
`flatComplexDiskMetric` to `g`. -/
theorem exists_conformalDiffeomorph_of_diffeomorph_closedBall
    (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∃ ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M,
      IsConformalDiffeomorph flatComplexDiskMetric g ψ := by
  have hΦ : ContMDiff (𝓡∂ 2) I (∞ + 1) Φ := Φ.contMDiff.of_le (by simp)
  have hinj : ∀ z, Function.Injective (mfderiv (𝓡∂ 2) I Φ z) := injective_mfderiv_diffeomorph Φ
  obtain ⟨φ, hconf, -⟩ := smooth_closedDisk_uniformization (g.pullback Φ hΦ hinj)
  exact ⟨φ.trans Φ,
    (isConformalDiffeomorph_pullback_right_iff flatComplexDiskMetric g Φ hΦ hinj φ).mp hconf⟩

/-- **Pullback-rescaling form of closed-disk uniformization.**
For any smooth manifold `M` diffeomorphic to `Metric.closedBall (0 : ℂ) 1` and any smooth
Riemannian metric `g` on `M`, there exist a smooth diffeomorphism `ψ` from
`Metric.closedBall (0 : ℂ) 1` onto `M` and a smooth strictly positive function `λ` on
`Metric.closedBall (0 : ℂ) 1` such that `ψ^* g = λ • flatComplexDiskMetric`. -/
theorem exists_rescale_flatComplexDiskMetric_pullback
    (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∃ (ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M)
      (c : Metric.closedBall (0 : ℂ) 1 → ℝ)
      (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
      (hc_pos : ∀ z, 0 < c z),
      g.pullback ψ (ψ.contMDiff.of_le (by simp)) (injective_mfderiv_diffeomorph ψ) =
        flatComplexDiskMetric.rescale c hc hc_pos := by
  obtain ⟨ψ, c, hc, hc_pos, hinner⟩ := exists_conformalDiffeomorph_of_diffeomorph_closedBall Φ g
  refine ⟨ψ, c, hc, hc_pos, ?_⟩
  ext z v w
  simp [hinner z v w]

variable [FiniteDimensional ℝ E]

/-- **Orientation-preserving global conformal coordinates on an oriented smooth disk.**
Let `(M, o)` be an oriented smooth manifold diffeomorphic via `Φ` to `Metric.closedBall (0 : ℂ) 1`,
and let `g` be any smooth Riemannian metric on `M`. Then there exists a global smooth
diffeomorphism `ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M` that is conformal from
`flatComplexDiskMetric` to `g` and globally orientation-preserving from
`flatComplexDiskOrientation` to `o`. -/
theorem exists_conformalDiffeomorph_of_diffeomorph_closedBall_oriented
    (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M)
    (o : Manifold.Orientation I M (Fin 2))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∃ ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M,
      IsConformalDiffeomorph flatComplexDiskMetric g ψ ∧
      ψ.IsOrientationPreserving flatComplexDiskOrientation o := by
  have hΦ : ContMDiff (𝓡∂ 2) I (∞ + 1) Φ := Φ.contMDiff.of_le (by simp)
  have hinj : ∀ z, Function.Injective (mfderiv (𝓡∂ 2) I Φ z) := injective_mfderiv_diffeomorph Φ
  rcases Diffeomorph.isOrientationPreserving_or_isOrientationReversing
      flatComplexDiskOrientation o Φ (by simp) with hpres | hrev
  · obtain ⟨φ, hconf, hor⟩ := smooth_closedDisk_uniformization (g.pullback Φ hΦ hinj)
    exact ⟨φ.trans Φ,
      (isConformalDiffeomorph_pullback_right_iff flatComplexDiskMetric g Φ hΦ hinj φ).mp hconf,
      hor.trans hpres⟩
  · obtain ⟨φ, hconf, hor⟩ := exists_conformalDiffeomorph_flatComplexDisk_reversing
      (g.pullback Φ hΦ hinj)
    exact ⟨φ.trans Φ,
      (isConformalDiffeomorph_pullback_right_iff flatComplexDiskMetric g Φ hΦ hinj φ).mp hconf,
      hor.trans_isOrientationReversing hrev⟩

/-- **Orientation-reversing global conformal coordinates on an oriented smooth disk.**
Let `(M, o)` be an oriented smooth manifold diffeomorphic via `Φ` to `Metric.closedBall (0 : ℂ) 1`,
and let `g` be any smooth Riemannian metric on `M`. Then there exists a global smooth
diffeomorphism `ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M` that is conformal from
`flatComplexDiskMetric` to `g` and globally orientation-reversing from
`flatComplexDiskOrientation` to `o`. -/
theorem exists_conformalDiffeomorph_of_diffeomorph_closedBall_reversing
    (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M)
    (o : Manifold.Orientation I M (Fin 2))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∃ ψ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M,
      IsConformalDiffeomorph flatComplexDiskMetric g ψ ∧
      ψ.IsOrientationReversing flatComplexDiskOrientation o := by
  obtain ⟨ψ, hconf, hor⟩ := exists_conformalDiffeomorph_of_diffeomorph_closedBall_oriented Φ o g
  exact ⟨complexConjDiskDiffeomorph.trans ψ,
    isConformalDiffeomorph_trans isConformalDiffeomorph_complexConjDiskDiffeomorph hconf,
    isOrientationReversing_complexConjDiskDiffeomorph.trans_isOrientationPreserving hor⟩

end GeneralDiskSurface

end Manifold
