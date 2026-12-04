/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Global Biharmonic Constancy on Closed Riemannian Manifolds

On any preconnected compact smooth Riemannian manifold without boundary, every `C⁴` biharmonic
function `Δ(Δ u) = 0` is globally constant (`Riemannian.apply_eq_of_laplaceBeltrami_sq_eq_zero`),
where `Δ = TauCeti.Manifold.laplaceBeltrami I` is the Riemannian Laplace--Beltrami operator.
The proof applies harmonic constancy first to `Δ u`, uses the divergence theorem to conclude
`∫ Δ u = 0`, deduces `Δ u = 0` from positive total Riemannian volume, and applies harmonic constancy
once more to `u`. Non-vacuity on the round `2`-sphere and compactness-sharpness on `ℂ` are also
proved.

## Main declarations

* `Riemannian.laplaceBeltrami_eq_zero_of_laplaceBeltrami_sq_eq_zero`: every `C⁴` biharmonic function
  on a preconnected compact boundaryless Riemannian manifold is harmonic.
* `Riemannian.apply_eq_of_laplaceBeltrami_sq_eq_zero`: every `C⁴` biharmonic function on a
  preconnected compact boundaryless Riemannian manifold takes the same value at any two points.
* `Riemannian.exists_closed_biharmonic_sphere_witness`: non-vacuity witness on `S²`.
* `Riemannian.exists_biharmonic_nonconst_complex_witness`: non-compact sharpness witness
  `u(z) = z.re ^ 2` on `ℂ`.
-/

public section

noncomputable section

open Bundle Laplacian Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Riemannian

section ClosedBiharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 3 E (fun x : M ↦ TangentSpace I x)]

/-- A `C⁴` biharmonic function (`Δ(Δ u) = 0`) on a preconnected compact boundaryless Riemannian
manifold has vanishing Laplacian (`Δ u = 0`) everywhere. -/
theorem laplaceBeltrami_eq_zero_of_laplaceBeltrami_sq_eq_zero [PreconnectedSpace M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 4 u)
    (hbiharm : ∀ x, laplaceBeltrami I (laplaceBeltrami I u) x = 0) (x : M) :
    laplaceBeltrami I u x = 0 := by
  have : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 3)
  have h22 : (2 + 2 : ℕ∞ω) ≤ ∞ := by simp
  have h33 : (2 + 1 : ℕ∞ω) ≤ 3 := by norm_num
  have hv_smooth : ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I u) :=
    contMDiff_laplaceBeltrami (n := 2) (m := ∞) (k := 3) h22 h33 (hu.of_le (by norm_num))
  have hconst : ∀ y : M, laplaceBeltrami I u y = laplaceBeltrami I u x := fun y ↦
    apply_eq_of_laplaceBeltrami_eq_zero hv_smooth hbiharm y x
  set c : ℝ := laplaceBeltrami I u x
  have hint_zero : ∫ y, laplaceBeltrami I u y ∂riemannianVolume I M = 0 :=
    integral_laplaceBeltrami_eq_zero (hu.of_le (by norm_num)) (HasCompactSupport.of_compactSpace u)
  have hint_const : ∫ y, laplaceBeltrami I u y ∂riemannianVolume I M =
      ∫ _ : M, c ∂riemannianVolume I M :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hconst)
  rw [hint_const, MeasureTheory.integral_const, smul_eq_mul, mul_eq_zero] at hint_zero
  rcases hint_zero with hmeas | hc
  · exfalso
    have : Nonempty M := ⟨x⟩
    exact (riemannianTotalVolume_pos (I := I) (M := M)).ne'
      (by simpa only [riemannianTotalVolume_def] using hmeas)
  · exact hc

/-- A `C⁴` biharmonic function (`Δ(Δ u) = 0`) on a preconnected compact boundaryless Riemannian
manifold takes the same value at any two points. -/
theorem apply_eq_of_laplaceBeltrami_sq_eq_zero [PreconnectedSpace M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 4 u)
    (hbiharm : ∀ x, laplaceBeltrami I (laplaceBeltrami I u) x = 0) (x y : M) :
    u x = u y :=
  apply_eq_of_laplaceBeltrami_eq_zero (hu.of_le (by norm_num))
    (laplaceBeltrami_eq_zero_of_laplaceBeltrami_sq_eq_zero hu hbiharm) x y

end ClosedBiharmonic

/-- Non-vacuity witness for `apply_eq_of_laplaceBeltrami_sq_eq_zero`: on the unit round
`2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, any constant function is `C⁴` and
satisfies `Δ² u = 0` everywhere. -/
theorem exists_closed_biharmonic_sphere_witness :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ) 4 u ∧
        (∀ x, laplaceBeltrami (𝓡 2) (laplaceBeltrami (𝓡 2) u) x = 0) :=
  ⟨fun _ ↦ 7, contMDiff_const, fun x ↦ by
    have h1 : laplaceBeltrami (𝓡 2) (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (7 : ℝ)) = fun _ ↦ 0 := by
      ext y; simp [laplaceBeltrami_def]
    rw [h1]; simp [laplaceBeltrami_def]⟩

/-- Sharpness witness for compactness in `apply_eq_of_laplaceBeltrami_sq_eq_zero`: on the
non-compact plane `ℂ`, `u(z) = z.re ^ 2` is `C⁴` and biharmonic (`Δ(Δ u) = 0`), yet non-constant
since `u 1 = 1 ≠ 0 = u 0`. -/
theorem exists_biharmonic_nonconst_complex_witness :
    ∃ u : ℂ → ℝ, ContDiff ℝ 4 u ∧ (∀ z, Δ (Δ u) z = 0) ∧ u 1 ≠ u 0 := by
  refine ⟨fun z ↦ z.re ^ 2, (Complex.reCLM.contDiff.pow 2).of_le le_top, fun z ↦ ?_, by norm_num⟩
  have hΔu : Δ (fun w : ℂ ↦ w.re ^ 2) = fun _ ↦ 2 := by
    ext w
    have hf : ContDiff ℝ 2 (fun t : ℂ ↦ t.re ^ 2) := (Complex.reCLM.contDiff.pow 2).of_le le_top
    have hf1 : fderiv ℝ (fun t : ℂ ↦ t.re ^ 2) =
        fun t : ℂ ↦ (2 * t.re) • Complex.reCLM := by
      ext t v
      have h1 : HasFDerivAt (fun x : ℂ ↦ Complex.reCLM x ^ 2)
          ((2 • Complex.reCLM t ^ 1) • Complex.reCLM) t :=
        Complex.reCLM.hasFDerivAt.pow 2
      simpa [smul_eq_mul] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h1.fderiv
    have h1 : (fun t : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ x.re ^ 2) t 1) = fun t : ℂ ↦ 2 * t.re := by
      ext t; simp [hf1, smul_eq_mul]
    have hI : (fun t : ℂ ↦ fderiv ℝ (fun x : ℂ ↦ x.re ^ 2) t Complex.I) = fun _ : ℂ ↦ 0 := by
      ext t; simp [hf1, smul_eq_mul]
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) w), h1, hI]
    have hd1 : HasFDerivAt (fun t : ℂ ↦ 2 * t.re) ((2 : ℝ) • Complex.reCLM) w := by
      simpa using Complex.reCLM.hasFDerivAt.const_mul 2
    rw [hd1.fderiv, fderiv_const_apply]
    simp [smul_eq_mul]
  rw [hΔu]
  simp [InnerProductSpace.laplacian_const]

end Riemannian
