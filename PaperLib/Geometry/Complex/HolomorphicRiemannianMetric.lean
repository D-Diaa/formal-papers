/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Norden.Basic
public import PaperLib.Geometry.Complex.Norden.KahlerCurvature
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Holomorphic Riemannian Metrics on Complex Manifolds

A holomorphic Riemannian metric on a complex manifold `M` is a holomorphic (`C^∞_ℂ`) section of
the bundle of symmetric nondegenerate `ℂ`-bilinear forms on the holomorphic tangent bundle. Its
real and imaginary parts define smooth nondegenerate real pseudo-Riemannian metrics of signature
`(n, n)` that form anti-Kähler (`𝒲₀`) Norden structures for the canonical complex structure and
share the exact same Levi-Civita connection.

## Main declarations

- `Manifold.HolomorphicRiemannianMetric`: holomorphic symmetric nondegenerate `ℂ`-bilinear form on
  the holomorphic tangent bundle of a complex manifold.
- `Manifold.HolomorphicRiemannianMetric.reBilin`, `Manifold.HolomorphicRiemannianMetric.imBilin`,
  `Manifold.HolomorphicRiemannianMetric.reMetric`,
  `Manifold.HolomorphicRiemannianMetric.imMetric`: real and imaginary parts as smooth
  nondegenerate pseudo-Riemannian metrics on the underlying real manifold.
- `Manifold.HolomorphicRiemannianMetric.toNordenStructure`,
  `Manifold.HolomorphicRiemannianMetric.toImNordenStructure`: associated Norden structures for
  `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`.
- `Manifold.HolomorphicRiemannianMetric.signature_reMetric`,
  `Manifold.HolomorphicRiemannianMetric.signature_imMetric`: neutral signature `(n, n)`.
- `Manifold.HolomorphicRiemannianMetric.toNordenStructure_isW0`,
  `Manifold.HolomorphicRiemannianMetric.isLeviCivitaConnection_imMetric`,
  `Manifold.HolomorphicRiemannianMetric.reMetric_leviCivitaConnection_eq_imMetric`: the real and
  imaginary parts share the Levi-Civita connection, making `J` parallel (`𝒲₀` / anti-Kähler).
-/

public section

noncomputable section

open Bundle CovariantDerivative ENat FiberBundle Function Manifold TauCeti VectorField
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace Manifold

section Definition

/-- A holomorphic Riemannian metric on a complex manifold `M` modeled on `E`: a holomorphic
(`C^∞_ℂ`) section of symmetric nondegenerate `ℂ`-bilinear forms on the holomorphic tangent
bundle `T^{1,0} M`. -/
structure HolomorphicRiemannianMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] where
  /-- The underlying holomorphic section of continuous `ℂ`-bilinear forms. -/
  toContMDiffSection :
    Cₛ^∞⟮𝓘(ℂ, E); E →L[ℂ] E →L[ℂ] ℂ,
      fun x : M ↦ TangentSpace 𝓘(ℂ, E) x →L[ℂ] TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ⟯
  /-- Symmetry of the `ℂ`-bilinear form on every tangent space. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- Nondegeneracy of the `ℂ`-bilinear form on every tangent space. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace HolomorphicRiemannianMetric

instance : CoeFun (HolomorphicRiemannianMetric E M) fun _ ↦
    (x : M) → TangentSpace 𝓘(ℂ, E) x →L[ℂ] TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ where
  coe g := g.toContMDiffSection

/-- The underlying holomorphic section is `C^∞_ℂ`. -/
theorem contMDiff (g : HolomorphicRiemannianMetric E M) :
    ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E →L[ℂ] E →L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℂ] E →L[ℂ] ℂ) x (g x)) :=
  g.toContMDiffSection.contMDiff

/-- Two holomorphic Riemannian metrics are equal if they agree pointwise on tangent vectors. -/
@[ext]
theorem ext {g₁ g₂ : HolomorphicRiemannianMetric E M}
    (h : ∀ (x : M) (u v : TangentSpace 𝓘(ℂ, E) x), g₁ x u v = g₂ x u v) : g₁ = g₂ := by
  cases g₁ with
  | mk s₁ sym₁ nd₁ =>
    cases g₂ with
    | mk s₂ sym₂ nd₂ =>
      congr 1
      apply ContMDiffSection.ext
      intro x
      ext u v
      exact h x u v

/-- Symmetry of evaluation of a holomorphic Riemannian metric. -/
theorem apply_comm (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) : g x u v = g x v u :=
  (g.symm x).eq u v

/-- Left `ℂ`-bilinearity of evaluation. -/
theorem apply_smul_left (g : HolomorphicRiemannianMetric E M) (x : M) (c : ℂ)
    (u v : TangentSpace 𝓘(ℂ, E) x) : g x (c • u) v = c * g x u v := by
  simp

/-- Right `ℂ`-bilinearity of evaluation. -/
theorem apply_smul_right (g : HolomorphicRiemannianMetric E M) (x : M) (c : ℂ)
    (u v : TangentSpace 𝓘(ℂ, E) x) : g x u (c • v) = c * g x u v := by
  simp

/-- Multiplying the left tangent vector by `i` multiplies the metric pairing by `i`. -/
theorem apply_I_left (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) : g x (Complex.I • u) v = Complex.I * g x u v :=
  g.apply_smul_left x Complex.I u v

/-- Multiplying the right tangent vector by `i` multiplies the metric pairing by `i`. -/
theorem apply_I_right (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) : g x u (Complex.I • v) = Complex.I * g x u v :=
  g.apply_smul_right x Complex.I u v

/-- Multiplying both tangent arguments by `i` negates the metric pairing. -/
theorem apply_I_I (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) :
    g x (Complex.I • u) (Complex.I • v) = -g x u v := by
  rw [apply_I_left, apply_I_right]
  ring_nf
  simp

/-- Fibrewise `ℂ`-bilinear form underlying a holomorphic Riemannian metric. -/
@[expose] def toBilinForm (g : HolomorphicRiemannianMetric E M) (x : M) :
    LinearMap.BilinForm ℂ (TangentSpace 𝓘(ℂ, E) x) :=
  (g x).toBilinForm

theorem toBilinForm_def (g : HolomorphicRiemannianMetric E M) (x : M) :
    g.toBilinForm x = (g x).toBilinForm :=
  rfl

@[simp]
theorem toBilinForm_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) : g.toBilinForm x u v = g x u v :=
  rfl

theorem isSymm_toBilinForm (g : HolomorphicRiemannianMetric E M) (x : M) :
    (g.toBilinForm x).IsSymm :=
  g.symm x

theorem nondegenerate_toBilinForm (g : HolomorphicRiemannianMetric E M) (x : M) :
    (g.toBilinForm x).Nondegenerate :=
  g.nondegenerate x

/-- Pairing a holomorphic Riemannian metric with two local holomorphic vector fields gives a
holomorphic function at the point. -/
theorem contMDiffAt_eval (g : HolomorphicRiemannianMetric E M)
    {X Y : Π y : M, TangentSpace 𝓘(ℂ, E) y} {y₀ : M}
    (hX : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun y ↦ TotalSpace.mk' E y (X y)) y₀)
    (hY : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun y ↦ TotalSpace.mk' E y (Y y)) y₀) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun y ↦ g y (X y) (Y y)) y₀ := by
  have happ : ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, ℂ)) ∞
      (fun y ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial M ℂ) y (g y (X y) (Y y))) y₀ :=
    g.contMDiff.contMDiffAt.clm_bundle_apply₂ hX hY
  exact ((trivializationAt ℂ (Bundle.Trivial M ℂ) y₀).contMDiffAt_iff (by simp)).mp happ |>.2

end HolomorphicRiemannianMetric

end Definition

section RealAndImaginaryMetrics

private def partBilinCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℂ →L[ℝ] ℝ) : (E →L[ℂ] E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦
        LinearMap.mkContinuous₂
          (LinearMap.mk₂ ℝ (fun u v : E ↦ L (b u v))
            (fun _ _ _ ↦ by rw [map_add, add_apply, map_add])
            (fun c u v ↦ by
              change L (b (c • u) v) = c * L (b u v)
              rw [← algebraMap_smul ℂ c u, map_smul, smul_apply, algebraMap_smul, L.map_smul,
                smul_eq_mul])
            (fun _ _ _ ↦ by rw [map_add, map_add])
            (fun c u v ↦ by
              change L (b u (c • v)) = c * L (b u v)
              rw [← algebraMap_smul ℂ c v, map_smul, algebraMap_smul, L.map_smul, smul_eq_mul]))
          (‖L‖ * ‖b‖) fun u v ↦ by
            calc ‖L (b u v)‖ ≤ ‖L‖ * ‖b u v‖ := L.le_opNorm _
              _ ≤ ‖L‖ * (‖b‖ * ‖u‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left (b.le_opNorm₂ u v) (norm_nonneg _)
              _ = ‖L‖ * ‖b‖ * ‖u‖ * ‖v‖ := by ring
      map_add' := fun b₁ b₂ ↦ by
        ext u v
        change L ((b₁ + b₂) u v) = L (b₁ u v) + L (b₂ u v)
        simp only [add_apply, map_add]
      map_smul' := fun r b ↦ by
        ext u v
        change L ((r • b) u v) = r • L (b u v)
        rw [smul_apply, smul_apply, L.map_smul] }
    ‖L‖ fun b ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L) (norm_nonneg b))
        fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg b)) (norm_nonneg u)) fun v ↦ ?_
      change ‖L (b u v)‖ ≤ _
      calc ‖L (b u v)‖ ≤ ‖L‖ * ‖b u v‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (‖b‖ * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (b.le_opNorm₂ u v) (norm_nonneg _)
        _ = ‖L‖ * ‖b‖ * ‖u‖ * ‖v‖ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem symm_trivializationAt_real_eq_complex (a : M) {y : M}
    (hy : y ∈ (chartAt E a).source) (v : E) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm y v : E) =
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symm y v : E) := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ (𝕜' := ℂ) inferInstance
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hR : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm y v : E) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symmL ℝ y v :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symmL_apply (R := ℝ) hy v).symm
  have hC : ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symm y v : E) =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symmL ℂ y v :=
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symmL_apply (R := ℂ) hy v).symm
  rw [hR, hC, TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hy,
    TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℂ, E)) hy]
  change tangentCoordChange 𝓘(ℝ, E) a y y v = tangentCoordChange 𝓘(ℂ, E) a y y v
  rw [TauCeti.tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨hy, mem_chart_source E y⟩]
  rfl

namespace HolomorphicRiemannianMetric

/-- Real part of `g x` as a continuous `ℝ`-bilinear form on `TangentSpace 𝓘(ℝ, E) x`. -/
@[expose] def reBilin (g : HolomorphicRiemannianMetric E M) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  let b : E →L[ℂ] E →L[ℂ] ℂ := g x
  let res : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun u v : E ↦ (b u v).re)
        (fun _ _ _ ↦ by rw [map_add, add_apply, Complex.add_re])
        (fun c u v ↦ by
          change (b (c • u) v).re = c * (b u v).re
          rw [← algebraMap_smul ℂ c u, map_smul, smul_apply, algebraMap_smul, Complex.smul_re,
            smul_eq_mul])
        (fun _ _ _ ↦ by rw [map_add, Complex.add_re])
        (fun c u v ↦ by
          change (b u (c • v)).re = c * (b u v).re
          rw [← algebraMap_smul ℂ c v, map_smul, algebraMap_smul, Complex.smul_re, smul_eq_mul]))
      (‖Complex.reCLM‖ * ‖b‖) fun u v ↦ by
        calc ‖Complex.reCLM (b u v)‖ ≤ ‖Complex.reCLM‖ * ‖b u v‖ := Complex.reCLM.le_opNorm _
          _ ≤ ‖Complex.reCLM‖ * (‖b‖ * ‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (b.le_opNorm₂ u v) (norm_nonneg _)
          _ = ‖Complex.reCLM‖ * ‖b‖ * ‖u‖ * ‖v‖ := by ring
  res

theorem reBilin_def (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.reBilin x u v = (g x u v).re :=
  rfl

@[simp]
theorem reBilin_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.reBilin x u v = (g x u v).re :=
  rfl

/-- Imaginary part of `g x` as a continuous `ℝ`-bilinear form on `TangentSpace 𝓘(ℝ, E) x`. -/
@[expose] def imBilin (g : HolomorphicRiemannianMetric E M) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  let b : E →L[ℂ] E →L[ℂ] ℂ := g x
  let res : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun u v : E ↦ (b u v).im)
        (fun _ _ _ ↦ by rw [map_add, add_apply, Complex.add_im])
        (fun c u v ↦ by
          change (b (c • u) v).im = c * (b u v).im
          rw [← algebraMap_smul ℂ c u, map_smul, smul_apply, algebraMap_smul, Complex.smul_im,
            smul_eq_mul])
        (fun _ _ _ ↦ by rw [map_add, Complex.add_im])
        (fun c u v ↦ by
          change (b u (c • v)).im = c * (b u v).im
          rw [← algebraMap_smul ℂ c v, map_smul, algebraMap_smul, Complex.smul_im, smul_eq_mul]))
      (‖Complex.imCLM‖ * ‖b‖) fun u v ↦ by
        calc ‖Complex.imCLM (b u v)‖ ≤ ‖Complex.imCLM‖ * ‖b u v‖ := Complex.imCLM.le_opNorm _
          _ ≤ ‖Complex.imCLM‖ * (‖b‖ * ‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (b.le_opNorm₂ u v) (norm_nonneg _)
          _ = ‖Complex.imCLM‖ * ‖b‖ * ‖u‖ * ‖v‖ := by ring
  res

theorem imBilin_def (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.imBilin x u v = (g x u v).im :=
  rfl

@[simp]
theorem imBilin_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.imBilin x u v = (g x u v).im :=
  rfl

private theorem contMDiff_of_eq_bilin (g : HolomorphicRiemannianMetric E M) (L : ℂ →L[ℝ] ℝ)
    (B : Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (hB : ∀ (x : M) (u v : E), B x u v = L (g x u v)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) := by
  intro a
  rw [contMDiffAt_section_iff]
  have hcoord : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E →L[ℂ] E →L[ℂ] ℂ) ∞
      (fun y ↦ (trivializationAt (E →L[ℂ] E →L[ℂ] ℂ)
        (fun z : M ↦ TangentSpace 𝓘(ℂ, E) z →L[ℂ] TangentSpace 𝓘(ℂ, E) z →L[ℂ] ℂ) a
        ⟨y, g y⟩).2) a :=
    (contMDiffAt_section_iff a).mp g.contMDiff.contMDiffAt
  have hcoordR : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℂ] E →L[ℂ] ℂ) ∞
      (fun y ↦ (trivializationAt (E →L[ℂ] E →L[ℂ] ℂ)
        (fun z : M ↦ TangentSpace 𝓘(ℂ, E) z →L[ℂ] TangentSpace 𝓘(ℂ, E) z →L[ℂ] ℂ) a
        ⟨y, g y⟩).2) a := by
    simpa only [modelWithCornersSelf_restrictScalars] using hcoord.restrictScalars ℝ
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y ↦ partBilinCLM E L ((trivializationAt (E →L[ℂ] E →L[ℂ] ℂ)
        (fun z : M ↦ TangentSpace 𝓘(ℂ, E) z →L[ℂ] TangentSpace 𝓘(ℂ, E) z →L[ℂ] ℂ) a
        ⟨y, g y⟩).2)) a :=
    (partBilinCLM E L).contDiff.contMDiff.contMDiffAt.comp a hcoordR
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E a).open_source.mem_nhds (mem_chart_source E a)] with y hy
  ext u v
  change (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) a
      ⟨y, B y⟩).2 u v =
    L (((trivializationAt (E →L[ℂ] E →L[ℂ] ℂ)
      (fun z : M ↦ TangentSpace 𝓘(ℂ, E) z →L[ℂ] TangentSpace 𝓘(ℂ, E) z →L[ℂ] ℂ) a
      ⟨y, g y⟩).2) u v)
  rw [hom_trivializationAt_apply, hom_trivializationAt_apply]
  have hR : ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) (E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) a y a y (B y) u v =
      B y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm y u)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm y v) := by
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq] using
      (inCoordinates_apply_eq₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (E₁ := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) (E₂ := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z)
        (E₃ := Bundle.Trivial M ℝ) (x₀ := a) (x := y) (ϕ := B y)
        hy hy (by simp) (v := u) (w := v))
  have hC : ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℂ, E)) (E →L[ℂ] ℂ)
      (fun z : M ↦ TangentSpace 𝓘(ℂ, E) z →L[ℂ] ℂ) a y a y (g y) u v =
      g y ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symm y u)
        ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symm y v) := by
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq] using
      (inCoordinates_apply_eq₂ (F₁ := E) (F₂ := E) (F₃ := ℂ)
        (E₁ := fun z : M ↦ TangentSpace 𝓘(ℂ, E) z) (E₂ := fun z : M ↦ TangentSpace 𝓘(ℂ, E) z)
        (E₃ := Bundle.Trivial M ℂ) (x₀ := a) (x := y) (ϕ := g y)
        hy hy (by simp) (v := u) (w := v))
  rw [hR, hC]
  have hu := symm_trivializationAt_real_eq_complex a hy u
  have hv := symm_trivializationAt_real_eq_complex a hy v
  let uE : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm y u
  let vE : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm y v
  let uC : TangentSpace 𝓘(ℂ, E) y := (trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symm y u
  let vC : TangentSpace 𝓘(ℂ, E) y := (trivializationAt E (TangentSpace 𝓘(ℂ, E)) a).symm y v
  change B y uE vE = L (g y uC vC)
  rw [hB y uE vE]
  congr 1
  rw [show (uE : TangentSpace 𝓘(ℂ, E) y) = uC from hu,
    show (vE : TangentSpace 𝓘(ℂ, E) y) = vC from hv]

/-- The real part `Re g` as a smooth nondegenerate pseudo-Riemannian metric on `M` (viewed as a
real manifold). -/
def reMetric (g : HolomorphicRiemannianMetric E M) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M) where
  toContMDiffSection :=
    ⟨g.reBilin, g.contMDiff_of_eq_bilin Complex.reCLM g.reBilin fun _ _ _ ↦ rfl⟩
  symm x := ⟨fun u v ↦ by
    let uC : TangentSpace 𝓘(ℂ, E) x := u
    let vC : TangentSpace 𝓘(ℂ, E) x := v
    change g.reBilin x u v = g.reBilin x v u
    rw [reBilin_apply, reBilin_apply]
    exact congrArg Complex.re (g.apply_comm x uC vC)⟩
  nondegenerate x := by
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · let uC : TangentSpace 𝓘(ℂ, E) x := u
      refine (g.nondegenerate x).1 uC fun w ↦ Complex.ext ?_ ?_
      · let wR : TangentSpace 𝓘(ℝ, E) x := w
        have h0 : g.reBilin x u wR = 0 := hu wR
        rw [reBilin_apply] at h0
        exact h0
      · let wIR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • (w : E) : E)
        have hIw : g.reBilin x u wIR = 0 := hu wIR
        rw [reBilin_apply] at hIw
        change (g x uC (Complex.I • w)).re = 0 at hIw
        rw [g.apply_I_right] at hIw
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
          neg_eq_zero] at hIw
        exact hIw
    · let vC : TangentSpace 𝓘(ℂ, E) x := v
      refine (g.nondegenerate x).2 vC fun w ↦ Complex.ext ?_ ?_
      · let wR : TangentSpace 𝓘(ℝ, E) x := w
        have h0 : g.reBilin x wR v = 0 := hv wR
        rw [reBilin_apply] at h0
        exact h0
      · let wIR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • (w : E) : E)
        have hIw : g.reBilin x wIR v = 0 := hv wIR
        rw [reBilin_apply] at hIw
        change (g x (Complex.I • w) vC).re = 0 at hIw
        rw [g.apply_I_left] at hIw
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
          neg_eq_zero] at hIw
        exact hIw

theorem reMetric_def (g : HolomorphicRiemannianMetric E M) (x : M) :
    g.reMetric x = g.reBilin x := by
  rfl

@[simp]
theorem reMetric_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.reMetric x u v = (g x u v).re := by
  rfl

/-- The imaginary part `Im g` as a smooth nondegenerate pseudo-Riemannian metric on `M` (viewed
as a real manifold). -/
def imMetric (g : HolomorphicRiemannianMetric E M) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M) where
  toContMDiffSection :=
    ⟨g.imBilin, g.contMDiff_of_eq_bilin Complex.imCLM g.imBilin fun _ _ _ ↦ rfl⟩
  symm x := ⟨fun u v ↦ by
    let uC : TangentSpace 𝓘(ℂ, E) x := u
    let vC : TangentSpace 𝓘(ℂ, E) x := v
    change g.imBilin x u v = g.imBilin x v u
    rw [imBilin_apply, imBilin_apply]
    exact congrArg Complex.im (g.apply_comm x uC vC)⟩
  nondegenerate x := by
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · let uC : TangentSpace 𝓘(ℂ, E) x := u
      refine (g.nondegenerate x).1 uC fun w ↦ Complex.ext ?_ ?_
      · let wIR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • (w : E) : E)
        have hIw : g.imBilin x u wIR = 0 := hu wIR
        rw [imBilin_apply] at hIw
        change (g x uC (Complex.I • w)).im = 0 at hIw
        rw [g.apply_I_right] at hIw
        simpa using hIw
      · let wR : TangentSpace 𝓘(ℝ, E) x := w
        have h0 : g.imBilin x u wR = 0 := hu wR
        rw [imBilin_apply] at h0
        exact h0
    · let vC : TangentSpace 𝓘(ℂ, E) x := v
      refine (g.nondegenerate x).2 vC fun w ↦ Complex.ext ?_ ?_
      · let wIR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • (w : E) : E)
        have hIw : g.imBilin x wIR v = 0 := hv wIR
        rw [imBilin_apply] at hIw
        change (g x (Complex.I • w) vC).im = 0 at hIw
        rw [g.apply_I_left] at hIw
        simpa using hIw
      · let wR : TangentSpace 𝓘(ℝ, E) x := w
        have h0 : g.imBilin x wR v = 0 := hv wR
        rw [imBilin_apply] at h0
        exact h0

theorem imMetric_def (g : HolomorphicRiemannianMetric E M) (x : M) :
    g.imMetric x = g.imBilin x := by
  rfl

@[simp]
theorem imMetric_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.imMetric x u v = (g x u v).im := by
  rfl

theorem reMetric_apply_I_left (g : HolomorphicRiemannianMetric E M) (x : M) (u v : E) :
    g.reMetric x (Complex.I • u) v = -g.imMetric x u v := by
  let Iu : TangentSpace 𝓘(ℝ, E) x := Complex.I • u
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let uC : TangentSpace 𝓘(ℂ, E) x := u
  let vC : TangentSpace 𝓘(ℂ, E) x := v
  change g.reMetric x Iu vR = -g.imMetric x uR vR
  rw [reMetric_apply, imMetric_apply]
  change (g x (Complex.I • uC) vC).re = -(g x uC vC).im
  rw [g.apply_I_left]
  simp

theorem reMetric_apply_I_right (g : HolomorphicRiemannianMetric E M) (x : M) (u v : E) :
    g.reMetric x u (Complex.I • v) = -g.imMetric x u v := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let Iv : TangentSpace 𝓘(ℝ, E) x := Complex.I • v
  let uC : TangentSpace 𝓘(ℂ, E) x := u
  let vC : TangentSpace 𝓘(ℂ, E) x := v
  change g.reMetric x uR Iv = -g.imMetric x uR vR
  rw [reMetric_apply, imMetric_apply]
  change (g x uC (Complex.I • vC)).re = -(g x uC vC).im
  rw [g.apply_I_right]
  simp

theorem reMetric_apply_I_I (g : HolomorphicRiemannianMetric E M) (x : M) (u v : E) :
    g.reMetric x (Complex.I • u) (Complex.I • v) = -g.reMetric x u v := by
  let Iu : TangentSpace 𝓘(ℝ, E) x := Complex.I • u
  let Iv : TangentSpace 𝓘(ℝ, E) x := Complex.I • v
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let uC : TangentSpace 𝓘(ℂ, E) x := u
  let vC : TangentSpace 𝓘(ℂ, E) x := v
  change g.reMetric x Iu Iv = -g.reMetric x uR vR
  rw [reMetric_apply, reMetric_apply]
  change (g x (Complex.I • uC) (Complex.I • vC)).re = -(g x uC vC).re
  rw [g.apply_I_I]
  simp

theorem imMetric_apply_I_left (g : HolomorphicRiemannianMetric E M) (x : M) (u v : E) :
    g.imMetric x (Complex.I • u) v = g.reMetric x u v := by
  let Iu : TangentSpace 𝓘(ℝ, E) x := Complex.I • u
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let uC : TangentSpace 𝓘(ℂ, E) x := u
  let vC : TangentSpace 𝓘(ℂ, E) x := v
  change g.imMetric x Iu vR = g.reMetric x uR vR
  rw [imMetric_apply, reMetric_apply]
  change (g x (Complex.I • uC) vC).im = (g x uC vC).re
  rw [g.apply_I_left]
  simp

theorem imMetric_apply_I_right (g : HolomorphicRiemannianMetric E M) (x : M) (u v : E) :
    g.imMetric x u (Complex.I • v) = g.reMetric x u v := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let Iv : TangentSpace 𝓘(ℝ, E) x := Complex.I • v
  let uC : TangentSpace 𝓘(ℂ, E) x := u
  let vC : TangentSpace 𝓘(ℂ, E) x := v
  change g.imMetric x uR Iv = g.reMetric x uR vR
  rw [imMetric_apply, reMetric_apply]
  change (g x uC (Complex.I • vC)).im = (g x uC vC).re
  rw [g.apply_I_right]
  simp

theorem imMetric_apply_I_I (g : HolomorphicRiemannianMetric E M) (x : M) (u v : E) :
    g.imMetric x (Complex.I • u) (Complex.I • v) = -g.imMetric x u v := by
  let Iu : TangentSpace 𝓘(ℝ, E) x := Complex.I • u
  let Iv : TangentSpace 𝓘(ℝ, E) x := Complex.I • v
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let uC : TangentSpace 𝓘(ℂ, E) x := u
  let vC : TangentSpace 𝓘(ℂ, E) x := v
  change g.imMetric x Iu Iv = -g.imMetric x uR vR
  rw [imMetric_apply, imMetric_apply]
  change (g x (Complex.I • uC) (Complex.I • vC)).im = -(g x uC vC).im
  rw [g.apply_I_I]
  simp

/-- The Norden structure on `(M, 𝓘(ℝ, E))` formed by the canonical complex structure and
`g.reMetric`. -/
@[expose] def toNordenStructure (g : HolomorphicRiemannianMetric E M) :
    Manifold.NordenStructure 𝓘(ℝ, E) M where
  toAlmostComplex := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  metric := g.reMetric
  metric_apply_J_J x u v := by
    let uE : E := u
    let vE : E := v
    have hJu : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u = Complex.I • uE :=
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x uE
    have hJv : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x v = Complex.I • vE :=
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x vE
    change g.reMetric x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      -g.reMetric x uE vE
    rw [hJu, hJv]
    exact g.reMetric_apply_I_I x uE vE

theorem toNordenStructure_toAlmostComplex (g : HolomorphicRiemannianMetric E M) :
    g.toNordenStructure.toAlmostComplex =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M :=
  rfl

theorem toNordenStructure_metric (g : HolomorphicRiemannianMetric E M) :
    g.toNordenStructure.metric = g.reMetric :=
  rfl

@[simp]
theorem toNordenStructure_J_apply (g : HolomorphicRiemannianMetric E M) (x : M) (u : E) :
    g.toNordenStructure.J x u = Complex.I • u := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  change g.toNordenStructure.J x uR = Complex.I • u
  rw [NordenStructure.J_apply, toNordenStructure_toAlmostComplex]
  exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x u

/-- The Norden structure on `(M, 𝓘(ℝ, E))` formed by the canonical complex structure and
`g.imMetric`. -/
@[expose] def toImNordenStructure (g : HolomorphicRiemannianMetric E M) :
    Manifold.NordenStructure 𝓘(ℝ, E) M where
  toAlmostComplex := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  metric := g.imMetric
  metric_apply_J_J x u v := by
    let uE : E := u
    let vE : E := v
    have hJu : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u = Complex.I • uE :=
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x uE
    have hJv : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x v = Complex.I • vE :=
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x vE
    change g.imMetric x (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x u)
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      -g.imMetric x uE vE
    rw [hJu, hJv]
    exact g.imMetric_apply_I_I x uE vE

theorem toImNordenStructure_toAlmostComplex (g : HolomorphicRiemannianMetric E M) :
    g.toImNordenStructure.toAlmostComplex =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M :=
  rfl

theorem toImNordenStructure_metric (g : HolomorphicRiemannianMetric E M) :
    g.toImNordenStructure.metric = g.imMetric :=
  rfl

@[simp]
theorem toImNordenStructure_J_apply (g : HolomorphicRiemannianMetric E M) (x : M) (u : E) :
    g.toImNordenStructure.J x u = Complex.I • u := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  change g.toImNordenStructure.J x uR = Complex.I • u
  rw [NordenStructure.J_apply, toImNordenStructure_toAlmostComplex]
  exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x u

theorem reMetric_apply_J_left (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.reMetric x (g.toNordenStructure.J x u) v = -g.imMetric x u v := by
  let uE : E := u
  let vE : E := v
  change g.reMetric x (g.toNordenStructure.J x uE) vE = -g.imMetric x uE vE
  rw [g.toNordenStructure_J_apply x uE]
  exact g.reMetric_apply_I_left x uE vE

theorem reMetric_apply_J_right (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.reMetric x u (g.toNordenStructure.J x v) = -g.imMetric x u v := by
  let uE : E := u
  let vE : E := v
  change g.reMetric x uE (g.toNordenStructure.J x vE) = -g.imMetric x uE vE
  rw [g.toNordenStructure_J_apply x vE]
  exact g.reMetric_apply_I_right x uE vE

theorem imMetric_apply_J_left (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.imMetric x (g.toNordenStructure.J x u) v = g.reMetric x u v := by
  let uE : E := u
  let vE : E := v
  change g.imMetric x (g.toNordenStructure.J x uE) vE = g.reMetric x uE vE
  rw [g.toNordenStructure_J_apply x uE]
  exact g.imMetric_apply_I_left x uE vE

theorem imMetric_apply_J_right (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.imMetric x u (g.toNordenStructure.J x v) = g.reMetric x u v := by
  let uE : E := u
  let vE : E := v
  change g.imMetric x uE (g.toNordenStructure.J x vE) = g.reMetric x uE vE
  rw [g.toNordenStructure_J_apply x vE]
  exact g.imMetric_apply_I_right x uE vE

theorem toNordenStructure_associatedMetric_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.toNordenStructure.associatedMetric x u v = -g.imMetric x u v := by
  rw [NordenStructure.associatedMetric_apply]
  exact g.reMetric_apply_J_right x u v

theorem signature_reMetric [FiniteDimensional ℝ E] (g : HolomorphicRiemannianMetric E M)
    (x : M) :
    g.reMetric.signature x = (Module.finrank ℂ E, Module.finrank ℂ E) := by
  have hsig := g.toNordenStructure.signature_metric x
  have hmul : 2 * Module.finrank ℂ E = Module.finrank ℝ E := by
    have h := Module.finrank_mul_finrank ℝ ℂ E
    rwa [Complex.finrank_real_complex] at h
  have hdim : g.toNordenStructure.halfDim = Module.finrank ℂ E := by
    rw [NordenStructure.halfDim_def]
    omega
  rw [toNordenStructure_metric, hdim] at hsig
  exact hsig

theorem signature_imMetric [FiniteDimensional ℝ E] (g : HolomorphicRiemannianMetric E M)
    (x : M) :
    g.imMetric.signature x = (Module.finrank ℂ E, Module.finrank ℂ E) := by
  have hsig := g.toImNordenStructure.signature_metric x
  have hmul : 2 * Module.finrank ℂ E = Module.finrank ℝ E := by
    have h := Module.finrank_mul_finrank ℝ ℂ E
    rwa [Complex.finrank_real_complex] at h
  have hdim : g.toImNordenStructure.halfDim = Module.finrank ℂ E := by
    rw [NordenStructure.halfDim_def]
    omega
  rw [toImNordenStructure_metric, hdim] at hsig
  exact hsig

end HolomorphicRiemannianMetric

end RealAndImaginaryMetrics

section SharedLeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace HolomorphicRiemannianMetric

private def chartFrameField (x₀ : M) (u : E) : Π y : M, TangentSpace 𝓘(ℝ, E) y :=
  fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u

private def chartFrameFieldC (x₀ : M) (u : E) : Π y : M, TangentSpace 𝓘(ℂ, E) y :=
  fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y u

private theorem chartFrameField_self (x₀ : M) (u : E) : chartFrameField x₀ u x₀ = u :=
  TangentBundle.trivializationAt_symm_apply_self (I := 𝓘(ℝ, E)) x₀ u

private theorem contMDiffOn_chartFrameField (x₀ : M) (u : E) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (chartFrameField (E := E) (M := M) x₀ u y))
      (chartAt E x₀).source := by
  change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun y ↦ TotalSpace.mk' E y (chartFrameField (E := E) (M := M) x₀ u y))
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := u)).congr fun y hy ↦ ?_
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hy u)

private theorem contMDiffOn_chartFrameFieldC (x₀ : M) (u : E) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (chartFrameFieldC (E := E) (M := M) x₀ u y))
      (chartAt E x₀).source := by
  change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
    (fun y ↦ TotalSpace.mk' E y (chartFrameFieldC (E := E) (M := M) x₀ u y))
    (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).baseSet
  rw [(trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := u)).congr fun y hy ↦ ?_
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).apply_mk_symm hy u)

private theorem mdifferentiableAt_chartFrameField (x₀ : M) {y : M}
    (hy : y ∈ (chartAt E x₀).source) (u : E) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (chartFrameField (E := E) (M := M) x₀ u z)) y :=
  ((contMDiffOn_chartFrameField x₀ u y hy).contMDiffAt
    ((chartAt E x₀).open_source.mem_nhds hy)).mdifferentiableAt (by simp)

private theorem chartFrameField_apply_I_eq (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt E x₀).source) (u : E) :
    chartFrameField (E := E) (M := M) x₀ (Complex.I • u) y =
      g.toNordenStructure.J y (chartFrameField (E := E) (M := M) x₀ u y) := by
  let vE : E := chartFrameField (E := E) (M := M) x₀ u y
  change (chartFrameField (E := E) (M := M) x₀ (Complex.I • u) y : E) =
    (g.toNordenStructure.J y vE : E)
  rw [g.toNordenStructure_J_apply y vE]
  let wE : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u
  change ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • u) : E) =
    Complex.I • wE
  dsimp only [wE]
  rw [symm_trivializationAt_real_eq_complex x₀ hy (Complex.I • u),
    symm_trivializationAt_real_eq_complex x₀ hy u]
  have hL1 : ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y (Complex.I • u) : E) =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ y (Complex.I • u) :=
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL_apply (R := ℂ) hy (Complex.I • u)).symm
  have hL2 : ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y u : E) =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ y u :=
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL_apply (R := ℂ) hy u).symm
  rw [hL1, hL2]
  exact ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ y).map_smul Complex.I u

private theorem pairing_chartFrameField_contMDiffAt (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y₀ : M} (hy₀ : y₀ ∈ (chartAt E x₀).source) (u v : E) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞
      (fun y ↦ g y (chartFrameField (E := E) (M := M) x₀ u y)
        (chartFrameField (E := E) (M := M) x₀ v y)) y₀ := by
  have hX : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (chartFrameFieldC (E := E) (M := M) x₀ u y)) y₀ :=
    (contMDiffOn_chartFrameFieldC x₀ u y₀ hy₀).contMDiffAt
      ((chartAt E x₀).open_source.mem_nhds hy₀)
  have hY : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (chartFrameFieldC (E := E) (M := M) x₀ v y)) y₀ :=
    (contMDiffOn_chartFrameFieldC x₀ v y₀ hy₀).contMDiffAt
      ((chartAt E x₀).open_source.mem_nhds hy₀)
  refine (g.contMDiffAt_eval hX hY).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds hy₀] with y hy
  have hu := symm_trivializationAt_real_eq_complex x₀ hy u
  have hv := symm_trivializationAt_real_eq_complex x₀ hy v
  dsimp only [chartFrameField, chartFrameFieldC]
  change g y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u : E)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v : E) =
    g y ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y u : E)
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y v : E)
  rw [hu, hv]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mvfderiv_re_of_mdifferentiableAt_complex
    {f : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).re) x (w : TangentSpace 𝓘(ℝ, E) x) =
      (mvfderiv 𝓘(ℂ, E) f x (w : TangentSpace 𝓘(ℂ, E) x)).re := by
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let wC : TangentSpace 𝓘(ℂ, E) x := w
  have hfR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x := hf.restrictScalars ℝ
  have hre : mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).re) x wR =
      (mvfderiv 𝓘(ℝ, E) f x wR).re :=
    Complex.reCLM.mvfderiv_comp_apply hfR wR
  change mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).re) x wR = (mvfderiv 𝓘(ℂ, E) f x wC).re
  rw [hre]
  have hres := hf.mvfderiv_restrictScalarsSelf_apply ℝ
    ((TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) x).symm wR)
  have hL : TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) x
      ((TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) x).symm wR) = wR :=
    LinearEquiv.apply_symm_apply _ _
  have hR : RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E) x)
      ((TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) x).symm wR) = wC := by
    rw [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  rw [hL, hR] at hres
  rw [hres]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mvfderiv_re_apply_I_of_mdifferentiableAt_complex
    {f : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).re) x ((Complex.I • w : E) : TangentSpace 𝓘(ℝ, E) x) =
      -(mvfderiv 𝓘(ℂ, E) f x (w : TangentSpace 𝓘(ℂ, E) x)).im := by
  rw [mvfderiv_re_of_mdifferentiableAt_complex hf (Complex.I • w)]
  let wC : TangentSpace 𝓘(ℂ, E) x := w
  have hsmul : mvfderiv 𝓘(ℂ, E) f x (Complex.I • wC) =
      Complex.I * mvfderiv 𝓘(ℂ, E) f x wC := by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  change (mvfderiv 𝓘(ℂ, E) f x (Complex.I • wC)).re = -(mvfderiv 𝓘(ℂ, E) f x wC).im
  rw [hsmul, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private theorem cauchy_riemann_pairing_chartFrame (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt E x₀).source) (u v w : E) :
    mvfderiv 𝓘(ℝ, E)
        (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ u z)
          (chartFrameField (E := E) (M := M) x₀ v z)) y
        ((Complex.I • w : E) : TangentSpace 𝓘(ℝ, E) y) =
      mvfderiv 𝓘(ℝ, E)
        (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ u z)
          (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)) y
        (w : TangentSpace 𝓘(ℝ, E) y) := by
  have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
      (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)) y :=
    (g.pairing_chartFrameField_contMDiffAt x₀ hy u v).mdifferentiableAt (by simp)
  have hC_iv : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
      (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)) y :=
    (g.pairing_chartFrameField_contMDiffAt x₀ hy u (Complex.I • v)).mdifferentiableAt (by simp)
  have h_ev : (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)) =ᶠ[𝓝 y]
      (fun z ↦ Complex.I * g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)) := by
    filter_upwards [(chartAt E x₀).open_source.mem_nhds hy] with z hz
    let vE : E := chartFrameField (E := E) (M := M) x₀ v z
    let IvE : E := chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z
    have hlin : IvE = Complex.I • vE :=
      (congrArg (fun t : TangentSpace 𝓘(ℝ, E) z ↦ (t : E))
        (g.chartFrameField_apply_I_eq x₀ hz v)).trans (g.toNordenStructure_J_apply z vE)
    let uC : TangentSpace 𝓘(ℂ, E) z := chartFrameField (E := E) (M := M) x₀ u z
    let vC : TangentSpace 𝓘(ℂ, E) z := vE
    let IvC : TangentSpace 𝓘(ℂ, E) z := IvE
    change g z uC IvC = Complex.I * g z uC vC
    rw [show IvC = Complex.I • vC from hlin]
    exact g.apply_I_right z uC vC
  have heq_f : mvfderiv 𝓘(ℂ, E)
      (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)) y =
      Complex.I • mvfderiv 𝓘(ℂ, E)
        (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
          (chartFrameField (E := E) (M := M) x₀ v z)) y := by
    rw [Filter.EventuallyEq.mvfderiv_eq h_ev]
    exact TauCeti.mvfderiv_const_smul_field _ y Complex.I
  have hLHS : (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)) =
      (fun z ↦ (g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)).re) := by
    ext z; exact g.reMetric_apply z _ _
  have hRHS : (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)) =
      (fun z ↦ (g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)).re) := by
    ext z; exact g.reMetric_apply z _ _
  let wC : TangentSpace 𝓘(ℂ, E) y := w
  have h1 : (mvfderiv 𝓘(ℂ, E) (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ (Complex.I • v) z)) y wC).re =
      ((Complex.I • mvfderiv 𝓘(ℂ, E) (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)) y) wC).re :=
    congrArg (fun L : TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ ↦ (L wC).re) heq_f
  have h2 : ((Complex.I • mvfderiv 𝓘(ℂ, E) (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)) y) wC).re =
      -(mvfderiv 𝓘(ℂ, E) (fun z ↦ g z (chartFrameField (E := E) (M := M) x₀ u z)
        (chartFrameField (E := E) (M := M) x₀ v z)) y wC).im := by
    change (Complex.I * mvfderiv 𝓘(ℂ, E) _ y wC).re = _
    rw [Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [hLHS, hRHS, mvfderiv_re_apply_I_of_mdifferentiableAt_complex hC w,
    mvfderiv_re_of_mdifferentiableAt_complex hC_iv w]
  exact (h1.trans h2).symm

section FiniteDim

variable [FiniteDimensional ℂ E]

private theorem mlieBracket_chartFrameField (x₀ : M) {y : M}
    (hy : y ∈ (chartAt E x₀).source) (a b : E) :
    mlieBracket 𝓘(ℝ, E) (chartFrameField (E := E) (M := M) x₀ a)
      (chartFrameField (E := E) (M := M) x₀ b) y = 0 := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ (𝕜' := ℂ) inferInstance
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by simpa [extChartAt_source] using hy
  exact TauCeti.Manifold.mlieBracket_symm_trivializationAt x₀ hy' a b

private theorem cov_chartFrameField_pairing_at (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt E x₀).source) (u v w : E) :
    2 * g.reMetric y
        (g.reMetric.leviCivitaConnection (chartFrameField (E := E) (M := M) x₀ v) y
          (chartFrameField (E := E) (M := M) x₀ u y))
        (chartFrameField (E := E) (M := M) x₀ w y) =
      mvfderiv 𝓘(ℝ, E)
          (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ v z)
            (chartFrameField (E := E) (M := M) x₀ w z)) y
          (chartFrameField (E := E) (M := M) x₀ u y) +
        mvfderiv 𝓘(ℝ, E)
          (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ w z)
            (chartFrameField (E := E) (M := M) x₀ u z)) y
          (chartFrameField (E := E) (M := M) x₀ v y) -
        mvfderiv 𝓘(ℝ, E)
          (fun z ↦ g.reMetric z (chartFrameField (E := E) (M := M) x₀ u z)
            (chartFrameField (E := E) (M := M) x₀ v z)) y
          (chartFrameField (E := E) (M := M) x₀ w y) := by
  have hX := mdifferentiableAt_chartFrameField (E := E) (M := M) x₀ hy u
  have hY := mdifferentiableAt_chartFrameField (E := E) (M := M) x₀ hy v
  have hZ := mdifferentiableAt_chartFrameField (E := E) (M := M) x₀ hy w
  rw [g.reMetric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul hX hY hZ,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply,
    mlieBracket_chartFrameField x₀ hy u v,
    mlieBracket_chartFrameField x₀ hy v w,
    mlieBracket_chartFrameField x₀ hy u w]
  simp only [map_zero, zero_apply, add_zero, sub_zero]

/-- The Norden structure associated to a holomorphic Riemannian metric is anti-Kähler (`𝒲₀`),
i.e., `∇ J = 0` for the Levi-Civita connection of `g.reMetric`. -/
theorem toNordenStructure_isW0 (g : HolomorphicRiemannianMetric E M) :
    g.toNordenStructure.IsW0 := by
  rw [NordenStructure.isW0_iff_covDerivJ_eq_zero]
  intro x u v
  apply (g.reMetric.nondegenerate x).1
  intro w
  let uE : E := u
  let vE : E := v
  let wE : E := w
  let S := g.toNordenStructure
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  let X := chartFrameField (E := E) (M := M) x uE
  let Y := chartFrameField (E := E) (M := M) x vE
  let Z := chartFrameField (E := E) (M := M) x wE
  let JY := chartFrameField (E := E) (M := M) x (Complex.I • vE)
  let JZ := chartFrameField (E := E) (M := M) x (Complex.I • wE)
  have hY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (Y z)) x :=
    mdifferentiableAt_chartFrameField x hx vE
  have hJY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (JY z)) x :=
    mdifferentiableAt_chartFrameField x hx (Complex.I • vE)
  have hJ_ev : (fun y ↦ S.J y (Y y)) =ᶠ[𝓝 x] JY := by
    filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
    exact (g.chartFrameField_apply_I_eq x hy vE).symm
  have hJ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (S.J z (Y z))) x :=
    S.toAlmostComplex.mdifferentiableAt_apply hY
  have hcov_J : S.cov (fun y ↦ S.J y (Y y)) x u = S.cov JY x u :=
    congrArg (· u) (S.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hJ_diff hJY Filter.univ_mem hJ_ev)
  have hcovDerivJ_val : S.covDerivJ x u v = S.cov JY x u - S.J x (S.cov Y x u) := by
    have h := S.covDerivJ_apply hY u
    dsimp only [Y] at h
    rw [chartFrameField_self x vE] at h
    rw [h, hcov_J]
  rw [hcovDerivJ_val, map_sub]
  change g.reMetric x (S.cov JY x u) w - g.reMetric x (S.J x (S.cov Y x u)) w = 0
  rw [sub_eq_zero,
    show g.reMetric x (S.J x (S.cov Y x u)) w = g.reMetric x (S.cov Y x u) (S.J x w) from by
      rw [← toNordenStructure_metric g]
      exact S.metric_J_apply x (S.cov Y x u) w]
  have hhalf : 2 * g.reMetric x (S.cov JY x u) w = 2 * g.reMetric x (S.cov Y x u) (S.J x w) := by
    have h1 := g.cov_chartFrameField_pairing_at x hx uE (Complex.I • vE) wE
    have h2 := g.cov_chartFrameField_pairing_at x hx uE vE (Complex.I • wE)
    simp only [chartFrameField_self] at h1 h2
    have hcov_JY : g.reMetric.leviCivitaConnection JY x uE = S.cov JY x u := by
      rw [NordenStructure.cov_def, toNordenStructure_metric]
    have hcov_Y : g.reMetric.leviCivitaConnection Y x uE = S.cov Y x u := by
      rw [NordenStructure.cov_def, toNordenStructure_metric]
    rw [hcov_JY] at h1
    rw [hcov_Y] at h2
    change 2 * g.reMetric x (S.cov JY x u) w = _ at h1
    change 2 * g.reMetric x (S.cov Y x u) (Complex.I • wE) = _ at h2
    change 2 * g.reMetric x (S.cov JY x u) w = 2 * g.reMetric x (S.cov Y x u) (S.J x wE)
    rw [g.toNordenStructure_J_apply x wE, h1, h2]
    have ht1 : (fun z ↦ g.reMetric z (JY z) (Z z)) =ᶠ[𝓝 x]
        (fun z ↦ g.reMetric z (Y z) (JZ z)) := by
      filter_upwards [(chartAt E x).open_source.mem_nhds hx] with z hz
      dsimp only [JY, JZ, Y, Z]
      rw [g.chartFrameField_apply_I_eq x hz vE, g.chartFrameField_apply_I_eq x hz wE,
        g.reMetric_apply_J_left, g.reMetric_apply_J_right]
    have ht2 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (Z z) (X z)) x (Complex.I • vE) =
        mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (JZ z) (X z)) x vE := by
      rw [g.cauchy_riemann_pairing_chartFrame x hx wE uE vE]
      let vR : TangentSpace 𝓘(ℝ, E) x := vE
      refine congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦ L vR)
        (Filter.EventuallyEq.mvfderiv_eq ?_)
      filter_upwards [(chartAt E x).open_source.mem_nhds hx] with z hz
      dsimp only [JZ, Z, X]
      rw [g.chartFrameField_apply_I_eq x hz uE, g.chartFrameField_apply_I_eq x hz wE,
        g.reMetric_apply_J_right, g.reMetric_apply_J_left]
    have ht3 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (X z) (JY z)) x wE =
        mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (X z) (Y z)) x (Complex.I • wE) :=
      (g.cauchy_riemann_pairing_chartFrame x hx uE vE wE).symm
    rw [Filter.EventuallyEq.mvfderiv_eq ht1, ht2, ht3]
  linarith

/-- The Norden structure associated to a holomorphic Riemannian metric is isotropic Kähler. -/
theorem toNordenStructure_isIsotropicKahler (g : HolomorphicRiemannianMetric E M) :
    g.toNordenStructure.IsIsotropicKahler :=
  g.toNordenStructure_isW0.isIsotropicKahler

/-- Parallelism of `J` under the Levi-Civita connection of `g.reMetric` on any differentiable
vector field. -/
theorem reMetric_leviCivitaConnection_apply_J (g : HolomorphicRiemannianMetric E M)
    {Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (fun z ↦ TotalSpace.mk' E z (Y z)) x)
    (u : TangentSpace 𝓘(ℝ, E) x) :
    g.reMetric.leviCivitaConnection (fun y ↦ g.toNordenStructure.J y (Y y)) x u =
      g.toNordenStructure.J x (g.reMetric.leviCivitaConnection Y x u) := by
  have h0 := (NordenStructure.isW0_iff_covDerivJ_eq_zero g.toNordenStructure).1
    g.toNordenStructure_isW0 x u (Y x)
  rw [g.toNordenStructure.covDerivJ_apply hY u, NordenStructure.cov_def,
    toNordenStructure_metric] at h0
  exact sub_eq_zero.1 h0

/-- The Levi-Civita connection of `g.reMetric` is also metric-compatible with `g.imMetric`. -/
theorem isMetricCompatible_imMetric_reMetric (g : HolomorphicRiemannianMetric E M) :
    g.imMetric.IsMetricCompatible g.reMetric.leviCivitaConnection := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  let S := g.toNordenStructure
  have hJZ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (S.J z (Z z))) x :=
    S.toAlmostComplex.mdifferentiableAt_apply hZ
  have hm := g.reMetric.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hY hJZ v
  have him_eq : (fun y ↦ g.imMetric y (Y y) (Z y)) =
      (-1 : ℝ) • (fun y ↦ g.reMetric y (Y y) (S.J y (Z y))) := by
    ext y
    change g.imMetric y (Y y) (Z y) = (-1 : ℝ) * g.reMetric y (Y y) (S.J y (Z y))
    rw [g.reMetric_apply_J_right y (Y y) (Z y)]
    ring
  rw [him_eq, TauCeti.mvfderiv_const_smul_field, smul_apply, hm,
    g.reMetric_leviCivitaConnection_apply_J hZ v, g.reMetric_apply_J_right,
    g.reMetric_apply_J_right]
  simp only [smul_eq_mul]
  ring

/-- The Levi-Civita connection of `g.reMetric` is a Levi-Civita connection for `g.imMetric`. -/
theorem isLeviCivitaConnection_imMetric (g : HolomorphicRiemannianMetric E M) :
    g.imMetric.IsLeviCivitaConnection g.reMetric.leviCivitaConnection :=
  ⟨g.isMetricCompatible_imMetric_reMetric,
    g.reMetric.isLeviCivitaConnection_leviCivitaConnection.torsion⟩

/-- The real and imaginary parts of a holomorphic Riemannian metric have the exact same
Levi-Civita connection on differentiable vector fields. -/
theorem reMetric_leviCivitaConnection_eq_imMetric (g : HolomorphicRiemannianMetric E M)
    {Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (fun z ↦ TotalSpace.mk' E z (Y z)) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    g.reMetric.leviCivitaConnection Y x v = g.imMetric.leviCivitaConnection Y x v :=
  g.isLeviCivitaConnection_imMetric.uniqueness
    g.imMetric.isLeviCivitaConnection_leviCivitaConnection hY v

/-- The difference tensor between the Levi-Civita connections of `g.reMetric` and `g.imMetric`
vanishes identically. -/
theorem reMetric_leviCivitaConnection_difference_eq_zero (g : HolomorphicRiemannianMetric E M) :
    g.reMetric.leviCivitaConnection.difference g.imMetric.leviCivitaConnection = 0 :=
  g.isLeviCivitaConnection_imMetric.difference_eq_zero
    g.imMetric.isLeviCivitaConnection_leviCivitaConnection

/-- The `(1, 3)` curvature tensors of `g.reMetric` and `g.imMetric` coincide everywhere. -/
theorem reMetric_leviCivitaConnection_curvatureTensor_eq_imMetric
    (g : HolomorphicRiemannianMetric E M) [T2Space M] (x : M) :
    g.toNordenStructure.cov.curvatureTensor x =
      g.toImNordenStructure.cov.curvatureTensor x :=
  g.toNordenStructure.cov.curvatureTensor_congr
    (fun σ hσ y ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [NordenStructure.cov_def, NordenStructure.cov_def,
        toNordenStructure_metric, toImNordenStructure_metric]
      exact g.reMetric_leviCivitaConnection_eq_imMetric (hσ.mdifferentiable (by simp) y) v) x

end FiniteDim

end HolomorphicRiemannianMetric

end SharedLeviCivita

end Manifold
