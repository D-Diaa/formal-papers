/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HolomorphicRiemannianMetric

import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Complex Curvature Tensor and Sectional Curvature for Holomorphic Metrics

This module establishes the `ℂ`-multilinearity of the `(1, 3)`-curvature tensor of a
holomorphic Riemannian metric `g`, defines the `ℂ`-multilinear complex `(0, 4)`-curvature tensor,
complex `2`-plane discriminant, nondegenerate complex `2`-planes, complex sectional curvature, and
constant complex sectional curvature, and constructs flat constant-metric and `ℂ × ℂ` witnesses.

## Main declarations

- `Manifold.HolomorphicRiemannianMetric.curvatureTensor_apply_I_third`,
  `Manifold.HolomorphicRiemannianMetric.curvatureTensor_apply_I_first`,
  `Manifold.HolomorphicRiemannianMetric.curvatureTensor_apply_I_second`: `ℂ`-linearity of the
  `(1, 3)`-curvature tensor in each tangent slot.
- `Manifold.HolomorphicRiemannianMetric.complexCurvature₀₄`,
  `Manifold.HolomorphicRiemannianMetric.complexCurvature₀₄_antisymm_first`,
  `Manifold.HolomorphicRiemannianMetric.complexCurvature₀₄_antisymm_last`,
  `Manifold.HolomorphicRiemannianMetric.complexCurvature₀₄_swap_pairs`: `ℂ`-multilinear `(0, 4)`
  curvature tensor and algebraic Bianchi symmetries.
- `Manifold.HolomorphicRiemannianMetric.complexPlaneDisc`,
  `Manifold.HolomorphicRiemannianMetric.IsComplexNonDegeneratePlane`,
  `Manifold.HolomorphicRiemannianMetric.complexSectionalCurvature`,
  `Manifold.HolomorphicRiemannianMetric.IsConstantSectionalCurvature`: complex sectional curvature.
- `Manifold.HolomorphicRiemannianMetric.const`,
  `Manifold.HolomorphicRiemannianMetric.const_curvatureTensor_eq_zero`,
  `Manifold.HolomorphicRiemannianMetric.const_isConstantSectionalCurvature_zero`,
  `Manifold.HolomorphicRiemannianMetric.flatProdTwo`,
  `Manifold.HolomorphicRiemannianMetric.flatProdTwo_witness`: constant holomorphic metrics and
  flat witness on `ℂ × ℂ`.
-/

public section

noncomputable section

open Bundle CovariantDerivative ENat FiberBundle Function Manifold TauCeti VectorField
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace Manifold

namespace HolomorphicRiemannianMetric

section CurvatureHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem symm_trivializationAt_real_eq_complex' (a : M) {y : M}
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

private def frameField (x₀ : M) (u : E) : Π y : M, TangentSpace 𝓘(ℝ, E) y :=
  fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u

private def frameFieldC (x₀ : M) (u : E) : Π y : M, TangentSpace 𝓘(ℂ, E) y :=
  fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y u

private theorem frameField_self (x₀ : M) (u : E) : frameField x₀ u x₀ = u :=
  TangentBundle.trivializationAt_symm_apply_self (I := 𝓘(ℝ, E)) x₀ u

private theorem frameFieldC_eq_extend (x₀ : M) (u : E) :
    frameFieldC x₀ u =
      FiberBundle.extend (F := E) (E := TangentSpace 𝓘(ℂ, E)) (x := x₀)
        (u : TangentSpace 𝓘(ℂ, E) x₀) :=
  (TauCeti.Manifold.extend_eq_trivializationAt_symm (I := 𝓘(ℂ, E))
    (u : TangentSpace 𝓘(ℂ, E) x₀)).symm

private theorem contMDiffOn_frameField (x₀ : M) (u : E) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (frameField (M := M) x₀ u y))
      (chartAt E x₀).source := by
  change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun y ↦ TotalSpace.mk' E y (frameField (M := M) x₀ u y))
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := u)).congr fun y hy ↦ ?_
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hy u)

private theorem contMDiffOn_frameFieldC (x₀ : M) (u : E) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (frameFieldC (M := M) x₀ u y))
      (chartAt E x₀).source := by
  change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
    (fun y ↦ TotalSpace.mk' E y (frameFieldC (M := M) x₀ u y))
    (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).baseSet
  rw [(trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := u)).congr fun y hy ↦ ?_
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).apply_mk_symm hy u)

private theorem mdifferentiableAt_frameField (x₀ : M) {y : M}
    (hy : y ∈ (chartAt E x₀).source) (u : E) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (frameField (M := M) x₀ u z)) y :=
  ((contMDiffOn_frameField x₀ u y hy).contMDiffAt
    ((chartAt E x₀).open_source.mem_nhds hy)).mdifferentiableAt (by simp)

private theorem frameField_apply_I_eq (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt E x₀).source) (u : E) :
    frameField (M := M) x₀ (Complex.I • u) y =
      g.toNordenStructure.J y (frameField (M := M) x₀ u y) := by
  let vE : E := frameField (M := M) x₀ u y
  change (frameField (M := M) x₀ (Complex.I • u) y : E) =
    (g.toNordenStructure.J y vE : E)
  rw [g.toNordenStructure_J_apply y vE]
  let wE : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u
  change ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • u) : E) =
    Complex.I • wE
  dsimp only [wE]
  rw [symm_trivializationAt_real_eq_complex' x₀ hy (Complex.I • u),
    symm_trivializationAt_real_eq_complex' x₀ hy u]
  have hL1 : ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y (Complex.I • u) : E) =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ y (Complex.I • u) :=
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL_apply (R := ℂ) hy (Complex.I • u)).symm
  have hL2 : ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y u : E) =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ y u :=
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL_apply (R := ℂ) hy u).symm
  rw [hL1, hL2]
  exact ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ y).map_smul Complex.I u

private theorem pairing_frameField_contMDiffAt (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y₀ : M} (hy₀ : y₀ ∈ (chartAt E x₀).source) (u v : E) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞
      (fun y ↦ g y (frameField (M := M) x₀ u y) (frameField (M := M) x₀ v y)) y₀ := by
  have hX : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (frameFieldC (M := M) x₀ u y)) y₀ :=
    (contMDiffOn_frameFieldC x₀ u y₀ hy₀).contMDiffAt
      ((chartAt E x₀).open_source.mem_nhds hy₀)
  have hY : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ TotalSpace.mk' E y (frameFieldC (M := M) x₀ v y)) y₀ :=
    (contMDiffOn_frameFieldC x₀ v y₀ hy₀).contMDiffAt
      ((chartAt E x₀).open_source.mem_nhds hy₀)
  refine (g.contMDiffAt_eval hX hY).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds hy₀] with y hy
  have hu := symm_trivializationAt_real_eq_complex' x₀ hy u
  have hv := symm_trivializationAt_real_eq_complex' x₀ hy v
  dsimp only [frameField, frameFieldC]
  change g y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u : E)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v : E) =
    g y ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y u : E)
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symm y v : E)
  rw [hu, hv]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mvfderiv_re_of_mdiff_complex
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
private theorem mvfderiv_im_of_mdiff_complex
    {f : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).im) x (w : TangentSpace 𝓘(ℝ, E) x) =
      (mvfderiv 𝓘(ℂ, E) f x (w : TangentSpace 𝓘(ℂ, E) x)).im := by
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let wC : TangentSpace 𝓘(ℂ, E) x := w
  have hfR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x := hf.restrictScalars ℝ
  have him : mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).im) x wR =
      (mvfderiv 𝓘(ℝ, E) f x wR).im :=
    Complex.imCLM.mvfderiv_comp_apply hfR wR
  change mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).im) x wR = (mvfderiv 𝓘(ℂ, E) f x wC).im
  rw [him]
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
private theorem mvfderiv_re_apply_I_of_mdiff_complex
    {f : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (w : E) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (f y).re) x ((Complex.I • w : E) : TangentSpace 𝓘(ℝ, E) x) =
      -(mvfderiv 𝓘(ℂ, E) f x (w : TangentSpace 𝓘(ℂ, E) x)).im := by
  rw [mvfderiv_re_of_mdiff_complex hf (Complex.I • w)]
  let wC : TangentSpace 𝓘(ℂ, E) x := w
  have hsmul : mvfderiv 𝓘(ℂ, E) f x (Complex.I • wC) =
      Complex.I * mvfderiv 𝓘(ℂ, E) f x wC := by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  change (mvfderiv 𝓘(ℂ, E) f x (Complex.I • wC)).re = -(mvfderiv 𝓘(ℂ, E) f x wC).im
  rw [hsmul, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private theorem mvfderiv_complex_pairing_frame_mdiffAt
    (g : HolomorphicRiemannianMetric E M) (x₀ : M) (a b c : E) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
      (fun y ↦ mvfderiv 𝓘(ℂ, E)
        (fun z ↦ g z (frameField (M := M) x₀ a z) (frameField (M := M) x₀ b z))
        y (frameFieldC (M := M) x₀ c y)) x₀ := by
  let P : M → ℂ := fun z ↦ g z (frameField (M := M) x₀ a z) (frameField (M := M) x₀ b z)
  have hP : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ P x₀ :=
    g.pairing_frameField_contMDiffAt x₀ (mem_chart_source E x₀) a b
  let φ : E → ℂ := P ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let z₀ : E := extChartAt 𝓘(ℂ, E) x₀ x₀
  have hz₀_tgt : z₀ ∈ (extChartAt 𝓘(ℂ, E) x₀).target :=
    (extChartAt 𝓘(ℂ, E) x₀).map_source (mem_extChartAt_source x₀)
  have hchart_symm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x₀).symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀ z₀ hz₀_tgt).contMDiffAt (extChartAt_target_mem_nhds x₀)
  have hφ_m : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ φ z₀ := by
    have hP' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ P ((extChartAt 𝓘(ℂ, E) x₀).symm z₀) := by
      rwa [(extChartAt 𝓘(ℂ, E) x₀).left_inv (mem_extChartAt_source x₀)]
    exact hP'.comp z₀ hchart_symm
  have hφ_cd : ContDiffAt ℂ ∞ φ z₀ := contMDiffAt_iff_contDiffAt.mp hφ_m
  have hfd_cd : ContDiffAt ℂ ∞ (fun z ↦ fderiv ℂ φ z) z₀ := by
    simpa using hφ_cd.fderiv_right (m := ∞) (by simp)
  have hfd_cont : ContDiffAt ℂ ∞ (fun z ↦ fderiv ℂ φ z c) z₀ :=
    (ContinuousLinearMap.apply ℂ ℂ c).contDiff.contDiffAt.comp z₀ hfd_cd
  have hcomp_diff : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
      ((fun z ↦ fderiv ℂ φ z c) ∘ extChartAt 𝓘(ℂ, E) x₀) x₀ := by
    have h1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun z ↦ fderiv ℂ φ z c)
        (extChartAt 𝓘(ℂ, E) x₀ x₀) :=
      ((contMDiffAt_iff_contDiffAt (n := ∞)).2 hfd_cont).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) x₀ :=
      (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source E x₀)).mdifferentiableAt (by simp)
    exact h1.comp x₀ h2
  refine hcomp_diff.congr_of_eventuallyEq ?_
  have hev := TauCeti.Manifold.mvfderiv_extend_eventuallyEq (I := 𝓘(ℂ, E))
    (hP.of_le (by simp)) (c : TangentSpace 𝓘(ℂ, E) x₀)
  rwa [← frameFieldC_eq_extend x₀ c] at hev

section FiniteDim

variable [FiniteDimensional ℂ E]

private theorem mlieBracket_frameField (x₀ : M) {y : M}
    (hy : y ∈ (chartAt E x₀).source) (a b : E) :
    mlieBracket 𝓘(ℝ, E) (frameField (M := M) x₀ a)
      (frameField (M := M) x₀ b) y = 0 := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ (𝕜' := ℂ) inferInstance
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by simpa [extChartAt_source] using hy
  exact TauCeti.Manifold.mlieBracket_symm_trivializationAt x₀ hy' a b

private theorem cov_frameField_pairing_at (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt E x₀).source) (u v w : E) :
    2 * g.reMetric y
        (g.reMetric.leviCivitaConnection (frameField (M := M) x₀ v) y
          (frameField (M := M) x₀ u y))
        (frameField (M := M) x₀ w y) =
      mvfderiv 𝓘(ℝ, E)
          (fun z ↦ g.reMetric z (frameField (M := M) x₀ v z)
            (frameField (M := M) x₀ w z)) y (frameField (M := M) x₀ u y) +
        mvfderiv 𝓘(ℝ, E)
          (fun z ↦ g.reMetric z (frameField (M := M) x₀ w z)
            (frameField (M := M) x₀ u z)) y (frameField (M := M) x₀ v y) -
        mvfderiv 𝓘(ℝ, E)
          (fun z ↦ g.reMetric z (frameField (M := M) x₀ u z)
            (frameField (M := M) x₀ v z)) y (frameField (M := M) x₀ w y) := by
  have hX := mdifferentiableAt_frameField (M := M) x₀ hy u
  have hY := mdifferentiableAt_frameField (M := M) x₀ hy v
  have hZ := mdifferentiableAt_frameField (M := M) x₀ hy w
  rw [g.reMetric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul hX hY hZ,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply,
    mlieBracket_frameField x₀ hy u v,
    mlieBracket_frameField x₀ hy v w,
    mlieBracket_frameField x₀ hy u w]
  simp only [map_zero, zero_apply, add_zero, sub_zero]

private theorem complexPairing_cov_frame_mdiffAt
    (g : HolomorphicRiemannianMetric E M) (x₀ : M) (u v w : E) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
      (fun y ↦ (g y : E →L[ℂ] E →L[ℂ] ℂ)
        (g.reMetric.leviCivitaConnection (frameField (M := M) x₀ v) y
          (frameField (M := M) x₀ u y))
        (frameField (M := M) x₀ w y)) x₀ := by
  let X := frameField (M := M) x₀ u
  let Y := frameField (M := M) x₀ v
  let Z := frameField (M := M) x₀ w
  let XC := frameFieldC (M := M) x₀ u
  let YC := frameFieldC (M := M) x₀ v
  let ZC := frameFieldC (M := M) x₀ w
  let P (a b : E) : M → ℂ :=
    fun z ↦ g z (frameField (M := M) x₀ a z) (frameField (M := M) x₀ b z)
  let F : M → ℂ := fun y ↦
    ((2 : ℂ)⁻¹) *
      (mvfderiv 𝓘(ℂ, E) (P v w) y (XC y) + mvfderiv 𝓘(ℂ, E) (P w u) y (YC y) -
        mvfderiv 𝓘(ℂ, E) (P u v) y (ZC y))
  have hF : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F x₀ := by
    have h1 := g.mvfderiv_complex_pairing_frame_mdiffAt x₀ v w u
    have h2 := g.mvfderiv_complex_pairing_frame_mdiffAt x₀ w u v
    have h3 := g.mvfderiv_complex_pairing_frame_mdiffAt x₀ u v w
    exact ((h1.add h2).sub h3).const_smul ((2 : ℂ)⁻¹)
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with y hy
  have hP_vw : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (P v w) y :=
    (g.pairing_frameField_contMDiffAt x₀ hy v w).mdifferentiableAt (by simp)
  have hP_wu : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (P w u) y :=
    (g.pairing_frameField_contMDiffAt x₀ hy w u).mdifferentiableAt (by simp)
  have hP_uv : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (P u v) y :=
    (g.pairing_frameField_contMDiffAt x₀ hy u v).mdifferentiableAt (by simp)
  have hXC : (XC y : E) = (X y : E) := (symm_trivializationAt_real_eq_complex' x₀ hy u).symm
  have hYC : (YC y : E) = (Y y : E) := (symm_trivializationAt_real_eq_complex' x₀ hy v).symm
  have hZC : (ZC y : E) = (Z y : E) := (symm_trivializationAt_real_eq_complex' x₀ hy w).symm
  have hcov_re := g.cov_frameField_pairing_at x₀ hy u v w
  have hcov_im := g.cov_frameField_pairing_at x₀ hy u v (Complex.I • w)
  let covY : TangentSpace 𝓘(ℝ, E) y := g.reMetric.leviCivitaConnection Y y (X y)
  let covYC : TangentSpace 𝓘(ℂ, E) y := covY
  let zC : TangentSpace 𝓘(ℂ, E) y := Z y
  have hre : 2 * (g y covYC zC).re =
      (mvfderiv 𝓘(ℂ, E) (P v w) y (XC y) + mvfderiv 𝓘(ℂ, E) (P w u) y (YC y) -
        mvfderiv 𝓘(ℂ, E) (P u v) y (ZC y)).re := by
    have hgre : (g y covYC zC).re = g.reMetric y covY (Z y) := (g.reMetric_apply y covY (Z y)).symm
    rw [hgre, hcov_re]
    have h1 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (Y z) (Z z)) y (X y) =
        (mvfderiv 𝓘(ℂ, E) (P v w) y (XC y)).re := by
      have h' := mvfderiv_re_of_mdiff_complex hP_vw (X y)
      simpa only [P, reMetric_apply, hXC] using h'
    have h2 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (Z z) (X z)) y (Y y) =
        (mvfderiv 𝓘(ℂ, E) (P w u) y (YC y)).re := by
      have h' := mvfderiv_re_of_mdiff_complex hP_wu (Y y)
      simpa only [P, reMetric_apply, hYC] using h'
    have h3 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (X z) (Y z)) y (Z y) =
        (mvfderiv 𝓘(ℂ, E) (P u v) y (ZC y)).re := by
      have h' := mvfderiv_re_of_mdiff_complex hP_uv (Z y)
      simpa only [P, reMetric_apply, hZC] using h'
    rw [h1, h2, h3, Complex.sub_re, Complex.add_re]
  have him : 2 * (g y covYC zC).im =
      (mvfderiv 𝓘(ℂ, E) (P v w) y (XC y) + mvfderiv 𝓘(ℂ, E) (P w u) y (YC y) -
        mvfderiv 𝓘(ℂ, E) (P u v) y (ZC y)).im := by
    let zE : E := Z y
    have hJZ : (frameField (M := M) x₀ (Complex.I • w) y : E) = Complex.I • zE := by
      rw [g.frameField_apply_I_eq x₀ hy w, g.toNordenStructure_J_apply y zE]
    have hIm_lhs : (g y covYC zC).im =
        -g.reMetric y covY (frameField (M := M) x₀ (Complex.I • w) y) := by
      have hreI := g.reMetric_apply_I_right y covY zE
      rw [← hJZ] at hreI
      rw [← g.imMetric_apply y covY (Z y), hreI]
      ring
    rw [hIm_lhs, show 2 * -g.reMetric y covY (frameField (M := M) x₀ (Complex.I • w) y) =
        -(2 * g.reMetric y covY (frameField (M := M) x₀ (Complex.I • w) y)) by ring, hcov_im]
    have ht1 : (fun z ↦ g.reMetric z (Y z) (frameField (M := M) x₀ (Complex.I • w) z)) =ᶠ[𝓝 y]
        fun z ↦ -(P v w z).im := by
      filter_upwards [(chartAt E x₀).open_source.mem_nhds hy] with z hz
      let ZzE : E := Z z
      have hlin : (frameField (M := M) x₀ (Complex.I • w) z : E) = Complex.I • ZzE := by
        rw [g.frameField_apply_I_eq x₀ hz w, g.toNordenStructure_J_apply z ZzE]
      have hreI := g.reMetric_apply_I_right z (Y z) ZzE
      rw [← hlin] at hreI
      rw [hreI, g.imMetric_apply]
    have ht2 : (fun z ↦ g.reMetric z (frameField (M := M) x₀ (Complex.I • w) z) (X z)) =ᶠ[𝓝 y]
        fun z ↦ -(P w u z).im := by
      filter_upwards [(chartAt E x₀).open_source.mem_nhds hy] with z hz
      let ZzE : E := Z z
      have hlin : (frameField (M := M) x₀ (Complex.I • w) z : E) = Complex.I • ZzE := by
        rw [g.frameField_apply_I_eq x₀ hz w, g.toNordenStructure_J_apply z ZzE]
      have hreI := g.reMetric_apply_I_left z ZzE (X z)
      rw [← hlin] at hreI
      rw [hreI, g.imMetric_apply]
    have h1 : mvfderiv 𝓘(ℝ, E)
        (fun z ↦ g.reMetric z (Y z) (frameField (M := M) x₀ (Complex.I • w) z)) y (X y) =
        -(mvfderiv 𝓘(ℂ, E) (P v w) y (XC y)).im := by
      rw [Filter.EventuallyEq.mvfderiv_eq ht1,
        show (fun z ↦ -(P v w z).im) = (-1 : ℝ) • (fun z ↦ (P v w z).im) from by funext z; simp,
        TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
      have h' := mvfderiv_im_of_mdiff_complex hP_vw (X y)
      rw [h', ← hXC]
      ring
    have h2 : mvfderiv 𝓘(ℝ, E)
        (fun z ↦ g.reMetric z (frameField (M := M) x₀ (Complex.I • w) z) (X z)) y (Y y) =
        -(mvfderiv 𝓘(ℂ, E) (P w u) y (YC y)).im := by
      rw [Filter.EventuallyEq.mvfderiv_eq ht2,
        show (fun z ↦ -(P w u z).im) = (-1 : ℝ) • (fun z ↦ (P w u z).im) from by funext z; simp,
        TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
      have h' := mvfderiv_im_of_mdiff_complex hP_wu (Y y)
      rw [h', ← hYC]
      ring
    have h3 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (X z) (Y z)) y
        (frameField (M := M) x₀ (Complex.I • w) y) =
        -(mvfderiv 𝓘(ℂ, E) (P u v) y (ZC y)).im := by
      have hJZ' : (frameField (M := M) x₀ (Complex.I • w) y : TangentSpace 𝓘(ℝ, E) y) =
          ((Complex.I • zE : E) : TangentSpace 𝓘(ℝ, E) y) := hJZ
      rw [hJZ']
      have h' := mvfderiv_re_apply_I_of_mdiff_complex hP_uv zE
      simpa only [P, reMetric_apply, zE, hZC] using h'
    rw [h1, h2, h3, Complex.sub_im, Complex.add_im]
    ring
  have h2eq : (2 : ℂ) * (g y covYC zC) =
      mvfderiv 𝓘(ℂ, E) (P v w) y (XC y) + mvfderiv 𝓘(ℂ, E) (P w u) y (YC y) -
        mvfderiv 𝓘(ℂ, E) (P u v) y (ZC y) := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  change (g y covYC zC) = F y
  dsimp only [F]
  rw [← h2eq]
  ring

private theorem cov_frame_apply_frame_I (g : HolomorphicRiemannianMetric E M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt E x₀).source) (u v : E) :
    g.reMetric.leviCivitaConnection (frameField (M := M) x₀ v) y
        (frameField (M := M) x₀ (Complex.I • u) y) =
      g.toNordenStructure.J y
        (g.reMetric.leviCivitaConnection (frameField (M := M) x₀ v) y
          (frameField (M := M) x₀ u y)) := by
  let cov := g.reMetric.leviCivitaConnection
  let X := frameField (M := M) x₀ u
  let JX := frameField (M := M) x₀ (Complex.I • u)
  let Y := frameField (M := M) x₀ v
  have hX := mdifferentiableAt_frameField (M := M) x₀ hy u
  have hJX := mdifferentiableAt_frameField (M := M) x₀ hy (Complex.I • u)
  have hY := mdifferentiableAt_frameField (M := M) x₀ hy v
  have htor1 : cov Y y (JX y) - cov JX y (Y y) = mlieBracket 𝓘(ℝ, E) JX Y y :=
    (cov.torsion_eq_zero_iff.1 g.reMetric.isLeviCivitaConnection_leviCivitaConnection.torsion)
      hJX hY
  have htor2 : cov Y y (X y) - cov X y (Y y) = mlieBracket 𝓘(ℝ, E) X Y y :=
    (cov.torsion_eq_zero_iff.1 g.reMetric.isLeviCivitaConnection_leviCivitaConnection.torsion)
      hX hY
  rw [mlieBracket_frameField x₀ hy (Complex.I • u) v] at htor1
  rw [mlieBracket_frameField x₀ hy u v] at htor2
  have h1 : cov Y y (JX y) = cov JX y (Y y) := sub_eq_zero.1 htor1
  have h2 : cov Y y (X y) = cov X y (Y y) := sub_eq_zero.1 htor2
  have hJX_ev : (fun z ↦ g.toNordenStructure.J z (X z)) =ᶠ[𝓝 y] JX := by
    filter_upwards [(chartAt E x₀).open_source.mem_nhds hy] with z hz
    exact (g.frameField_apply_I_eq x₀ hz u).symm
  have hJ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E z (g.toNordenStructure.J z (X z))) y :=
    g.toNordenStructure.toAlmostComplex.mdifferentiableAt_apply hX
  have hcongr : cov (fun z ↦ g.toNordenStructure.J z (X z)) y (Y y) = cov JX y (Y y) := by
    have hc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hJ_diff hJX
      Filter.univ_mem hJX_ev
    exact congrArg (· (Y y)) hc
  rw [h1, ← hcongr, g.reMetric_leviCivitaConnection_apply_J hX (Y y), h2]

end FiniteDim

end CurvatureHelpers

section ComplexCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- The `(1, 3)` curvature tensor of `g` is `ℂ`-linear in its third slot. -/
theorem curvatureTensor_apply_I_third (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x u v (Complex.I • w) :
        TangentSpace 𝓘(ℂ, E) x) =
      Complex.I • (show TangentSpace 𝓘(ℂ, E) x from
        g.toNordenStructure.cov.curvatureTensor x u v w) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  have h := g.toNordenStructure_isW0.curvatureTensor_apply_J x uR vR wR
  rw [g.toNordenStructure_J_apply x wR,
    g.toNordenStructure_J_apply x (g.toNordenStructure.cov.curvatureTensor x uR vR wR)] at h
  exact h

/-- The `(1, 3)` curvature tensor of `g` is `ℂ`-linear in its first slot. -/
theorem curvatureTensor_apply_I_first (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x (Complex.I • u) v w :
        TangentSpace 𝓘(ℂ, E) x) =
      Complex.I • (show TangentSpace 𝓘(ℂ, E) x from
        g.toNordenStructure.cov.curvatureTensor x u v w) := by
  let cov := g.toNordenStructure.cov
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let lhsR : TangentSpace 𝓘(ℝ, E) x :=
    cov.curvatureTensor x (g.toNordenStructure.J x uR) vR wR
  let rhsR : TangentSpace 𝓘(ℝ, E) x :=
    g.toNordenStructure.J x (cov.curvatureTensor x uR vR wR)
  have htarget : lhsR = rhsR := by
    rw [← sub_eq_zero]
    apply (g.reMetric.nondegenerate x).1
    intro z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    have hx : x ∈ (chartAt E x).source := mem_chart_source E x
    let uE : E := uR
    let vE : E := vR
    let wE : E := wR
    let zE : E := z
    let X := frameField (M := M) x uE
    let JX := frameField (M := M) x (Complex.I • uE)
    let Y := frameField (M := M) x vE
    let Z := frameField (M := M) x wE
    let T := frameField (M := M) x zE
    let JT := frameField (M := M) x (Complex.I • zE)
    have hX_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y ↦ TotalSpace.mk' E y (X y)) (chartAt E x).source :=
      contMDiffOn_frameField x uE
    have hJX_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y ↦ TotalSpace.mk' E y (JX y)) (chartAt E x).source :=
      contMDiffOn_frameField x (Complex.I • uE)
    have hY_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y ↦ TotalSpace.mk' E y (Y y)) (chartAt E x).source :=
      contMDiffOn_frameField x vE
    have hZ_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y ↦ TotalSpace.mk' E y (Z y)) (chartAt E x).source :=
      contMDiffOn_frameField x wE
    have hT := mdifferentiableAt_frameField x hx zE
    have hJT := mdifferentiableAt_frameField x hx (Complex.I • zE)
    have hR1 := cov.curvatureTensor_apply_of_contMDiffOn x (chartAt E x).open_source hx
      hJX_on hY_on hZ_on
    have hR2 := cov.curvatureTensor_apply_of_contMDiffOn x (chartAt E x).open_source hx
      hX_on hY_on hZ_on
    simp only [X, JX, Y, Z, frameField_self] at hR1 hR2
    dsimp only [lhsR, rhsR]
    rw [g.toNordenStructure_J_apply x uR]
    change g.reMetric x (cov.curvatureTensor x (Complex.I • uE) vR wR) z =
      g.reMetric x (g.toNordenStructure.J x (cov.curvatureTensor x uR vR wR)) z
    rw [← toNordenStructure_metric g, g.toNordenStructure.metric_J_apply,
      toNordenStructure_metric g, hR1, hR2, curvatureOperator_apply,
      curvatureOperator_apply, mlieBracket_frameField x hx (Complex.I • uE) vE,
      mlieBracket_frameField x hx uE vE, map_zero, sub_zero, sub_zero]
    rw [map_sub, sub_apply, map_sub, sub_apply]
    have hcovZY_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ TotalSpace.mk' E y (cov Z y (Y y))) x := by
      have hcd := (cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞)
        (chartAt E x).open_source).contMDiff (σ := Z) (hZ_on.of_le (by simp))
      have hcont : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y ↦ TotalSpace.mk' E y (cov Z y (Y y))) (chartAt E x).source :=
        hcd.clm_bundle_apply hY_on
      exact ((hcont x hx).contMDiffAt ((chartAt E x).open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)
    have hcovZX_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ TotalSpace.mk' E y (cov Z y (X y))) x := by
      have hcd := (cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞)
        (chartAt E x).open_source).contMDiff (σ := Z) (hZ_on.of_le (by simp))
      have hcont : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y ↦ TotalSpace.mk' E y (cov Z y (X y))) (chartAt E x).source :=
        hcd.clm_bundle_apply hX_on
      exact ((hcont x hx).contMDiffAt ((chartAt E x).open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)
    have hcovZJX_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ TotalSpace.mk' E y (cov Z y (JX y))) x := by
      have hcd := (cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞)
        (chartAt E x).open_source).contMDiff (σ := Z) (hZ_on.of_le (by simp))
      have hcont : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y ↦ TotalSpace.mk' E y (cov Z y (JX y))) (chartAt E x).source :=
        hcd.clm_bundle_apply hJX_on
      exact ((hcont x hx).contMDiffAt ((chartAt E x).open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)
    have hm1 :=
      g.reMetric.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        hcovZY_diff hT ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x)
    have hm2 :=
      g.reMetric.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        hcovZY_diff hJT uR
    simp only [frameField_self] at hm1 hm2
    have hcov_eq : cov = g.reMetric.leviCivitaConnection := by
      dsimp only [cov]
      rw [NordenStructure.cov_def, toNordenStructure_metric]
    have hP_hol : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
        (fun y ↦ (g y : E →L[ℂ] E →L[ℂ] ℂ)
          (g.reMetric.leviCivitaConnection Z y (Y y)) (T y)) x :=
      g.complexPairing_cov_frame_mdiffAt x vE wE zE
    let covTu : E := cov T x uR
    have hT_I : (cov T x ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x) : E) =
        Complex.I • covTu := by
      have h := g.cov_frame_apply_frame_I x hx uE zE
      have hx1 : frameField (M := M) x (Complex.I • uE) x =
          ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x) :=
        frameField_self x (Complex.I • uE)
      have hx2 : frameField (M := M) x uE x = uR := frameField_self x uE
      rw [hx1, hx2, ← hcov_eq] at h
      have hJ : g.toNordenStructure.J x covTu = Complex.I • covTu :=
        g.toNordenStructure_J_apply x covTu
      exact congrArg (fun v : TangentSpace 𝓘(ℝ, E) x ↦ (v : E)) (h.trans hJ)
    let covJTu : E := cov JT x uR
    have hJT_u : covJTu = Complex.I • covTu := by
      have hJT_ev : (fun y ↦ g.toNordenStructure.J y (T y)) =ᶠ[𝓝 x] JT := by
        filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
        exact (g.frameField_apply_I_eq x hy zE).symm
      have hJ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
          (fun y ↦ TotalSpace.mk' E y (g.toNordenStructure.J y (T y))) x :=
        g.toNordenStructure.toAlmostComplex.mdifferentiableAt_apply hT
      have hc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hJ_diff hJT
        Filter.univ_mem hJT_ev
      have h1 : cov JT x uR = cov (fun y ↦ g.toNordenStructure.J y (T y)) x uR :=
        congrArg (· uR) hc.symm
      have h2 : cov (fun y ↦ g.toNordenStructure.J y (T y)) x uR =
          g.toNordenStructure.J x covTu := by
        dsimp only [covTu]
        rw [hcov_eq]
        exact g.reMetric_leviCivitaConnection_apply_J hT uR
      have hJ : g.toNordenStructure.J x covTu = Complex.I • covTu :=
        g.toNordenStructure_J_apply x covTu
      exact congrArg (fun v : TangentSpace 𝓘(ℝ, E) x ↦ (v : E)) ((h1.trans h2).trans hJ)
    have hCR_term1 :
        mvfderiv 𝓘(ℝ, E) (fun y ↦ g.reMetric y (cov Z y (Y y)) (T y)) x
            ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x) =
          mvfderiv 𝓘(ℝ, E) (fun y ↦ g.reMetric y (cov Z y (Y y)) (JT y)) x uR := by
      have h_ev : (fun y ↦ g.reMetric y (cov Z y (Y y)) (JT y)) =ᶠ[𝓝 x]
          fun y ↦ (Complex.I * (g y : E →L[ℂ] E →L[ℂ] ℂ)
            (g.reMetric.leviCivitaConnection Z y (Y y)) (T y)).re := by
        filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
        let tzE : E := T y
        let jtE : E := JT y
        have hlin : jtE = Complex.I • tzE := by
          have h := g.frameField_apply_I_eq x hy zE
          have hJ : g.toNordenStructure.J y tzE = Complex.I • tzE :=
            g.toNordenStructure_J_apply y tzE
          exact congrArg (fun v : TangentSpace 𝓘(ℝ, E) y ↦ (v : E)) (h.trans hJ)
        let czyC : TangentSpace 𝓘(ℂ, E) y := cov Z y (Y y)
        let jtC : TangentSpace 𝓘(ℂ, E) y := jtE
        let tzC : TangentSpace 𝓘(ℂ, E) y := tzE
        rw [g.reMetric_apply y (cov Z y (Y y)) (JT y), ← hcov_eq]
        change (g y czyC jtC).re = _
        rw [show jtC = Complex.I • tzC from hlin]
        exact congrArg Complex.re (g.apply_I_right y czyC tzC)
      rw [Filter.EventuallyEq.mvfderiv_eq h_ev]
      have hre_ev : (fun y ↦ g.reMetric y (cov Z y (Y y)) (T y)) =
          fun y ↦ ((g y : E →L[ℂ] E →L[ℂ] ℂ)
            (g.reMetric.leviCivitaConnection Z y (Y y)) (T y)).re := by
        ext y
        rw [g.reMetric_apply, ← hcov_eq]
      rw [hre_ev, mvfderiv_re_apply_I_of_mdiff_complex hP_hol uE]
      have hP_I : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ)
          (fun y ↦ Complex.I * (g y : E →L[ℂ] E →L[ℂ] ℂ)
            (g.reMetric.leviCivitaConnection Z y (Y y)) (T y)) x :=
        hP_hol.const_smul Complex.I
      rw [mvfderiv_re_of_mdiff_complex hP_I uE,
        show mvfderiv 𝓘(ℂ, E)
            (fun y ↦ Complex.I * (g y : E →L[ℂ] E →L[ℂ] ℂ)
              (g.reMetric.leviCivitaConnection Z y (Y y)) (T y)) x =
          Complex.I • mvfderiv 𝓘(ℂ, E)
            (fun y ↦ (g y : E →L[ℂ] E →L[ℂ] ℂ)
              (g.reMetric.leviCivitaConnection Z y (Y y)) (T y)) x from
          TauCeti.mvfderiv_const_smul_field _ x Complex.I,
        smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    have hterm1 : g.reMetric x (cov (fun y ↦ cov Z y (Y y)) x (Complex.I • uE)) z =
        g.reMetric x (cov (fun y ↦ cov Z y (Y y)) x uR) (g.toNordenStructure.J x z) := by
      rw [g.toNordenStructure_J_apply x z]
      change g.reMetric x (cov (fun y ↦ cov Z y (Y y)) x
          ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x)) zE =
        g.reMetric x (cov (fun y ↦ cov Z y (Y y)) x uR)
          ((Complex.I • zE : E) : TangentSpace 𝓘(ℝ, E) x)
      rw [← hcov_eq] at hm1 hm2
      dsimp only [T, JT] at hm1 hm2 hCR_term1
      have hlast : g.reMetric x (cov Z x (Y x)) (cov (frameField x zE) x
            ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x)) =
          g.reMetric x (cov Z x (Y x)) (cov (frameField x (Complex.I • zE)) x uR) := by
        have hEq : (cov (frameField x zE) x ((Complex.I • uE : E) : TangentSpace 𝓘(ℝ, E) x) : E) =
            (cov (frameField x (Complex.I • zE)) x uR : E) := by
          change (cov T x (Complex.I • uE) : E) = covJTu
          rw [hT_I, hJT_u]
        exact congrArg (g.reMetric x (cov Z x (Y x))) hEq
      linarith [hm1, hm2, hCR_term1, hlast]
    have hZJX_ev : (fun y ↦ cov Z y (JX y)) =ᶠ[𝓝 x]
        fun y ↦ g.toNordenStructure.J y (cov Z y (X y)) := by
      filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
      rw [hcov_eq]
      exact g.cov_frame_apply_frame_I x hy uE wE
    have hJZ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ TotalSpace.mk' E y (g.toNordenStructure.J y (cov Z y (X y)))) x :=
      g.toNordenStructure.toAlmostComplex.mdifferentiableAt_apply hcovZX_diff
    have hcongr2 : cov (fun y ↦ cov Z y (JX y)) x vR =
        cov (fun y ↦ g.toNordenStructure.J y (cov Z y (X y))) x vR :=
      congrArg (· vR) (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hcovZJX_diff hJZ_diff Filter.univ_mem hZJX_ev)
    have hterm2 : g.reMetric x (cov (fun y ↦ cov Z y (JX y)) x vR) z =
        g.reMetric x (cov (fun y ↦ cov Z y (X y)) x vR) (g.toNordenStructure.J x z) := by
      have hcovZX_diff' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
          (fun y ↦ TotalSpace.mk' E y (g.reMetric.leviCivitaConnection Z y (X y))) x := by
        rwa [← hcov_eq]
      rw [hcongr2, hcov_eq, g.reMetric_leviCivitaConnection_apply_J hcovZX_diff' vR,
        ← toNordenStructure_metric g, g.toNordenStructure.metric_J_apply]
    simp only [frameField_self]
    dsimp only [X, JX, Y, Z] at hterm1 hterm2
    rw [hterm1, hterm2]
  dsimp only [lhsR, rhsR] at htarget
  rw [g.toNordenStructure_J_apply x uR,
    g.toNordenStructure_J_apply x (cov.curvatureTensor x uR vR wR)] at htarget
  exact htarget

/-- The `(1, 3)` curvature tensor of `g` is `ℂ`-linear in its second slot. -/
theorem curvatureTensor_apply_I_second (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x u (Complex.I • v) w :
        TangentSpace 𝓘(ℂ, E) x) =
      Complex.I • (show TangentSpace 𝓘(ℂ, E) x from
        g.toNordenStructure.cov.curvatureTensor x u v w) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let IvR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • v : TangentSpace 𝓘(ℂ, E) x)
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  have h1 : g.toNordenStructure.cov.curvatureTensor x uR IvR wR =
      -g.toNordenStructure.cov.curvatureTensor x IvR uR wR := by
    have ha := congrArg (· wR) (g.toNordenStructure.cov.curvatureTensor_antisymm x uR IvR)
    simpa [LinearMap.neg_apply] using ha
  have h2 : g.toNordenStructure.cov.curvatureTensor x uR vR wR =
      -g.toNordenStructure.cov.curvatureTensor x vR uR wR := by
    have ha := congrArg (· wR) (g.toNordenStructure.cov.curvatureTensor_antisymm x uR vR)
    simpa [LinearMap.neg_apply] using ha
  let r₁ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR wR
  let r₂ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x vR uR wR
  let rL : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR IvR wR
  let rL' : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x IvR uR wR
  have hrL : rL = -rL' := h1
  have hr₁ : r₁ = -r₂ := h2
  have h3 : rL' = Complex.I • r₂ := g.curvatureTensor_apply_I_first x v u w
  change rL = Complex.I • r₁
  rw [hrL, hr₁, h3, smul_neg]

private theorem curvatureTensor_smul_first (g : HolomorphicRiemannianMetric E M) (x : M)
    (c : ℂ) (u v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x (c • u) v w :
        TangentSpace 𝓘(ℂ, E) x) =
      c • (show TangentSpace 𝓘(ℂ, E) x from
        g.toNordenStructure.cov.curvatureTensor x u v w) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let cuR : TangentSpace 𝓘(ℝ, E) x := (c • u : TangentSpace 𝓘(ℂ, E) x)
  let IuR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • u : TangentSpace 𝓘(ℂ, E) x)
  have hc : c = (c.re : ℂ) + c.im * Complex.I := by
    simpa [mul_comm] using (Complex.re_add_im c).symm
  have hsplit : cuR = c.re • uR + c.im • IuR := by
    change c • (u : TangentSpace 𝓘(ℂ, E) x) =
      c.re • (u : TangentSpace 𝓘(ℂ, E) x) + c.im • (Complex.I • (u : TangentSpace 𝓘(ℂ, E) x))
    conv_lhs => rw [hc, add_smul, mul_smul]
    simp only [Complex.coe_smul]
  let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR wR
  let rI : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x IuR vR wR
  change (g.toNordenStructure.cov.curvatureTensor x cuR vR wR : TangentSpace 𝓘(ℂ, E) x) =
    c • r
  rw [hsplit, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  have hI : rI = Complex.I • r := g.curvatureTensor_apply_I_first x u v w
  change c.re • r + c.im • rI = c • r
  rw [hI]
  conv_rhs => rw [hc, add_smul, mul_smul]
  simp only [Complex.coe_smul]

private theorem curvatureTensor_smul_second (g : HolomorphicRiemannianMetric E M) (x : M)
    (c : ℂ) (u v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x u (c • v) w :
        TangentSpace 𝓘(ℂ, E) x) =
      c • (show TangentSpace 𝓘(ℂ, E) x from
        g.toNordenStructure.cov.curvatureTensor x u v w) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let cvR : TangentSpace 𝓘(ℝ, E) x := (c • v : TangentSpace 𝓘(ℂ, E) x)
  let IvR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • v : TangentSpace 𝓘(ℂ, E) x)
  have hc : c = (c.re : ℂ) + c.im * Complex.I := by
    simpa [mul_comm] using (Complex.re_add_im c).symm
  have hsplit : cvR = c.re • vR + c.im • IvR := by
    change c • (v : TangentSpace 𝓘(ℂ, E) x) =
      c.re • (v : TangentSpace 𝓘(ℂ, E) x) + c.im • (Complex.I • (v : TangentSpace 𝓘(ℂ, E) x))
    conv_lhs => rw [hc, add_smul, mul_smul]
    simp only [Complex.coe_smul]
  let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR wR
  let rI : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR IvR wR
  change (g.toNordenStructure.cov.curvatureTensor x uR cvR wR : TangentSpace 𝓘(ℂ, E) x) =
    c • r
  rw [hsplit, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply]
  have hI : rI = Complex.I • r := g.curvatureTensor_apply_I_second x u v w
  change c.re • r + c.im • rI = c • r
  rw [hI]
  conv_rhs => rw [hc, add_smul, mul_smul]
  simp only [Complex.coe_smul]

private theorem curvatureTensor_smul_third (g : HolomorphicRiemannianMetric E M) (x : M)
    (c : ℂ) (u v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x u v (c • w) :
        TangentSpace 𝓘(ℂ, E) x) =
      c • (show TangentSpace 𝓘(ℂ, E) x from
        g.toNordenStructure.cov.curvatureTensor x u v w) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let cwR : TangentSpace 𝓘(ℝ, E) x := (c • w : TangentSpace 𝓘(ℂ, E) x)
  let IwR : TangentSpace 𝓘(ℝ, E) x := (Complex.I • w : TangentSpace 𝓘(ℂ, E) x)
  have hc : c = (c.re : ℂ) + c.im * Complex.I := by
    simpa [mul_comm] using (Complex.re_add_im c).symm
  have hsplit : cwR = c.re • wR + c.im • IwR := by
    change c • (w : TangentSpace 𝓘(ℂ, E) x) =
      c.re • (w : TangentSpace 𝓘(ℂ, E) x) + c.im • (Complex.I • (w : TangentSpace 𝓘(ℂ, E) x))
    conv_lhs => rw [hc, add_smul, mul_smul]
    simp only [Complex.coe_smul]
  let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR wR
  let rI : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR IwR
  change (g.toNordenStructure.cov.curvatureTensor x uR vR cwR : TangentSpace 𝓘(ℂ, E) x) =
    c • r
  rw [hsplit, map_add, map_smul, map_smul]
  have hI : rI = Complex.I • r := g.curvatureTensor_apply_I_third x u v w
  change c.re • r + c.im • rI = c • r
  rw [hI]
  conv_rhs => rw [hc, add_smul, mul_smul]
  simp only [Complex.coe_smul]

private theorem curvatureTensor_add_first (g : HolomorphicRiemannianMetric E M) (x : M)
    (u₁ u₂ v w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x (u₁ + u₂) v w : TangentSpace 𝓘(ℂ, E) x) =
      (g.toNordenStructure.cov.curvatureTensor x u₁ v w : TangentSpace 𝓘(ℂ, E) x) +
        (g.toNordenStructure.cov.curvatureTensor x u₂ v w : TangentSpace 𝓘(ℂ, E) x) := by
  let u₁R : TangentSpace 𝓘(ℝ, E) x := u₁
  let u₂R : TangentSpace 𝓘(ℝ, E) x := u₂
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  exact congrArg (· vR wR) ((g.toNordenStructure.cov.curvatureTensor x).map_add u₁R u₂R)

private theorem curvatureTensor_add_second (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v₁ v₂ w : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x u (v₁ + v₂) w : TangentSpace 𝓘(ℂ, E) x) =
      (g.toNordenStructure.cov.curvatureTensor x u v₁ w : TangentSpace 𝓘(ℂ, E) x) +
        (g.toNordenStructure.cov.curvatureTensor x u v₂ w : TangentSpace 𝓘(ℂ, E) x) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let v₁R : TangentSpace 𝓘(ℝ, E) x := v₁
  let v₂R : TangentSpace 𝓘(ℝ, E) x := v₂
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  exact congrArg (· wR) ((g.toNordenStructure.cov.curvatureTensor x uR).map_add v₁R v₂R)

private theorem curvatureTensor_add_third (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w₁ w₂ : TangentSpace 𝓘(ℂ, E) x) :
    (g.toNordenStructure.cov.curvatureTensor x u v (w₁ + w₂) : TangentSpace 𝓘(ℂ, E) x) =
      (g.toNordenStructure.cov.curvatureTensor x u v w₁ : TangentSpace 𝓘(ℂ, E) x) +
        (g.toNordenStructure.cov.curvatureTensor x u v w₂ : TangentSpace 𝓘(ℂ, E) x) := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let w₁R : TangentSpace 𝓘(ℝ, E) x := w₁
  let w₂R : TangentSpace 𝓘(ℝ, E) x := w₂
  exact (g.toNordenStructure.cov.curvatureTensor x uR vR).map_add w₁R w₂R

/-- The complex `(0, 4)` Riemann curvature tensor
`R(u, v, w, z) = -g(R(u, v)w, z)` of a holomorphic Riemannian metric, `ℂ`-multilinear in all
four tangent-vector arguments. -/
def complexCurvature₀₄ (g : HolomorphicRiemannianMetric E M) (x : M) :
    TangentSpace 𝓘(ℂ, E) x →ₗ[ℂ] TangentSpace 𝓘(ℂ, E) x →ₗ[ℂ]
      TangentSpace 𝓘(ℂ, E) x →ₗ[ℂ] TangentSpace 𝓘(ℂ, E) x →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun u v ↦
      LinearMap.mk₂ ℂ
        (fun w z ↦ -g x (g.toNordenStructure.cov.curvatureTensor x u v w) z)
        (fun w₁ w₂ z ↦ by
          let r₁ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w₁
          let r₂ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w₂
          have ha := g.curvatureTensor_add_third x u v w₁ w₂
          change (g.toNordenStructure.cov.curvatureTensor x u v (w₁ + w₂) :
            TangentSpace 𝓘(ℂ, E) x) = r₁ + r₂ at ha
          change -g x (g.toNordenStructure.cov.curvatureTensor x u v (w₁ + w₂) :
            TangentSpace 𝓘(ℂ, E) x) z = -g x r₁ z + -g x r₂ z
          rw [ha, map_add, add_apply]
          ring)
        (fun c w z ↦ by
          let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w
          have hs := g.curvatureTensor_smul_third x c u v w
          change (g.toNordenStructure.cov.curvatureTensor x u v (c • w) :
            TangentSpace 𝓘(ℂ, E) x) = c • r at hs
          change -g x (g.toNordenStructure.cov.curvatureTensor x u v (c • w) :
            TangentSpace 𝓘(ℂ, E) x) z = c • (-g x r z)
          rw [hs, g.apply_smul_left, smul_eq_mul]
          ring)
        (fun w z₁ z₂ ↦ by
          let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w
          change -g x r (z₁ + z₂) = -g x r z₁ + -g x r z₂
          rw [map_add]
          ring)
        (fun c w z ↦ by
          let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w
          change -g x r (c • z) = c • (-g x r z)
          rw [g.apply_smul_right, smul_eq_mul]
          ring))
    (fun u₁ u₂ v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
      let r₁ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u₁ v w
      let r₂ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u₂ v w
      have ha := g.curvatureTensor_add_first x u₁ u₂ v w
      change (g.toNordenStructure.cov.curvatureTensor x (u₁ + u₂) v w :
        TangentSpace 𝓘(ℂ, E) x) = r₁ + r₂ at ha
      change -g x (g.toNordenStructure.cov.curvatureTensor x (u₁ + u₂) v w :
        TangentSpace 𝓘(ℂ, E) x) z = -g x r₁ z + -g x r₂ z
      rw [ha, map_add, add_apply]
      ring)
    (fun c u v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul]
      let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w
      have hs := g.curvatureTensor_smul_first x c u v w
      change (g.toNordenStructure.cov.curvatureTensor x (c • u) v w :
        TangentSpace 𝓘(ℂ, E) x) = c • r at hs
      change -g x (g.toNordenStructure.cov.curvatureTensor x (c • u) v w :
        TangentSpace 𝓘(ℂ, E) x) z = c * (-g x r z)
      rw [hs, g.apply_smul_left]
      ring)
    (fun u v₁ v₂ ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply]
      let r₁ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v₁ w
      let r₂ : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v₂ w
      have ha := g.curvatureTensor_add_second x u v₁ v₂ w
      change (g.toNordenStructure.cov.curvatureTensor x u (v₁ + v₂) w :
        TangentSpace 𝓘(ℂ, E) x) = r₁ + r₂ at ha
      change -g x (g.toNordenStructure.cov.curvatureTensor x u (v₁ + v₂) w :
        TangentSpace 𝓘(ℂ, E) x) z = -g x r₁ z + -g x r₂ z
      rw [ha, map_add, add_apply]
      ring)
    (fun c u v ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul]
      let r : TangentSpace 𝓘(ℂ, E) x := g.toNordenStructure.cov.curvatureTensor x u v w
      have hs := g.curvatureTensor_smul_second x c u v w
      change (g.toNordenStructure.cov.curvatureTensor x u (c • v) w :
        TangentSpace 𝓘(ℂ, E) x) = c • r at hs
      change -g x (g.toNordenStructure.cov.curvatureTensor x u (c • v) w :
        TangentSpace 𝓘(ℂ, E) x) z = c * (-g x r z)
      rw [hs, g.apply_smul_left]
      ring)

theorem complexCurvature₀₄_def (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w z : TangentSpace 𝓘(ℂ, E) x) :
    g.complexCurvature₀₄ x u v w z =
      -g x (g.toNordenStructure.cov.curvatureTensor x u v w) z := by
  rfl

@[simp]
theorem complexCurvature₀₄_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w z : TangentSpace 𝓘(ℂ, E) x) :
    g.complexCurvature₀₄ x u v w z =
      -g x (g.toNordenStructure.cov.curvatureTensor x u v w) z := by
  rfl

theorem complexCurvature₀₄_antisymm_first (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w z : TangentSpace 𝓘(ℂ, E) x) :
    g.complexCurvature₀₄ x u v w z = -g.complexCurvature₀₄ x v u w z := by
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let r₂R : TangentSpace 𝓘(ℝ, E) x := g.toNordenStructure.cov.curvatureTensor x vR uR wR
  let r₂ : TangentSpace 𝓘(ℂ, E) x := r₂R
  have haR : g.toNordenStructure.cov.curvatureTensor x uR vR wR = -r₂R := by
    have h := congrArg (· wR) (g.toNordenStructure.cov.curvatureTensor_antisymm x uR vR)
    simpa [LinearMap.neg_apply] using h
  have ha : (g.toNordenStructure.cov.curvatureTensor x uR vR wR :
      TangentSpace 𝓘(ℂ, E) x) = -r₂ := haR
  rw [complexCurvature₀₄_apply, complexCurvature₀₄_apply]
  change -g x (g.toNordenStructure.cov.curvatureTensor x uR vR wR : TangentSpace 𝓘(ℂ, E) x) z =
    -(-g x r₂ z)
  rw [ha, map_neg, neg_apply, neg_neg]

theorem complexCurvature₀₄_antisymm_last (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w z : TangentSpace 𝓘(ℂ, E) x) :
    g.complexCurvature₀₄ x u v w z = -g.complexCurvature₀₄ x u v z w := by
  have hlc : g.reMetric.IsLeviCivitaConnection g.toNordenStructure.cov := by
    rw [NordenStructure.cov_def, toNordenStructure_metric]
    exact g.reMetric.isLeviCivitaConnection_leviCivitaConnection
  have hlc_im : g.imMetric.IsLeviCivitaConnection g.toNordenStructure.cov := by
    rw [NordenStructure.cov_def, toNordenStructure_metric]
    exact g.isLeviCivitaConnection_imMetric
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let zR : TangentSpace 𝓘(ℝ, E) x := z
  have hre := hlc.apply_curvatureTensor_eq_neg x uR vR wR zR
  have him := hlc_im.apply_curvatureTensor_eq_neg x uR vR wR zR
  let r₁ : TangentSpace 𝓘(ℝ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR wR
  let r₂ : TangentSpace 𝓘(ℝ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR zR
  let r₁C : TangentSpace 𝓘(ℂ, E) x := r₁
  let r₂C : TangentSpace 𝓘(ℂ, E) x := r₂
  rw [complexCurvature₀₄_apply, complexCurvature₀₄_apply]
  change -g x r₁C z = -(-g x r₂C w)
  apply Complex.ext
  · simp only [Complex.neg_re, neg_neg]
    rw [← g.reMetric_apply x r₁ zR, ← g.reMetric_apply x r₂ wR, hre, g.reMetric.apply_comm]
    ring
  · simp only [Complex.neg_im, neg_neg]
    rw [← g.imMetric_apply x r₁ zR, ← g.imMetric_apply x r₂ wR, him, g.imMetric.apply_comm]
    ring

theorem complexCurvature₀₄_swap_pairs (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v w z : TangentSpace 𝓘(ℂ, E) x) :
    g.complexCurvature₀₄ x u v w z = g.complexCurvature₀₄ x w z u v := by
  have hlc : g.reMetric.IsLeviCivitaConnection g.toNordenStructure.cov := by
    rw [NordenStructure.cov_def, toNordenStructure_metric]
    exact g.reMetric.isLeviCivitaConnection_leviCivitaConnection
  have hlc_im : g.imMetric.IsLeviCivitaConnection g.toNordenStructure.cov := by
    rw [NordenStructure.cov_def, toNordenStructure_metric]
    exact g.isLeviCivitaConnection_imMetric
  let uR : TangentSpace 𝓘(ℝ, E) x := u
  let vR : TangentSpace 𝓘(ℝ, E) x := v
  let wR : TangentSpace 𝓘(ℝ, E) x := w
  let zR : TangentSpace 𝓘(ℝ, E) x := z
  have hre := hlc.apply_curvatureTensor_swap_pairs x uR vR wR zR
  have him := hlc_im.apply_curvatureTensor_swap_pairs x uR vR wR zR
  let r₁ : TangentSpace 𝓘(ℝ, E) x := g.toNordenStructure.cov.curvatureTensor x uR vR wR
  let r₂ : TangentSpace 𝓘(ℝ, E) x := g.toNordenStructure.cov.curvatureTensor x wR zR uR
  let r₁C : TangentSpace 𝓘(ℂ, E) x := r₁
  let r₂C : TangentSpace 𝓘(ℂ, E) x := r₂
  rw [complexCurvature₀₄_apply, complexCurvature₀₄_apply]
  change -g x r₁C z = -g x r₂C v
  apply Complex.ext
  · simp only [Complex.neg_re]
    rw [← g.reMetric_apply x r₁ zR, ← g.reMetric_apply x r₂ vR, hre]
  · simp only [Complex.neg_im]
    rw [← g.imMetric_apply x r₁ zR, ← g.imMetric_apply x r₂ vR, him]

theorem complexCurvature₀₄_self_eval (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.complexCurvature₀₄ x u v u v =
      g x (g.toNordenStructure.cov.curvatureTensor x u v v) u := by
  rw [g.complexCurvature₀₄_antisymm_last x u v u v, complexCurvature₀₄_apply, neg_neg]

end ComplexCurvature

section SectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Complex discriminant `g(u, u) * g(v, v) - g(u, v)^2` of the pair `(u, v)`. -/
@[expose] def complexPlaneDisc (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) : ℂ :=
  g x u u * g x v v - (g x u v) ^ 2

theorem complexPlaneDisc_def (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.complexPlaneDisc x u v = g x u u * g x v v - (g x u v) ^ 2 :=
  rfl

@[simp]
theorem complexPlaneDisc_apply (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.complexPlaneDisc x u v = g x u u * g x v v - (g x u v) ^ 2 :=
  rfl

/-- A pair `(u, v)` spans a nondegenerate complex `2`-plane if its complex discriminant is
nonzero. -/
@[expose] def IsComplexNonDegeneratePlane (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) : Prop :=
  g.complexPlaneDisc x u v ≠ 0

theorem isComplexNonDegeneratePlane_def (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.IsComplexNonDegeneratePlane x u v ↔ g.complexPlaneDisc x u v ≠ 0 :=
  Iff.rfl

@[simp]
theorem isComplexNonDegeneratePlane_iff (g : HolomorphicRiemannianMetric E M) (x : M)
    (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.IsComplexNonDegeneratePlane x u v ↔ g x u u * g x v v - (g x u v) ^ 2 ≠ 0 :=
  Iff.rfl

/-- Complex sectional curvature `K_g(u, v) = R(u, v, u, v) / (g(u, u) g(v, v) - g(u, v)^2)`
(totalized to `0` on degenerate planes via division by zero). -/
def complexSectionalCurvature [FiniteDimensional ℂ E] [T2Space M]
    (g : HolomorphicRiemannianMetric E M) (x : M) (u v : TangentSpace 𝓘(ℂ, E) x) : ℂ :=
  g.complexCurvature₀₄ x u v u v / g.complexPlaneDisc x u v

theorem complexSectionalCurvature_def [FiniteDimensional ℂ E] [T2Space M]
    (g : HolomorphicRiemannianMetric E M) (x : M) (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.complexSectionalCurvature x u v =
      g.complexCurvature₀₄ x u v u v / g.complexPlaneDisc x u v := by
  rfl

theorem complexSectionalCurvature_apply [FiniteDimensional ℂ E] [T2Space M]
    (g : HolomorphicRiemannianMetric E M) (x : M) (u v : TangentSpace 𝓘(ℂ, E) x) :
    g.complexSectionalCurvature x u v =
      g x (g.toNordenStructure.cov.curvatureTensor x u v v) u /
        (g x u u * g x v v - (g x u v) ^ 2) := by
  rw [complexSectionalCurvature_def, g.complexCurvature₀₄_self_eval, complexPlaneDisc_apply]

/-- A holomorphic Riemannian metric has constant complex sectional curvature `k : ℂ` if
`K_g(u, v) = k` on all nondegenerate complex `2`-planes. -/
def IsConstantSectionalCurvature [FiniteDimensional ℂ E] [T2Space M]
    (g : HolomorphicRiemannianMetric E M) (k : ℂ) : Prop :=
  ∀ (x : M) (u v : TangentSpace 𝓘(ℂ, E) x),
    g.IsComplexNonDegeneratePlane x u v → g.complexSectionalCurvature x u v = k

theorem isConstantSectionalCurvature_def [FiniteDimensional ℂ E] [T2Space M]
    (g : HolomorphicRiemannianMetric E M) (k : ℂ) :
    g.IsConstantSectionalCurvature k ↔
      ∀ (x : M) (u v : TangentSpace 𝓘(ℂ, E) x),
        g.IsComplexNonDegeneratePlane x u v → g.complexSectionalCurvature x u v = k := by
  rfl

@[simp]
theorem isConstantSectionalCurvature_iff [FiniteDimensional ℂ E] [T2Space M]
    (g : HolomorphicRiemannianMetric E M) (k : ℂ) :
    g.IsConstantSectionalCurvature k ↔
      ∀ (x : M) (u v : TangentSpace 𝓘(ℂ, E) x),
        g.IsComplexNonDegeneratePlane x u v → g.complexSectionalCurvature x u v = k := by
  rfl

end SectionalCurvature

section FlatWitness

/-- A constant holomorphic Riemannian metric on a complex normed space `E` induced by a continuous
symmetric nondegenerate `ℂ`-bilinear form `B`. -/
def const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E →L[ℂ] ℂ) (hsym : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) :
    HolomorphicRiemannianMetric E E where
  toContMDiffSection :=
    { toFun := fun _ ↦ B
      contMDiff_toFun := by
        refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
          (F₁ := E) (V := TangentSpace 𝓘(ℂ, E)) (F₂ := E →L[ℂ] ℂ)
          (W := fun x : E ↦ TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ)
          (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
        ext u v
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          TangentBundle.symmL_model_space]
        let L : TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ := B u
        change ((trivializationAt (E →L[ℂ] ℂ)
            (fun y : E ↦ TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ) a).continuousLinearMapAt ℂ x L) v = _
        rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
        dsimp only
        rw [hom_trivializationAt_apply]
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
        rfl }
  symm _ := hsym
  nondegenerate _ := hnd

@[simp]
theorem const_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E →L[ℂ] ℂ) (hsym : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) (x : E) :
    const B hsym hnd x = B := by
  rfl

theorem const_curvatureTensor_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (B : E →L[ℂ] E →L[ℂ] ℂ) (hsym : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) (x : E) :
    (const B hsym hnd).toNordenStructure.cov.curvatureTensor x = 0 := by
  let g := const B hsym hnd
  let cov := g.toNordenStructure.cov
  let C (a : E) : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ a
  have hC (a : E) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y : E ↦ TotalSpace.mk' E y (C a y)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hcov_zero (a b y : E) : cov (C a) y b = 0 := by
    apply (g.reMetric.nondegenerate y).1
    intro c
    let cE : E := c
    have h2 : 2 * g.reMetric y (cov (C a) y (C b y)) (C cE y) =
        g.reMetric.koszul (C b) (C a) (C cE) y := by
      have h' := g.reMetric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
        ((hC b).mdifferentiable (by simp) y)
        ((hC a).mdifferentiable (by simp) y)
        ((hC cE).mdifferentiable (by simp) y)
      change 2 * g.reMetric y (g.toNordenStructure.cov (C a) y (C b y)) (C cE y) = _
      rwa [NordenStructure.cov_def, toNordenStructure_metric]
    have hkos : g.reMetric.koszul (C b) (C a) (C cE) y = 0 := by
      rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply]
      have hf1 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (C a z) (C cE z)) y (C b y) = 0 := by
        have hconst : (fun z : E ↦ g.reMetric z (C a z) (C cE z)) = fun _ ↦ (B a cE).re := by
          funext z
          rw [g.reMetric_apply]
          change (const B hsym hnd z a cE).re = (B a cE).re
          rw [const_apply]
          rfl
        rw [hconst, mvfderiv_const]
        simp
      have hf2 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (C cE z) (C b z)) y (C a y) = 0 := by
        have hconst : (fun z : E ↦ g.reMetric z (C cE z) (C b z)) = fun _ ↦ (B cE b).re := by
          funext z
          rw [g.reMetric_apply]
          change (const B hsym hnd z cE b).re = (B cE b).re
          rw [const_apply]
          rfl
        rw [hconst, mvfderiv_const]
        simp
      have hf3 : mvfderiv 𝓘(ℝ, E) (fun z ↦ g.reMetric z (C b z) (C a z)) y (C cE y) = 0 := by
        have hconst : (fun z : E ↦ g.reMetric z (C b z) (C a z)) = fun _ ↦ (B b a).re := by
          funext z
          rw [g.reMetric_apply]
          change (const B hsym hnd z b a).re = (B b a).re
          rw [const_apply]
          rfl
        rw [hconst, mvfderiv_const]
        simp
      have hb1 : mlieBracket 𝓘(ℝ, E) (C b) (C a) y = 0 :=
        mlieBracket_const_model_space (𝕜 := ℝ) (F := E) b a y
      have hb2 : mlieBracket 𝓘(ℝ, E) (C a) (C cE) y = 0 :=
        mlieBracket_const_model_space (𝕜 := ℝ) (F := E) a cE y
      have hb3 : mlieBracket 𝓘(ℝ, E) (C b) (C cE) y = 0 :=
        mlieBracket_const_model_space (𝕜 := ℝ) (F := E) b cE y
      rw [hf1, hf2, hf3, hb1, hb2, hb3]
      simp
    rw [hkos] at h2
    change g.reMetric y (cov (C a) y b) c = 0
    linarith
  ext u v w
  let uE : E := u
  let vE : E := v
  let wE : E := w
  change cov.curvatureTensor x (C uE x) (C vE x) (C wE x) = 0
  rw [cov.curvatureTensor_apply x (hC uE) (hC vE) (hC wE), curvatureOperator_apply,
    show (fun y : E ↦ cov (C wE) y (C vE y)) = C 0 from funext fun y ↦ hcov_zero wE vE y,
    show (fun y : E ↦ cov (C wE) y (C uE y)) = C 0 from funext fun y ↦ hcov_zero wE uE y,
    mlieBracket_const_model_space (𝕜 := ℝ) (F := E) uE vE x]
  dsimp only [C]
  rw [hcov_zero 0 uE x, hcov_zero 0 vE x, map_zero]
  simp

theorem const_isConstantSectionalCurvature_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (B : E →L[ℂ] E →L[ℂ] ℂ)
    (hsym : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    (const B hsym hnd).IsConstantSectionalCurvature 0 := by
  intro x u v _
  rw [complexSectionalCurvature_apply, const_curvatureTensor_eq_zero B hsym hnd x]
  have hz : (0 : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x) u v v = (0 : TangentSpace 𝓘(ℂ, E) x) :=
    rfl
  rw [hz, map_zero, zero_apply, zero_div]

private def flatProdTwoBilin : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun u v ↦ u.1 * v.1 + u.2 * v.2)
      (fun u₁ u₂ v ↦ by simp; ring)
      (fun c u v ↦ by simp; ring)
      (fun u v₁ v₂ ↦ by simp; ring)
      (fun c u v ↦ by simp; ring))
    2 fun u v ↦ by
      have h1 : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
      have h2 : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
      have h3 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
      have h4 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
      calc ‖u.1 * v.1 + u.2 * v.2‖ ≤ ‖u.1 * v.1‖ + ‖u.2 * v.2‖ := norm_add_le _ _
        _ = ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ := by simp
        _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul h2 h4 (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖u‖ * ‖v‖ := by ring

private theorem flatProdTwoBilin_apply (u v : ℂ × ℂ) :
    flatProdTwoBilin u v = u.1 * v.1 + u.2 * v.2 :=
  rfl

private theorem flatProdTwoBilin_isSymm : flatProdTwoBilin.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, flatProdTwoBilin_apply, mul_comm]⟩

private theorem flatProdTwoBilin_nondegenerate : flatProdTwoBilin.toBilinForm.Nondegenerate := by
  have hsep : flatProdTwoBilin.toBilinForm.SeparatingLeft := fun u hu ↦ by
    ext
    · simpa [flatProdTwoBilin_apply] using hu (1, 0)
    · simpa [flatProdTwoBilin_apply] using hu (0, 1)
  exact ⟨hsep, fun u hu ↦ hsep u fun v ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply, flatProdTwoBilin_apply, mul_comm] using
      hu v⟩

/-- Standard flat holomorphic Riemannian metric `dz₁² + dz₂²` on `ℂ × ℂ`. -/
def flatProdTwo : HolomorphicRiemannianMetric (ℂ × ℂ) (ℂ × ℂ) :=
  const flatProdTwoBilin flatProdTwoBilin_isSymm flatProdTwoBilin_nondegenerate

@[simp]
theorem flatProdTwo_apply (x u v : ℂ × ℂ) :
    flatProdTwo x u v = u.1 * v.1 + u.2 * v.2 := by
  dsimp only [flatProdTwo]
  rw [const_apply]
  rfl

/-- Non-vacuity and flatness witness on `(ℂ × ℂ, flatProdTwo)`: `((1, 0), (0, 1))` is a
nondegenerate complex `2`-plane, `flatProdTwo.toNordenStructure` is `𝒲₀`, the real and imaginary
parts share the Levi-Civita connection and have signature `(2, 2)`, and the complex sectional
curvature is identically `0`. -/
theorem flatProdTwo_witness :
    flatProdTwo.toNordenStructure.IsW0 ∧
      flatProdTwo.IsConstantSectionalCurvature 0 ∧
      flatProdTwo.reMetric.signature (0 : ℂ × ℂ) = (2, 2) ∧
      flatProdTwo.imMetric.signature (0 : ℂ × ℂ) = (2, 2) ∧
      flatProdTwo.IsComplexNonDegeneratePlane (0 : ℂ × ℂ) (1, 0) (0, 1) ∧
      flatProdTwo.complexSectionalCurvature (0 : ℂ × ℂ) (1, 0) (0, 1) = 0 := by
  let e₁ : TangentSpace 𝓘(ℂ, ℂ × ℂ) (0 : ℂ × ℂ) := (1, 0)
  let e₂ : TangentSpace 𝓘(ℂ, ℂ × ℂ) (0 : ℂ × ℂ) := (0, 1)
  have hnd : flatProdTwo.IsComplexNonDegeneratePlane (0 : ℂ × ℂ) e₁ e₂ := by
    rw [isComplexNonDegeneratePlane_iff]
    change flatProdTwo (0 : ℂ × ℂ) (1, 0) (1, 0) * flatProdTwo (0 : ℂ × ℂ) (0, 1) (0, 1) -
        (flatProdTwo (0 : ℂ × ℂ) (1, 0) (0, 1)) ^ 2 ≠ 0
    rw [flatProdTwo_apply, flatProdTwo_apply, flatProdTwo_apply]
    norm_num
  refine ⟨flatProdTwo.toNordenStructure_isW0,
    const_isConstantSectionalCurvature_zero _ _ _, ?_, ?_, hnd, ?_⟩
  · simpa using flatProdTwo.signature_reMetric (0 : ℂ × ℂ)
  · simpa using flatProdTwo.signature_imMetric (0 : ℂ × ℂ)
  · exact const_isConstantSectionalCurvature_zero _ _ _ (0 : ℂ × ℂ) e₁ e₂ hnd

end FlatWitness

end HolomorphicRiemannianMetric

end Manifold
