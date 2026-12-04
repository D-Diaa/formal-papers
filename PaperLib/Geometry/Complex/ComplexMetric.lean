/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.LinearAlgebra.BilinearMap.BaseChange
public import TauCeti.Geometry.Manifold.Distribution.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Complexified Tangent Spaces and Complex Metrics on Smooth Real Manifolds

Differential geometry of complexified tangent bundles `ℂ ⊗[ℝ] T_x M` over smooth real manifolds
`M`, without imposing a topology on `ℂ ⊗[ℝ] T_x M`. Regularity of complex vector fields and
complex metrics is expressed via `TauCeti.realPart` and `TauCeti.imaginaryPart`.

## Main declarations

- `Manifold.complexMvfderiv`, `Manifold.IsMDiffAtComplexVectorField`,
  `Manifold.ContMDiffComplexVectorField`, `Manifold.complexMvfderiv_complexMlieBracket`,
  `Manifold.complexMlieBracket_smul_right`, `Manifold.complexMlieBracket_smul_left`:
  complexified differentials, regularity of complex vector fields, and Lie bracket Leibniz rules.
- `Manifold.ComplexMetric`, `Manifold.ComplexMetric.complexify`, `Manifold.ComplexMetric.sharp`,
  `Manifold.ComplexMetric.smul`, `Manifold.ComplexMetric.ofNondegenerateMetric`,
  `Manifold.ComplexMetric.const`, `Manifold.ComplexMetric.minkowski2Witness`,
  `Manifold.ComplexMetric.nonreal2Witness`: smooth complex metrics, musical sharp isomorphism,
  complexification of real nondegenerate metrics, and non-real concrete witnesses.
-/

public section

open Bundle FiberBundle Filter Set TensorProduct VectorField
open scoped ContDiff Manifold TensorProduct Topology

noncomputable section

namespace Manifold

/-! ### 1. Complex Vector Fields, Complexified Differential, and Lie Bracket Leibniz Rules -/

section ComplexVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section DifferentialAlgebra

variable (I) in
/-- The complexified manifold differential of `f : M → ℂ` at `x`. -/
def complexMvfderiv (f : M → ℂ) (x : M) : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ (mvfderiv I f x).toLinearMap

theorem complexMvfderiv_def (f : M → ℂ) (x : M) :
    complexMvfderiv I f x = LinearMap.liftBaseChange ℂ (mvfderiv I f x).toLinearMap := by rfl

@[simp] theorem complexMvfderiv_tmul (f : M → ℂ) (x : M) (c : ℂ) (v : TangentSpace I x) :
    complexMvfderiv I f x (c ⊗ₜ[ℝ] v) = c * mvfderiv I f x v := by
  rw [complexMvfderiv_def, LinearMap.liftBaseChange_tmul, smul_eq_mul]; rfl

theorem complexMvfderiv_one_tmul (f : M → ℂ) (x : M) (v : TangentSpace I x) :
    complexMvfderiv I f x (1 ⊗ₜ[ℝ] v) = mvfderiv I f x v := by
  rw [complexMvfderiv_tmul, one_mul]

theorem complexMvfderiv_apply_real_imag (f : M → ℂ) (x : M) (v : ℂ ⊗[ℝ] TangentSpace I x) :
    complexMvfderiv I f x v = mvfderiv I f x (TauCeti.realPart (TangentSpace I x) v) +
      Complex.I * mvfderiv I f x (TauCeti.imaginaryPart (TangentSpace I x) v) := by
  conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I x) v]
  rw [map_add, complexMvfderiv_tmul, complexMvfderiv_tmul, one_mul]

private theorem complexMvfderiv_fun_eq (f : M → ℂ) (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    (fun y ↦ complexMvfderiv I f y (Z y)) = fun y ↦
      mvfderiv I f y (TauCeti.realPart (TangentSpace I y) (Z y)) +
        Complex.I * mvfderiv I f y (TauCeti.imaginaryPart (TangentSpace I y) (Z y)) :=
  funext fun y ↦ complexMvfderiv_apply_real_imag f y (Z y)

private theorem complexMvfderiv_eq_of {f : M → ℂ} {x : M}
    {L : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] ℂ}
    (h : ∀ v : TangentSpace I x, complexMvfderiv I f x (1 ⊗ₜ[ℝ] v) = L (1 ⊗ₜ[ℝ] v)) :
    complexMvfderiv I f x = L := by
  refine LinearMap.ext fun v ↦ ?_
  induction v using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul c w =>
      have hcw : c • ((1 : ℂ) ⊗ₜ[ℝ] w) = c ⊗ₜ[ℝ] w := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [← hcw, map_smul, map_smul, h w]

@[simp] theorem complexMvfderiv_const (c : ℂ) (x : M) : complexMvfderiv I (fun _ ↦ c) x = 0 :=
  complexMvfderiv_eq_of fun v ↦ by rw [complexMvfderiv_one_tmul, mvfderiv_const]; rfl

theorem complexMvfderiv_add {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) :
    complexMvfderiv I (f + g) x = complexMvfderiv I f x + complexMvfderiv I g x :=
  complexMvfderiv_eq_of fun v ↦ by
    simp only [LinearMap.add_apply, complexMvfderiv_one_tmul]
    change mvfderiv I (fun y ↦ f y + g y) x v = mvfderiv I f x v + mvfderiv I g x v
    rw [mvfderiv_fun_add hf hg, add_apply]

theorem complexMvfderiv_fun_add {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) :
    complexMvfderiv I (fun y ↦ f y + g y) x = complexMvfderiv I f x + complexMvfderiv I g x :=
  complexMvfderiv_add hf hg

theorem complexMvfderiv_neg {f : M → ℂ} {x : M} :
    complexMvfderiv I (-f) x = -complexMvfderiv I f x :=
  complexMvfderiv_eq_of fun v ↦ by
    simp only [LinearMap.neg_apply, complexMvfderiv_one_tmul]
    change mvfderiv I (fun y ↦ -f y) x v = -(mvfderiv I f x v)
    rw [mvfderiv_fun_neg, _root_.neg_apply]

theorem complexMvfderiv_sub {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) :
    complexMvfderiv I (f - g) x = complexMvfderiv I f x - complexMvfderiv I g x :=
  complexMvfderiv_eq_of fun v ↦ by
    simp only [LinearMap.sub_apply, complexMvfderiv_one_tmul]
    change mvfderiv I (fun y ↦ f y - g y) x v = mvfderiv I f x v - mvfderiv I g x v
    rw [mvfderiv_fun_sub hf hg, sub_apply]

theorem complexMvfderiv_const_smul {c : ℂ} {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    complexMvfderiv I (fun y ↦ c * f y) x = c • complexMvfderiv I f x :=
  complexMvfderiv_eq_of fun v ↦ by
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ ↦ L v)
      (TauCeti.mvfderiv_const_smul (I := I) (g := f) (x := x) hf c)
    rw [complexMvfderiv_one_tmul, LinearMap.smul_apply, complexMvfderiv_one_tmul]
    simpa [smul_eq_mul] using h

theorem complexMvfderiv_mul {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (v : ℂ ⊗[ℝ] TangentSpace I x) :
    complexMvfderiv I (fun y ↦ f y * g y) x v =
      f x * complexMvfderiv I g x v + g x * complexMvfderiv I f x v := by
  induction v using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]; ring
  | tmul c w =>
      have hmv : mvfderiv I (fun y ↦ f y * g y) x w =
          f x * mvfderiv I g x w + g x * mvfderiv I f x w := by
        change mvfderiv I (f * g) x w = _
        simp only [mvfderiv_apply_eq_mfderiv_apply, (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv]
        rfl
      rw [complexMvfderiv_tmul, complexMvfderiv_tmul, complexMvfderiv_tmul, hmv]; ring

theorem complexMvfderiv_congr_of_eventuallyEq {f f' : M → ℂ} {x : M} (h : f =ᶠ[𝓝 x] f') :
    complexMvfderiv I f x = complexMvfderiv I f' x :=
  complexMvfderiv_eq_of fun v ↦ by
    rw [complexMvfderiv_one_tmul, complexMvfderiv_one_tmul, h.mvfderiv_eq]

end DifferentialAlgebra

section Regularity

variable [IsManifold I 1 M]

variable (I) in
/-- A complex vector field `Z` is differentiable at `x` when its real and imaginary parts are. -/
structure IsMDiffAtComplexVectorField (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) : Prop where
  /-- The real part of `Z` is differentiable at `x`. -/
  re : MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)) x
  /-- The imaginary part of `Z` is differentiable at `x`. -/
  im : MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y)) x

theorem isMDiffAtComplexVectorField_def (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    IsMDiffAtComplexVectorField I Z x ↔
      MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)) x ∧
      MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y)) x :=
  ⟨fun h ↦ ⟨h.re, h.im⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp] theorem isMDiffAtComplexVectorField_iff (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    IsMDiffAtComplexVectorField I Z x ↔
      MDiffAt (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)) x ∧
      MDiffAt (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y)) x :=
  isMDiffAtComplexVectorField_def Z x

variable (I) in
/-- A complex vector field `Z` is smooth when its real and imaginary parts are smooth real vector
fields. -/
structure ContMDiffComplexVectorField (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) : Prop where
  /-- The real part of `Z` is smooth. -/
  re : CMDiff ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y))
  /-- The imaginary part of `Z` is smooth. -/
  im : CMDiff ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y))

theorem contMDiffComplexVectorField_def (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    ContMDiffComplexVectorField I Z ↔
      CMDiff ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)) ∧
      CMDiff ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y)) :=
  ⟨fun h ↦ ⟨h.re, h.im⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp] theorem contMDiffComplexVectorField_iff (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    ContMDiffComplexVectorField I Z ↔
      CMDiff ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)) ∧
      CMDiff ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y)) :=
  contMDiffComplexVectorField_def Z

theorem ContMDiffComplexVectorField.isMDiffAt {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) (x : M) : IsMDiffAtComplexVectorField I Z x :=
  ⟨hZ.re.mdifferentiable (by simp) x, hZ.im.mdifferentiable (by simp) x⟩

theorem IsMDiffAtComplexVectorField.congr_of_eventuallyEq
    {Z Z' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : IsMDiffAtComplexVectorField I Z x) (hZZ' : ∀ᶠ y in 𝓝 x, Z y = Z' y) :
    IsMDiffAtComplexVectorField I Z' x :=
  ⟨hZ.re.congr_of_eventuallyEq (hZZ'.mono fun y hy ↦ by simp [hy]),
   hZ.im.congr_of_eventuallyEq (hZZ'.mono fun y hy ↦ by simp [hy])⟩

theorem ContMDiffComplexVectorField.zero :
    ContMDiffComplexVectorField I (0 : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :=
  ⟨by simpa using contMDiff_tangentBundle_mk_zero (I := I) (n := ∞) contMDiff_id,
   by simpa using contMDiff_tangentBundle_mk_zero (I := I) (n := ∞) contMDiff_id⟩

theorem IsMDiffAtComplexVectorField.zero (x : M) :
    IsMDiffAtComplexVectorField I (0 : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) x :=
  ContMDiffComplexVectorField.zero.isMDiffAt x

theorem IsMDiffAtComplexVectorField.add {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : IsMDiffAtComplexVectorField I Z x) (hW : IsMDiffAtComplexVectorField I W x) :
    IsMDiffAtComplexVectorField I (Z + W) x :=
  ⟨by simpa only [Pi.add_apply, map_add] using mdifferentiableAt_add_section hZ.re hW.re,
   by simpa only [Pi.add_apply, map_add] using mdifferentiableAt_add_section hZ.im hW.im⟩

theorem ContMDiffComplexVectorField.add {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) (hW : ContMDiffComplexVectorField I W) :
    ContMDiffComplexVectorField I (Z + W) :=
  ⟨by simpa only [Pi.add_apply, map_add] using hZ.re.add_section hW.re,
   by simpa only [Pi.add_apply, map_add] using hZ.im.add_section hW.im⟩

theorem IsMDiffAtComplexVectorField.neg {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : IsMDiffAtComplexVectorField I Z x) : IsMDiffAtComplexVectorField I (-Z) x :=
  ⟨by simpa only [Pi.neg_apply, map_neg] using mdifferentiableAt_neg_section hZ.re,
   by simpa only [Pi.neg_apply, map_neg] using mdifferentiableAt_neg_section hZ.im⟩

theorem ContMDiffComplexVectorField.neg {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) : ContMDiffComplexVectorField I (-Z) :=
  ⟨by simpa only [Pi.neg_apply, map_neg] using ContMDiff.neg_section hZ.re,
   by simpa only [Pi.neg_apply, map_neg] using ContMDiff.neg_section hZ.im⟩

theorem IsMDiffAtComplexVectorField.sub {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : IsMDiffAtComplexVectorField I Z x) (hW : IsMDiffAtComplexVectorField I W x) :
    IsMDiffAtComplexVectorField I (Z - W) x := by simpa only [sub_eq_add_neg] using hZ.add hW.neg

theorem ContMDiffComplexVectorField.sub {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) (hW : ContMDiffComplexVectorField I W) :
    ContMDiffComplexVectorField I (Z - W) := by simpa only [sub_eq_add_neg] using hZ.add hW.neg

omit [IsManifold I 1 M] in
private theorem realPart_smul_fun_eq (f : M → ℂ) (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    (T% fun y ↦ TauCeti.realPart (TangentSpace I y) ((f • Z) y)) = (T% fun y ↦
      (f y).re • TauCeti.realPart (TangentSpace I y) (Z y) -
        (f y).im • TauCeti.imaginaryPart (TangentSpace I y) (Z y)) :=
  funext fun y ↦ congrArg (TotalSpace.mk' E y) (by simp)

omit [IsManifold I 1 M] in
private theorem imaginaryPart_smul_fun_eq (f : M → ℂ) (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) ((f • Z) y)) = (T% fun y ↦
      (f y).re • TauCeti.imaginaryPart (TangentSpace I y) (Z y) +
        (f y).im • TauCeti.realPart (TangentSpace I y) (Z y)) :=
  funext fun y ↦ congrArg (TotalSpace.mk' E y) (by simp)

theorem IsMDiffAtComplexVectorField.smul {f : M → ℂ} {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hZ : IsMDiffAtComplexVectorField I Z x) :
    IsMDiffAtComplexVectorField I (f • Z) x :=
  have hfre := (Complex.reCLM.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp x hf
  have hfim := (Complex.imCLM.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp x hf
  ⟨(realPart_smul_fun_eq f Z) ▸
     mdifferentiableAt_sub_section (hfre.smul_section hZ.re) (hfim.smul_section hZ.im),
   (imaginaryPart_smul_fun_eq f Z) ▸
     mdifferentiableAt_add_section (hfre.smul_section hZ.im) (hfim.smul_section hZ.re)⟩

theorem ContMDiffComplexVectorField.smul {f : M → ℂ} {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hZ : ContMDiffComplexVectorField I Z) :
    ContMDiffComplexVectorField I (f • Z) :=
  have hfre := Complex.reCLM.contMDiff.comp hf
  have hfim := Complex.imCLM.contMDiff.comp hf
  ⟨(realPart_smul_fun_eq f Z) ▸ (hfre.smul_section hZ.re).sub_section (hfim.smul_section hZ.im),
   (imaginaryPart_smul_fun_eq f Z) ▸
     (hfre.smul_section hZ.im).add_section (hfim.smul_section hZ.re)⟩

theorem IsMDiffAtComplexVectorField.const_smul (c : ℂ) {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    {x : M} (hZ : IsMDiffAtComplexVectorField I Z x) : IsMDiffAtComplexVectorField I (c • Z) x :=
  IsMDiffAtComplexVectorField.smul (f := fun _ ↦ c) mdifferentiableAt_const hZ

theorem ContMDiffComplexVectorField.const_smul (c : ℂ) {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) : ContMDiffComplexVectorField I (c • Z) :=
  ContMDiffComplexVectorField.smul (f := fun _ ↦ c) contMDiff_const hZ

theorem ContMDiffComplexVectorField.one_tmul {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : ContMDiffComplexVectorField I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y) :=
  ⟨by simpa using hX, by simpa using ContMDiffComplexVectorField.zero.re⟩

theorem IsMDiffAtComplexVectorField.one_tmul {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) : IsMDiffAtComplexVectorField I (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y) x :=
  ⟨by simpa using hX, by simpa using (ContMDiffComplexVectorField.zero.isMDiffAt x).re⟩

theorem ContMDiffComplexVectorField.I_tmul {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : ContMDiffComplexVectorField I (fun y ↦ Complex.I ⊗ₜ[ℝ] X y) :=
  ⟨by simpa using ContMDiffComplexVectorField.zero.re, by simpa using hX⟩

theorem IsMDiffAtComplexVectorField.I_tmul {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) : IsMDiffAtComplexVectorField I (fun y ↦ Complex.I ⊗ₜ[ℝ] X y) x :=
  ⟨by simpa using (ContMDiffComplexVectorField.zero.isMDiffAt x).re, by simpa using hX⟩

theorem IsMDiffAtComplexVectorField.tmulConj {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    IsMDiffAtComplexVectorField I (fun y ↦ TauCeti.tmulConj (TangentSpace I y) (Z y)) x :=
  ⟨by simpa using hZ.re, by simpa using mdifferentiableAt_neg_section hZ.im⟩

theorem ContMDiffComplexVectorField.tmulConj {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) :
    ContMDiffComplexVectorField I (fun y ↦ TauCeti.tmulConj (TangentSpace I y) (Z y)) :=
  ⟨by simpa using hZ.re, by simpa using ContMDiff.neg_section hZ.im⟩

theorem IsMDiffAtComplexVectorField.exists_eq {x : M} (v : ℂ ⊗[ℝ] TangentSpace I x) :
    ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y, IsMDiffAtComplexVectorField I Z x ∧ Z x = v :=
  ⟨fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] extend E (TauCeti.realPart (TangentSpace I x) v) y +
      Complex.I ⊗ₜ[ℝ] extend E (TauCeti.imaginaryPart (TangentSpace I x) v) y,
    (IsMDiffAtComplexVectorField.one_tmul (mdifferentiableAt_extend I E _)).add
      (IsMDiffAtComplexVectorField.I_tmul (mdifferentiableAt_extend I E _)), by simp⟩

theorem ContMDiffComplexVectorField.exists_eq [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] {x : M} (v : ℂ ⊗[ℝ] TangentSpace I x) :
    ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y, ContMDiffComplexVectorField I Z ∧ Z x = v := by
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq I E ∞ (TauCeti.realPart (TangentSpace I x) v)
  obtain ⟨Y, hY, hYx⟩ :=
    exists_contMDiff_section_eq I E ∞ (TauCeti.imaginaryPart (TangentSpace I x) v)
  exact ⟨fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y + Complex.I ⊗ₜ[ℝ] Y y,
    (ContMDiffComplexVectorField.one_tmul hX).add (ContMDiffComplexVectorField.I_tmul hY),
    by simp [hXx, hYx]⟩

theorem mdifferentiableAt_complexMvfderiv_apply [IsManifold I (minSmoothness ℝ 2) M]
    {f : M → ℂ} {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} {n : ℕ∞ω}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) n f x) (hn : minSmoothness ℝ 2 ≤ n)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ complexMvfderiv I f y (Z y)) x := by
  have hn2 : 2 ≤ n := by simpa [minSmoothness_of_isRCLikeNormedField] using hn
  rw [complexMvfderiv_fun_eq]
  exact (TauCeti.mdifferentiableAt_mvfderiv_apply hf hn2 hZ.re).add
    (((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff (n := ∞) |>.mdifferentiableAt
      (by simp)).comp x (TauCeti.mdifferentiableAt_mvfderiv_apply hf hn2 hZ.im))

theorem contMDiff_complexMvfderiv_apply
    {f : M → ℂ} {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hZ : ContMDiffComplexVectorField I Z) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ complexMvfderiv I f y (Z y)) := by
  rw [complexMvfderiv_fun_eq]
  have hf' : ContMDiff I 𝓘(ℝ, ℂ) (∞ + 1) f := by simpa using hf
  exact ((hf'.contMDiff_mvfderiv_apply (le_refl _)).comp (hZ.re : ContMDiff I I.tangent ∞ _)).add
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp
      ((hf'.contMDiff_mvfderiv_apply (le_refl _)).comp (hZ.im : ContMDiff I I.tangent ∞ _)))

theorem contMDiff_complexMlieBracket [IsManifold I ∞ M] [CompleteSpace E]
    {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) (hW : ContMDiffComplexVectorField I W) :
    ContMDiffComplexVectorField I (TauCeti.complexMlieBracket I Z W) :=
  ⟨by simpa only [Pi.sub_apply, TauCeti.realPart_complexMlieBracket] using
      (contMDiff_mlieBracket hZ.re hW.re).sub_section (contMDiff_mlieBracket hZ.im hW.im),
   by simpa only [Pi.add_apply, TauCeti.imaginaryPart_complexMlieBracket] using
      (contMDiff_mlieBracket hZ.re hW.im).add_section (contMDiff_mlieBracket hZ.im hW.re)⟩

theorem complexMvfderiv_complexMlieBracket [IsManifold I (minSmoothness ℝ 2) M] [CompleteSpace E]
    {f : M → ℂ} {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} {n : ℕ∞ω}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) n f x) (hn : minSmoothness ℝ 2 ≤ n)
    (hZ : IsMDiffAtComplexVectorField I Z x) (hW : IsMDiffAtComplexVectorField I W x) :
    complexMvfderiv I f x (TauCeti.complexMlieBracket I Z W x) =
      complexMvfderiv I (fun y ↦ complexMvfderiv I f y (W y)) x (Z x) -
        complexMvfderiv I (fun y ↦ complexMvfderiv I f y (Z y)) x (W x) := by
  have hI (u : M → ℂ) (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x) :
      MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ Complex.I * u y) x :=
    (((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff (n := ∞)).mdifferentiableAt
      (by simp)).comp x hu
  have hadd (V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) (hV : IsMDiffAtComplexVectorField I V x) :
      complexMvfderiv I (fun y ↦ complexMvfderiv I f y (V y)) x =
        complexMvfderiv I (fun y ↦ mvfderiv I f y (TauCeti.realPart _ (V y))) x +
          Complex.I • complexMvfderiv I
            (fun y ↦ mvfderiv I f y (TauCeti.imaginaryPart _ (V y))) x := by
    have hn2 : 2 ≤ n := by simpa [minSmoothness_of_isRCLikeNormedField] using hn
    have him := TauCeti.mdifferentiableAt_mvfderiv_apply hf hn2 hV.im
    have hsum : (fun y ↦ complexMvfderiv I f y (V y)) =
        (fun y ↦ mvfderiv I f y (TauCeti.realPart _ (V y))) +
          (fun y ↦ Complex.I * mvfderiv I f y (TauCeti.imaginaryPart _ (V y))) :=
      complexMvfderiv_fun_eq f V
    rw [hsum, complexMvfderiv_add (TauCeti.mdifferentiableAt_mvfderiv_apply hf hn2 hV.re)
      (hI _ him), complexMvfderiv_const_smul him]
  rw [complexMvfderiv_apply_real_imag, TauCeti.realPart_complexMlieBracket,
    TauCeti.imaginaryPart_complexMlieBracket, map_sub, map_add,
    mvfderiv_mlieBracket hf hn hZ.re hW.re, mvfderiv_mlieBracket hf hn hZ.im hW.im,
    mvfderiv_mlieBracket hf hn hZ.re hW.im, mvfderiv_mlieBracket hf hn hZ.im hW.re,
    hadd W hW, hadd Z hZ, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    complexMvfderiv_apply_real_imag _ x (Z x), complexMvfderiv_apply_real_imag _ x (Z x),
    complexMvfderiv_apply_real_imag _ x (W x), complexMvfderiv_apply_real_imag _ x (W x)]
  ring_nf; simp only [Complex.I_sq]; ring

theorem complexMlieBracket_smul_right [IsManifold I 2 M] [CompleteSpace E]
    {f : M → ℂ} {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hW : IsMDiffAtComplexVectorField I W x) :
    TauCeti.complexMlieBracket I Z (f • W) x =
      f x • TauCeti.complexMlieBracket I Z W x + complexMvfderiv I f x (Z x) • W x := by
  have hfre : MDiffAt (fun y ↦ (f y).re) x :=
    (Complex.reCLM.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp x hf
  have hfim : MDiffAt (fun y ↦ (f y).im) x :=
    (Complex.imCLM.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp x hf
  have hd_re (v) : mvfderiv I (fun y ↦ (f y).re) x v = (mvfderiv I f x v).re :=
    Complex.reCLM.mvfderiv_comp_apply hf v
  have hd_im (v) : mvfderiv I (fun y ↦ (f y).im) x v = (mvfderiv I f x v).im :=
    Complex.imCLM.mvfderiv_comp_apply hf v
  let Zre := fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)
  let Zim := fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y)
  let Wre := fun y ↦ TauCeti.realPart (TangentSpace I y) (W y)
  let Wim := fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (W y)
  have hfWre : (fun y ↦ TauCeti.realPart (TangentSpace I y) ((f • W) y)) =
      ((fun y ↦ (f y).re) • Wre) + -((fun y ↦ (f y).im) • Wim) :=
    funext fun y ↦ by simp [Wre, Wim, sub_eq_add_neg]
  have hfWim : (fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) ((f • W) y)) =
      ((fun y ↦ (f y).re) • Wim) + ((fun y ↦ (f y).im) • Wre) :=
    funext fun y ↦ by simp [Wre, Wim]
  let a : ℂ := mvfderiv I f x (Zre x); let b : ℂ := mvfderiv I f x (Zim x)
  have hre_c : (a + Complex.I * b).re = a.re - b.im := by simp; ring
  have him_c : (a + Complex.I * b).im = a.im + b.re := by simp
  apply TauCeti.complexification_ext
  · simp only [map_add, TauCeti.realPart_smul, TauCeti.realPart_complexMlieBracket,
      TauCeti.imaginaryPart_complexMlieBracket, hfWre, hfWim]
    change mlieBracket I Zre (((fun y ↦ (f y).re) • Wre) + -((fun y ↦ (f y).im) • Wim)) x -
        mlieBracket I Zim (((fun y ↦ (f y).re) • Wim) + ((fun y ↦ (f y).im) • Wre)) x = _
    rw [mlieBracket_add_right (hfre.smul_section hW.re)
        (mdifferentiableAt_neg_section (hfim.smul_section hW.im)),
      mlieBracket_add_right (hfre.smul_section hW.im) (hfim.smul_section hW.re),
      mlieBracket_neg_right, mlieBracket_smul_right hfre hW.re, mlieBracket_smul_right hfim hW.im,
      mlieBracket_smul_right hfre hW.im, mlieBracket_smul_right hfim hW.re,
      complexMvfderiv_apply_real_imag, hre_c, him_c]
    simp only [hd_re, hd_im, Zre, Zim]; module
  · simp only [map_add, TauCeti.imaginaryPart_smul, TauCeti.realPart_complexMlieBracket,
      TauCeti.imaginaryPart_complexMlieBracket, hfWre, hfWim]
    change mlieBracket I Zre (((fun y ↦ (f y).re) • Wim) + ((fun y ↦ (f y).im) • Wre)) x +
        mlieBracket I Zim (((fun y ↦ (f y).re) • Wre) + -((fun y ↦ (f y).im) • Wim)) x = _
    rw [mlieBracket_add_right (hfre.smul_section hW.im) (hfim.smul_section hW.re),
      mlieBracket_add_right (hfre.smul_section hW.re)
        (mdifferentiableAt_neg_section (hfim.smul_section hW.im)),
      mlieBracket_neg_right, mlieBracket_smul_right hfre hW.im, mlieBracket_smul_right hfim hW.re,
      mlieBracket_smul_right hfre hW.re, mlieBracket_smul_right hfim hW.im,
      complexMvfderiv_apply_real_imag, hre_c, him_c]
    simp only [hd_re, hd_im, Zre, Zim]; module

theorem complexMlieBracket_smul_left [IsManifold I 2 M] [CompleteSpace E]
    {f : M → ℂ} {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hZ : IsMDiffAtComplexVectorField I Z x) :
    TauCeti.complexMlieBracket I (f • Z) W x =
      f x • TauCeti.complexMlieBracket I Z W x - complexMvfderiv I f x (W x) • Z x := by
  rw [TauCeti.complexMlieBracket_swap_apply, complexMlieBracket_smul_right hf hZ,
    TauCeti.complexMlieBracket_swap_apply (Z := W) (W := Z), smul_neg, neg_add, neg_neg,
    sub_eq_add_neg, add_comm]

end Regularity

end ComplexVectorField

/-! ### 2. Complex Metrics on Smooth Real Manifolds -/

section ComplexMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I M) in
/-- A smooth complex metric on `M`: a smooth symmetric `ℂ`-valued `ℝ`-bilinear form on `TM` whose
`ℂ`-bilinear extension to `ℂ ⊗[ℝ] T_x M` is nondegenerate on every fiber. -/
structure ComplexMetric where
  /-- The underlying smooth section of `ℂ`-valued `ℝ`-bilinear forms on `TM`. -/
  toSection : TauCeti.Manifold.BilinearSection I E (TangentSpace I : M → Type _) ℂ ∞
  /-- Symmetry on real tangent vectors. -/
  symm : ∀ (x : M) (u v : TangentSpace I x), toSection x u v = toSection x v u
  /-- Fiberwise nondegeneracy of the `ℂ`-bilinear extension. -/
  nondegenerate : ∀ x : M,
    (LinearMap.BilinMap.liftBaseChange ℂ (toSection x).toLinearMap₁₂).Nondegenerate

namespace ComplexMetric

instance : CoeFun (ComplexMetric I M)
    fun _ ↦ ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℂ where
  coe g := g.toSection

@[simp] theorem coe_toSection (g : ComplexMetric I M) (x : M) : (g.toSection x) = g x := rfl

theorem contMDiff (g : ComplexMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℂ) x (g x)) := g.toSection.contMDiff

theorem apply_comm (g : ComplexMetric I M) (x : M) (u v : TangentSpace I x) : g x u v = g x v u :=
  g.symm x u v

@[ext] theorem ext {g h : ComplexMetric I M} (heq : ∀ x u v, g x u v = h x u v) : g = h := by
  cases g; cases h; congr 1; apply ContMDiffSection.ext; intro x; ext u v; exact heq x u v

/-- The `ℂ`-bilinear extension of a complex metric to `ℂ ⊗[ℝ] T_x M`. -/
def complexify (g : ComplexMetric I M) (x : M) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  LinearMap.BilinMap.liftBaseChange ℂ (g x).toLinearMap₁₂

theorem complexify_def (g : ComplexMetric I M) (x : M) :
    g.complexify x = LinearMap.BilinMap.liftBaseChange ℂ (g x).toLinearMap₁₂ := by rfl

@[simp] theorem complexify_tmul (g : ComplexMetric I M) (x : M) (a b : ℂ)
    (u v : TangentSpace I x) : g.complexify x (a ⊗ₜ[ℝ] u) (b ⊗ₜ[ℝ] v) = (a * b) * g x u v := by
  rw [complexify_def, LinearMap.BilinMap.liftBaseChange_tmul, smul_eq_mul]; rfl

theorem complexify_comm (g : ComplexMetric I M) (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexify x u v = g.complexify x v u :=
  LinearMap.BilinMap.liftBaseChange_isSymm (g.apply_comm x) u v

theorem complexify_isSymm (g : ComplexMetric I M) (x : M) : (g.complexify x).IsSymm :=
  ⟨g.complexify_comm x⟩

theorem complexify_nondegenerate (g : ComplexMetric I M) (x : M) :
    (g.complexify x).Nondegenerate := g.nondegenerate x

theorem complexify_apply_real_imag (g : ComplexMetric I M) (x : M)
    (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexify x u v =
      (g x (TauCeti.realPart _ u) (TauCeti.realPart _ v) -
        g x (TauCeti.imaginaryPart _ u) (TauCeti.imaginaryPart _ v)) +
      Complex.I * (g x (TauCeti.realPart _ u) (TauCeti.imaginaryPart _ v) +
        g x (TauCeti.imaginaryPart _ u) (TauCeti.realPart _ v)) := by
  conv_lhs =>
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I x) u,
      ← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I x) v]
  simp only [map_add, LinearMap.add_apply, complexify_tmul, one_mul, mul_one]
  rw [Complex.I_mul_I]; ring

private theorem complexify_fun_eq (g : ComplexMetric I M)
    (Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) :
    (fun y ↦ g.complexify y (Z y) (W y)) = fun y ↦
      (g y (TauCeti.realPart _ (Z y)) (TauCeti.realPart _ (W y)) -
        g y (TauCeti.imaginaryPart _ (Z y)) (TauCeti.imaginaryPart _ (W y))) +
      Complex.I * (g y (TauCeti.realPart _ (Z y)) (TauCeti.imaginaryPart _ (W y)) +
        g y (TauCeti.imaginaryPart _ (Z y)) (TauCeti.realPart _ (W y))) :=
  funext fun y ↦ g.complexify_apply_real_imag y (Z y) (W y)

theorem mdiffAt_apply (g : ComplexMetric I M) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ g y (X y) (Y y)) x := by
  simpa [mdifferentiableAt_section] using
    (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt.clm_bundle_apply₂ hX hY

theorem contMDiff_apply (g : ComplexMetric I M) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ g y (X y) (Y y)) := fun x ↦
  (contMDiffAt_totalSpace_iff.mp ((g.contMDiff.clm_bundle_apply₂ hX hY) x)).2

theorem mdiffAt_complexify_apply (g : ComplexMetric I M)
    {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : IsMDiffAtComplexVectorField I Z x) (hW : IsMDiffAtComplexVectorField I W x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ g.complexify y (Z y) (W y)) x := by
  rw [g.complexify_fun_eq]
  have hI (z : ℂ) := ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff (n := ∞)).mdifferentiableAt
    (by simp) (x := z)
  exact ((g.mdiffAt_apply hZ.re hW.re).sub (g.mdiffAt_apply hZ.im hW.im)).add
    ((hI _).comp x ((g.mdiffAt_apply hZ.re hW.im).add (g.mdiffAt_apply hZ.im hW.re)))

theorem contMDiff_complexify_apply (g : ComplexMetric I M)
    {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : ContMDiffComplexVectorField I Z) (hW : ContMDiffComplexVectorField I W) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ g.complexify y (Z y) (W y)) := by
  rw [g.complexify_fun_eq]
  exact ((g.contMDiff_apply hZ.re hW.re).sub (g.contMDiff_apply hZ.im hW.im)).add
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp
      ((g.contMDiff_apply hZ.re hW.im).add (g.contMDiff_apply hZ.im hW.re)))

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- The `ℂ`-linear sharp musical isomorphism of `g.complexify x`. -/
def sharp (g : ComplexMetric I M) (x : M) :
    Module.Dual ℂ (ℂ ⊗[ℝ] TangentSpace I x) ≃ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) :=
  (g.complexify x).metricSharp (g.complexify_nondegenerate x)

theorem sharp_def (g : ComplexMetric I M) (x : M) :
    g.sharp x = (g.complexify x).metricSharp (g.complexify_nondegenerate x) := by rfl

@[simp] theorem apply_sharp_apply (g : ComplexMetric I M) (x : M)
    (α : Module.Dual ℂ (ℂ ⊗[ℝ] TangentSpace I x)) (v : ℂ ⊗[ℝ] TangentSpace I x) :
    g.complexify x (g.sharp x α) v = α v :=
  LinearMap.BilinForm.apply_metricSharp_apply (g.complexify x) (g.complexify_nondegenerate x) α v

theorem eq_sharp_iff (g : ComplexMetric I M) (x : M)
    (u : ℂ ⊗[ℝ] TangentSpace I x) (α : Module.Dual ℂ (ℂ ⊗[ℝ] TangentSpace I x)) :
    u = g.sharp x α ↔ ∀ v, g.complexify x u v = α v :=
  LinearMap.BilinForm.eq_metricSharp_iff (g.complexify_nondegenerate x) u α

end FiniteDim

/-- Negation of a complex metric. -/
protected def neg (g : ComplexMetric I M) : ComplexMetric I M where
  toSection := -g.toSection
  symm x u v := by simp [g.apply_comm x u v]
  nondegenerate x := by
    have hneg : LinearMap.BilinMap.liftBaseChange ℂ ((-g.toSection) x).toLinearMap₁₂ =
        -(g.complexify x) := by ext u v; simp [complexify_def]
    rw [hneg]
    exact ⟨fun u hu ↦ (g.nondegenerate x).1 u fun v ↦ neg_eq_zero.mp (hu v),
      fun v hv ↦ (g.nondegenerate x).2 v fun u ↦ neg_eq_zero.mp (hv u)⟩

instance : Neg (ComplexMetric I M) := ⟨ComplexMetric.neg⟩

@[simp] theorem neg_apply (g : ComplexMetric I M) (x : M) (u v : TangentSpace I x) :
    (-g) x u v = -g x u v := by rfl

@[simp] theorem complexify_neg (g : ComplexMetric I M) (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    (-g).complexify x u v = -g.complexify x u v := by
  simp only [complexify_apply_real_imag, neg_apply]; ring

private def postcompBilinSection {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (φ : F₁ →L[ℝ] F₂)
    (s : TauCeti.Manifold.BilinearSection I E (TangentSpace I : M → Type _) F₁ ∞) :
    TauCeti.Manifold.BilinearSection I E (TangentSpace I : M → Type _) F₂ ∞ where
  toFun x := (φ.postcomp (TangentSpace I x)).comp (s x)
  contMDiff_toFun x₀ := by
    let L : (E →L[ℝ] E →L[ℝ] F₁) →L[ℝ] (E →L[ℝ] E →L[ℝ] F₂) :=
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] F₁) (E →L[ℝ] F₂)
        (ContinuousLinearMap.compL ℝ E F₁ F₂ φ)
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, (L.contMDiff.contMDiffAt.comp x₀
      ((contMDiffAt_hom_bundle _).1 (s.contMDiff x₀)).2).congr_of_eventuallyEq ?_⟩
    filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with y hy
    ext u v
    simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply]
    rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := F₂) (E₃ := fun _ : M ↦ F₂) hy hy (mem_univ _),
      inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := F₁) (E₃ := fun _ : M ↦ F₁) hy hy (mem_univ _)]
    simp [Trivial.fiberBundle_trivializationAt']

private theorem postcompBilinSection_apply {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (φ : F₁ →L[ℝ] F₂)
    (s : TauCeti.Manifold.BilinearSection I E (TangentSpace I : M → Type _) F₁ ∞)
    (x : M) (u v : TangentSpace I x) :
    postcompBilinSection φ s x u v = φ (s x u v) := by rfl

/-- Scaling a complex metric by a nonzero complex constant `c : ℂ`. -/
def smul (c : ℂ) (hc : c ≠ 0) (g : ComplexMetric I M) : ComplexMetric I M where
  toSection := postcompBilinSection (c • ContinuousLinearMap.id ℝ ℂ) g.toSection
  symm x u v := by simp only [postcompBilinSection_apply]; rw [g.apply_comm x u v]
  nondegenerate x := by
    have hsmul : LinearMap.BilinMap.liftBaseChange ℂ
        ((postcompBilinSection (c • ContinuousLinearMap.id ℝ ℂ) g.toSection) x).toLinearMap₁₂ =
        c • g.complexify x := by
      ext u v; simp [postcompBilinSection_apply, complexify_def]
    rw [hsmul]
    exact ⟨fun u hu ↦ (g.nondegenerate x).1 u fun v ↦
        (mul_eq_zero.mp (by simpa [complexify_def, smul_eq_mul] using hu v)).resolve_left hc,
      fun v hv ↦ (g.nondegenerate x).2 v fun u ↦
        (mul_eq_zero.mp (by simpa [complexify_def, smul_eq_mul] using hv u)).resolve_left hc⟩

@[simp] theorem smul_apply (c : ℂ) (hc : c ≠ 0) (g : ComplexMetric I M) (x : M)
    (u v : TangentSpace I x) : (g.smul c hc) x u v = c * g x u v := by rfl

@[simp] theorem complexify_smul (c : ℂ) (hc : c ≠ 0) (g : ComplexMetric I M) (x : M)
    (u v : ℂ ⊗[ℝ] TangentSpace I x) : (g.smul c hc).complexify x u v = c * g.complexify x u v := by
  simp only [complexify_apply_real_imag, smul_apply]; ring

instance : SMul ℂˣ (ComplexMetric I M) where smul c g := g.smul (c : ℂ) c.ne_zero

@[simp] theorem units_smul_apply (c : ℂˣ) (g : ComplexMetric I M) (x : M)
    (u v : TangentSpace I x) : (c • g) x u v = (c : ℂ) * g x u v := by rfl

/-- Complexification of a real smooth nondegenerate metric `g₀`. -/
def ofNondegenerateMetric [IsManifold I ∞ M]
    (g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ComplexMetric I M where
  toSection := postcompBilinSection Complex.ofRealCLM g₀.toContMDiffSection
  symm x u v := by
    simp only [postcompBilinSection_apply]; exact congrArg Complex.ofRealCLM (g₀.apply_comm x u v)
  nondegenerate x := by
    have heq : LinearMap.BilinMap.liftBaseChange ℂ
        (postcompBilinSection Complex.ofRealCLM g₀.toContMDiffSection x).toLinearMap₁₂ =
        (g₀ x).toBilinForm.baseChange ℂ := by
      ext u v; simp [postcompBilinSection_apply, LinearMap.BilinForm.baseChange_tmul]
    rw [heq]; exact (g₀.nondegenerate x).baseChange ℂ

@[simp] theorem ofNondegenerateMetric_apply [IsManifold I ∞ M]
    (g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) : ofNondegenerateMetric g₀ x u v = (g₀ x u v : ℂ) := by rfl

@[simp] theorem complexify_ofNondegenerateMetric [IsManifold I ∞ M]
    (g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : ℂ ⊗[ℝ] TangentSpace I x) :
    (ofNondegenerateMetric g₀).complexify x u v = (g₀ x).toBilinForm.baseChange ℂ u v := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a w₁ =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | tmul b w₂ => simp [Complex.real_smul]; ring

/-- Constant complex metric on a real normed space `V`. -/
def const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℂ)
    (hsymm : ∀ u v, B u v = B v u)
    (hnd : (LinearMap.BilinMap.liftBaseChange ℂ B.toLinearMap₁₂).Nondegenerate) :
    ComplexMetric 𝓘(ℝ, V) V where
  toSection :=
    ⟨fun _ ↦ B, TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := V) (V := TangentSpace 𝓘(ℝ, V)) (F₂ := V →L[ℝ] ℂ)
      (W := fun x ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℂ) (c := fun _ ↦ B) fun a x _ hx₂ ↦ by
        ext u v
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          TangentBundle.symmL_model_space]
        change ((trivializationAt (V →L[ℝ] ℂ)
          (fun y ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℂ) a).continuousLinearMapAt ℝ x (B u)) v = _
        rw [Trivialization.continuousLinearMapAt_apply,
          Trivialization.coe_linearMapAt_of_mem _ hx₂]
        dsimp only; rw [hom_trivializationAt_apply]
        simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
          TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl⟩
  symm _ u v := hsymm u v
  nondegenerate _ := hnd

@[simp] theorem const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℂ) (hsymm : ∀ u v, B u v = B v u)
    (hnd : (LinearMap.BilinMap.liftBaseChange ℂ B.toLinearMap₁₂).Nondegenerate)
    (x : V) (u v : TangentSpace 𝓘(ℝ, V) x) : const B hsymm hnd x u v = B u v := by rfl

private def diag2ℂBilin (c₁ c₂ : ℂ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℂ :=
  c₁ • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    c₂ • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem diag2ℂBilin_apply (c₁ c₂ : ℂ) (u v : ℝ × ℝ) :
    diag2ℂBilin c₁ c₂ u v = c₁ * (u.1 : ℂ) * (v.1 : ℂ) + c₂ * (u.2 : ℂ) * (v.2 : ℂ) := by
  simp [diag2ℂBilin, Complex.real_smul]; ring

private theorem diag2ℂBilin_nondegenerate {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (LinearMap.BilinMap.liftBaseChange ℂ (diag2ℂBilin c₁ c₂).toLinearMap₁₂).Nondegenerate := by
  have hsymm (u v) : diag2ℂBilin c₁ c₂ u v = diag2ℂBilin c₁ c₂ v u := by
    simp only [diag2ℂBilin_apply]; ring
  have hzero : ∀ u : ℂ ⊗[ℝ] (ℝ × ℝ),
      (∀ v, LinearMap.BilinMap.liftBaseChange ℂ (diag2ℂBilin c₁ c₂).toLinearMap₁₂ u v = 0) →
        u = 0 := by
    intro u hu; obtain ⟨a, b, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
    have h1 : c₁ * ((a.1 : ℂ) + Complex.I * (b.1 : ℂ)) = 0 := by
      have h0 := hu (1 ⊗ₜ (1, 0))
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinMap.liftBaseChange_tmul,
        one_mul, smul_eq_mul] at h0
      change diag2ℂBilin c₁ c₂ a (1, 0) + Complex.I * 1 * diag2ℂBilin c₁ c₂ b (1, 0) = 0 at h0
      rw [diag2ℂBilin_apply, diag2ℂBilin_apply] at h0; simp at h0; linear_combination h0
    have h2 : c₂ * ((a.2 : ℂ) + Complex.I * (b.2 : ℂ)) = 0 := by
      have h0 := hu (1 ⊗ₜ (0, 1))
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinMap.liftBaseChange_tmul,
        one_mul, smul_eq_mul] at h0
      change diag2ℂBilin c₁ c₂ a (0, 1) + Complex.I * 1 * diag2ℂBilin c₁ c₂ b (0, 1) = 0 at h0
      rw [diag2ℂBilin_apply, diag2ℂBilin_apply] at h0; simp at h0; linear_combination h0
    rw [mul_eq_zero, or_iff_right hc₁] at h1; rw [mul_eq_zero, or_iff_right hc₂] at h2
    have ha0 : a = 0 := Prod.ext (by simpa using congrArg Complex.re h1)
      (by simpa using congrArg Complex.re h2)
    have hb0 : b = 0 := Prod.ext (by simpa using congrArg Complex.im h1)
      (by simpa using congrArg Complex.im h2)
    simp [ha0, hb0]
  exact ⟨hzero, fun v hv ↦ hzero v fun u ↦
    (LinearMap.BilinMap.liftBaseChange_isSymm hsymm v u).trans (hv u)⟩

/-- Concrete witness: the complexified 2D Minkowski metric on `ℝ × ℝ`. -/
def minkowski2Witness : ComplexMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  const (diag2ℂBilin 1 (-1)) (fun u v ↦ by simp only [diag2ℂBilin_apply]; ring)
    (diag2ℂBilin_nondegenerate one_ne_zero (neg_ne_zero.mpr one_ne_zero))

@[simp] theorem minkowski2Witness_apply (x : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    minkowski2Witness x u v = ((u.1 * v.1 - u.2 * v.2 : ℝ) : ℂ) := by
  dsimp only [TangentSpace] at u v
  change diag2ℂBilin 1 (-1) u v = _; rw [diag2ℂBilin_apply]; simp; ring

/-- Concrete witness: a genuinely non-real complex metric `(1 + i) * g_Euc` on `ℝ × ℝ`. -/
def nonreal2Witness : ComplexMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  const (diag2ℂBilin (1 + Complex.I) (1 + Complex.I))
    (fun u v ↦ by simp only [diag2ℂBilin_apply]; ring)
    (diag2ℂBilin_nondegenerate (by intro h; have := congrArg Complex.im h; simp at this)
      (by intro h; have := congrArg Complex.im h; simp at this))

@[simp] theorem nonreal2Witness_apply (x : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    nonreal2Witness x u v = (1 + Complex.I) * ((u.1 * v.1 + u.2 * v.2 : ℝ) : ℂ) := by
  dsimp only [TangentSpace] at u v
  change diag2ℂBilin (1 + Complex.I) (1 + Complex.I) u v = _
  rw [diag2ℂBilin_apply]; simp; ring

theorem nonreal2Witness_im_ne_zero (x : ℝ × ℝ) :
    (nonreal2Witness x ((1, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (1, 0)).im ≠ 0 := by
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := (1, 0)
  change (nonreal2Witness x v v).im ≠ 0; rw [nonreal2Witness_apply]; simp [v]

end ComplexMetric

end ComplexMetric

end Manifold

end
