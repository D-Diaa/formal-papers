/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.FiberProduct.Submersion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Smooth Manifold Structure on Transverse Fiber Products

This module packages transverse fiber products of boundaryless finite-dimensional `C^∞` real
manifolds into a nominal `PaperLib.Manifold.TransverseFiberProduct` type carrying canonical
`TopologicalSpace`, `ChartedSpace`, and `IsManifold` instances, eliminating direct `TauCeti`
fiber-product boilerplate at call sites. All constructions and results are established under
standard Lean axioms.

## Main definitions

* `PaperLib.Manifold.IsTransversePair`: pointwise transversality condition
  `(mfderiv IX IN f p.1).range ⊔ (tangentSpaceCast ∘ mfderiv IY IN g p.2).range = ⊤` along
  `f p.1 = g p.2`.
* `PaperLib.Manifold.fiberProductModel`: canonical Euclidean model
  `𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EY - finrank ℝ EN) → ℝ)`.
* `PaperLib.Manifold.TransverseFiberProduct`: nominal transverse fiber product
  `{(x, y) : X × Y | f x = g y}` equipped with its induced `C^∞` manifold structure.
* `PaperLib.Manifold.TransverseFiberProduct.symmDiffeomorph`,
  `PaperLib.Manifold.TransverseFiberProduct.mapDiffeomorph`: factor-swap and functorial
  diffeomorphisms on transverse fiber products.

## Main results

* `PaperLib.Manifold.isTransversePair_of_isSubmersion_left`,
  `PaperLib.Manifold.isTransversePair_of_isSubmersion_right`: submersions yield transverse pairs.
* `PaperLib.Manifold.TransverseFiberProduct.isSmoothEmbedding_pair`,
  `PaperLib.Manifold.TransverseFiberProduct.contMDiff_fst`,
  `PaperLib.Manifold.TransverseFiberProduct.contMDiff_snd`,
  `PaperLib.Manifold.TransverseFiberProduct.contMDiff_mk`,
  `PaperLib.Manifold.TransverseFiberProduct.contMDiff_comp_iff`: smooth embedding into `X × Y`
  and universal smoothness property.
* `PaperLib.Manifold.TransverseFiberProduct.isSubmersion_fst`,
  `PaperLib.Manifold.TransverseFiberProduct.isSubmersion_snd`: submersion criteria for the
  coordinate projections.
* `PaperLib.Manifold.TransverseFiberProduct.eq_zero_of_mfderiv`,
  `PaperLib.Manifold.TransverseFiberProduct.exists_mfderiv_eq`: tangent space characterization.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6, doi:10.1007/978-1-4419-9982-5.
* R. Abraham, J. E. Marsden, and T. Ratiu, *Manifolds, Tensor Analysis, and Applications*, 2nd ed.,
  Applied Mathematical Sciences 75, Springer, 1988, Chapter 3, doi:10.1007/978-1-4612-1029-0.

## Tags

transverse fiber product, pullback manifold, smooth submersion, smooth embedding
-/

public section

noncomputable section

open Function Manifold Set Topology
open scoped ContDiff Manifold

namespace PaperLib.Manifold

universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃

/-! ### Transversality of pairs of smooth maps -/

section Transversality

variable {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- Two maps `f : X → N` and `g : Y → N` form a transverse pair if at every `(x, y)` with
`f x = g y`, the images of their differentials span `TangentSpace IN (f x)`. -/
@[expose] def IsTransversePair (IX : ModelWithCorners ℝ EX HX) (IY : ModelWithCorners ℝ EY HY)
    (IN : ModelWithCorners ℝ EN HN) (f : X → N) (g : Y → N) : Prop :=
  ∀ p : X × Y, f p.1 = g p.2 →
    (mfderiv IX IN f p.1).range ⊔
      (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.2)).range = ⊤

/-- Unfolding characterization of `PaperLib.Manifold.IsTransversePair`. -/
theorem isTransversePair_def (IX : ModelWithCorners ℝ EX HX) (IY : ModelWithCorners ℝ EY HY)
    (IN : ModelWithCorners ℝ EN HN) (f : X → N) (g : Y → N) :
    IsTransversePair IX IY IN f g ↔
      ∀ p : X × Y, f p.1 = g p.2 →
        (mfderiv IX IN f p.1).range ⊔
          (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
            (mfderiv IY IN g p.2)).range = ⊤ :=
  Iff.rfl

/-- Symmetry of transversality: if `(f, g)` is a transverse pair, then so is `(g, f)`. -/
theorem IsTransversePair.symm {f : X → N} {g : Y → N}
    (h : IsTransversePair IX IY IN f g) : IsTransversePair IY IX IN g f := by
  intro p hp
  have hp' := h (p.2, p.1) hp.symm
  rw [Submodule.eq_top_iff'] at hp' ⊢
  intro w
  let w' : TangentSpace IN (f p.2) := tangentSpaceCast IN (g p.1) (f p.2) w
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hp' w')
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine Submodule.mem_sup.mpr ⟨mfderiv IY IN g p.1 v, ⟨v, rfl⟩,
    (tangentSpaceCast IN (f p.2) (g p.1)).toContinuousLinearMap (mfderiv IX IN f p.2 u),
    ⟨u, rfl⟩, ?_⟩
  have hcast : ∀ (y₁ y₂ : N) (hy : y₁ = y₂) (z : TangentSpace IN y₁),
      tangentSpaceCast IN y₂ y₁ (tangentSpaceCast IN y₁ y₂ z) = z := by
    rintro y _ rfl z
    rfl
  have hba : tangentSpaceCast IN (f p.2) (g p.1) b = mfderiv IY IN g p.1 v := by
    rw [← hv]
    exact hcast _ _ hp.symm (mfderiv IY IN g p.1 v)
  have hab' : mfderiv IX IN f p.2 u + b = w' := hab
  calc
    mfderiv IY IN g p.1 v +
        (tangentSpaceCast IN (f p.2) (g p.1)).toContinuousLinearMap (mfderiv IX IN f p.2 u)
      = tangentSpaceCast IN (f p.2) (g p.1) b +
          tangentSpaceCast IN (f p.2) (g p.1) (mfderiv IX IN f p.2 u) := by
          rw [hba]; rfl
    _ = tangentSpaceCast IN (f p.2) (g p.1) (mfderiv IX IN f p.2 u + b) := by
          rw [← map_add, add_comm]
    _ = tangentSpaceCast IN (f p.2) (g p.1) w' := by rw [hab']
    _ = w := hcast _ _ hp.symm w

/-- Any `C^∞` submersion `f : X → N` forms a transverse pair with every map `g : Y → N`. -/
theorem isTransversePair_of_isSubmersion_left
    {f : X → N} (hf : Manifold.IsSubmersion IX IN ∞ f) (g : Y → N) :
    IsTransversePair IX IY IN f g := by
  intro p _
  have hsurj : Surjective (mfderiv IX IN f p.1) :=
    (hf.isSubmersionAt p.1).surjective_mfderiv (by simp)
  rw [LinearMap.range_eq_top.mpr hsurj, top_sup_eq]

/-- Any map `f : X → N` forms a transverse pair with any `C^∞` submersion `g : Y → N`. -/
theorem isTransversePair_of_isSubmersion_right
    (f : X → N) {g : Y → N} (hg : Manifold.IsSubmersion IY IN ∞ g) :
    IsTransversePair IX IY IN f g :=
  (isTransversePair_of_isSubmersion_left hg f).symm

/-- Precomposing a transverse pair `(f, g)` by smooth diffeomorphisms preserves transversality. -/
theorem isTransversePair_comp_diffeomorph
    {EX' HX' X' EY' HY' Y' : Type*}
    [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [TopologicalSpace HX']
    {IX' : ModelWithCorners ℝ EX' HX'} [TopologicalSpace X'] [ChartedSpace HX' X']
    [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [TopologicalSpace HY']
    {IY' : ModelWithCorners ℝ EY' HY'} [TopologicalSpace Y'] [ChartedSpace HY' Y']
    {f : X → N} {g : Y → N}
    (htrans : IsTransversePair IX IY IN f g)
    (eX : X' ≃ₘ^∞⟮IX', IX⟯ X) (eY : Y' ≃ₘ^∞⟮IY', IY⟯ Y) :
    IsTransversePair IX' IY' IN (f ∘ eX) (g ∘ eY) := by
  intro p hp
  have ht := htrans (eX p.1, eY p.2) hp
  have hrf : (mfderiv IX' IN (f ∘ eX) p.1).range = (mfderiv IX IN f (eX p.1)).range :=
    Diffeomorph.range_mfderiv_comp_diffeomorph eX (by simp) f p.1
  have hrg : (mfderiv IY' IN (g ∘ eY) p.2).range = (mfderiv IY IN g (eY p.2)).range :=
    Diffeomorph.range_mfderiv_comp_diffeomorph eY (by simp) g p.2
  have hrc :
      (((tangentSpaceCast IN ((g ∘ eY) p.2) ((f ∘ eX) p.1)).toContinuousLinearMap).comp
        (mfderiv IY' IN (g ∘ eY) p.2)).range =
      (((tangentSpaceCast IN (g (eY p.2)) (f (eX p.1))).toContinuousLinearMap).comp
        (mfderiv IY IN g (eY p.2))).range := by
    change LinearMap.range
        (((tangentSpaceCast IN (g (eY p.2)) (f (eX p.1))).toContinuousLinearMap).toLinearMap.comp
          (mfderiv IY' IN (g ∘ eY) p.2).toLinearMap) =
      LinearMap.range
        (((tangentSpaceCast IN (g (eY p.2)) (f (eX p.1))).toContinuousLinearMap).toLinearMap.comp
          (mfderiv IY IN g (eY p.2)).toLinearMap)
    rw [LinearMap.range_comp, LinearMap.range_comp]
    congr 1
  rw [hrf, hrc]
  exact ht

end Transversality

/-! ### Canonical Euclidean model and nominal transverse fiber product -/

/-- Canonical Euclidean model space for a transverse fiber product of manifolds modeled on `EX`
and `EY` fibered over a manifold modeled on `EN`. -/
abbrev fiberProductModel (EX EY EN : Type*)
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] :=
  𝓘(ℝ, Fin (Module.finrank ℝ EX + Module.finrank ℝ EY - Module.finrank ℝ EN) → ℝ)

section FiberProductDef

variable {EX : Type u₁} {HX X : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  (IX : ModelWithCorners ℝ EX HX) [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type u₂} {HY Y : Type*}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  (IY : ModelWithCorners ℝ EY HY) [TopologicalSpace Y] [ChartedSpace HY Y]
  {EN : Type u₃} {HN N : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  (IN : ModelWithCorners ℝ EN HN) [TopologicalSpace N] [ChartedSpace HN N]

/-- The transverse fiber product `X ×_{f, N, g} Y = {(x, y) ∈ X × Y | f x = g y}`, packaged as a
nominal structure carrying its own smooth manifold structure without polluting `Subtype`. -/
@[ext] structure TransverseFiberProduct
    [FiniteDimensional ℝ EX] [FiniteDimensional ℝ EY] [FiniteDimensional ℝ EN]
    [IX.Boundaryless] [IY.Boundaryless] [IN.Boundaryless]
    [IsManifold IX ∞ X] [IsManifold IY ∞ Y] [IsManifold IN ∞ N]
    {f : X → N} {g : Y → N}
    (hf : ContMDiff IX IN ∞ f) (hg : ContMDiff IY IN ∞ g)
    (htrans : IsTransversePair IX IY IN f g) where
  /-- Underlying pair `(x, y) ∈ X × Y`. -/
  pair : X × Y
  /-- Fiber-product compatibility equation `f x = g y`. -/
  eq : f pair.1 = g pair.2

end FiberProductDef

namespace TransverseFiberProduct

section ManifoldStructure

variable {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [IY.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {f : X → N} {g : Y → N}
  {hf : ContMDiff IX IN ∞ f} {hg : ContMDiff IY IN ∞ g}
  {htrans : IsTransversePair IX IY IN f g}

/-- Subspace topology on `TransverseFiberProduct` induced by `TransverseFiberProduct.pair`. -/
instance instTopologicalSpace :
    TopologicalSpace (TransverseFiberProduct IX IY IN hf hg htrans) :=
  TopologicalSpace.induced TransverseFiberProduct.pair inferInstance

/-- Canonical homeomorphism between `TransverseFiberProduct` and `{p : X × Y // f p.1 = g p.2}`. -/
@[expose] def subtypeHomeomorph :
    TransverseFiberProduct IX IY IN hf hg htrans ≃ₜ {p : X × Y // f p.1 = g p.2} where
  toFun p := ⟨p.pair, p.eq⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

@[simp] theorem subtypeHomeomorph_apply (p : TransverseFiberProduct IX IY IN hf hg htrans) :
    subtypeHomeomorph p = ⟨p.pair, p.eq⟩ := rfl

@[simp] theorem subtypeHomeomorph_symm_apply (p : {p : X × Y // f p.1 = g p.2}) :
    (subtypeHomeomorph (hf := hf) (hg := hg) (htrans := htrans)).symm p = ⟨p.1, p.2⟩ := rfl

private theorem subtype_isManifold :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) hf hg htrans
    IsManifold (fiberProductModel EX EY EN) ∞ {p : X × Y // f p.1 = g p.2} :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  TauCeti.isManifold_transverseFiberProduct (n := ∞) (WithTop.coe_le_coe.mpr le_top) hf hg htrans

/-- Canonical `ChartedSpace` structure on `TransverseFiberProduct IX IY IN hf hg htrans`. -/
instance instChartedSpace :
    ChartedSpace (Fin (Module.finrank ℝ EX + Module.finrank ℝ EY - Module.finrank ℝ EN) → ℝ)
      (TransverseFiberProduct IX IY IN hf hg htrans) :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  (subtypeHomeomorph (hf := hf) (hg := hg) (htrans := htrans)).pullbackChartedSpace

/-- Canonical `C^n` manifold structure (`n ≤ ∞`) on `TransverseFiberProduct`. -/
instance instIsManifold {n : ℕ∞ω} [ENat.LEInfty n] :
    IsManifold (fiberProductModel EX EY EN) n (TransverseFiberProduct IX IY IN hf hg htrans) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  have _ : IsManifold (fiberProductModel EX EY EN) ∞
      (TransverseFiberProduct IX IY IN hf hg htrans) :=
    (subtypeHomeomorph (hf := hf) (hg := hg) (htrans := htrans)).pullback_isManifold
      (fiberProductModel EX EY EN) ∞
  exact IsManifold.of_le ENat.LEInfty.out

/-- Canonical `C^∞` diffeomorphism identifying `TransverseFiberProduct` with the TauCeti subtype
chart structure. -/
private def subtypeDiffeomorph :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) hf hg htrans
    TransverseFiberProduct IX IY IN hf hg htrans ≃ₘ^∞⟮fiberProductModel EX EY EN,
      fiberProductModel EX EY EN⟯ {p : X × Y // f p.1 = g p.2} :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  (subtypeHomeomorph (hf := hf) (hg := hg) (htrans := htrans)).pullbackDiffeomorph
    (fiberProductModel EX EY EN) ∞

private theorem subtypeDiffeomorph_apply (p : TransverseFiberProduct IX IY IN hf hg htrans) :
    subtypeDiffeomorph p = ⟨p.pair, p.eq⟩ :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  congrFun ((subtypeHomeomorph (hf := hf) (hg := hg) (htrans := htrans)).coe_pullbackDiffeomorph
    (fiberProductModel EX EY EN) ∞) p

/-- The ambient inclusion `pair : X ×_{f, N, g} Y → X × Y` is a `C^∞` smooth embedding. -/
theorem isSmoothEmbedding_pair :
    Manifold.IsSmoothEmbedding (fiberProductModel EX EY EN) (IX.prod IY) ∞
      (TransverseFiberProduct.pair :
        TransverseFiberProduct IX IY IN hf hg htrans → X × Y) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  have hsub := TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have hcomp := TauCeti.isSmoothEmbedding_comp_diffeomorph
    (subtypeDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)) hsub
  rwa [show (Subtype.val ∘ subtypeDiffeomorph (hf := hf) (hg := hg) (htrans := htrans) :
      TransverseFiberProduct IX IY IN hf hg htrans → X × Y) = TransverseFiberProduct.pair from
    funext fun p ↦ congrArg Subtype.val
      (subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) p)] at hcomp

/-- Smoothness of the ambient inclusion `pair : X ×_{f, N, g} Y → X × Y`. -/
theorem contMDiff_pair :
    ContMDiff (fiberProductModel EX EY EN) (IX.prod IY) ∞
      (TransverseFiberProduct.pair :
        TransverseFiberProduct IX IY IN hf hg htrans → X × Y) :=
  (isSmoothEmbedding_pair (hf := hf) (hg := hg) (htrans := htrans)).contMDiff

/-- Smoothness of the first coordinate projection `X ×_{f, N, g} Y → X`. -/
theorem contMDiff_fst :
    ContMDiff (fiberProductModel EX EY EN) IX ∞
      (fun p : TransverseFiberProduct IX IY IN hf hg htrans ↦ p.pair.1) :=
  _root_.contMDiff_fst.comp (contMDiff_pair (hf := hf) (hg := hg) (htrans := htrans))

/-- Smoothness of the second coordinate projection `X ×_{f, N, g} Y → Y`. -/
theorem contMDiff_snd :
    ContMDiff (fiberProductModel EX EY EN) IY ∞
      (fun p : TransverseFiberProduct IX IY IN hf hg htrans ↦ p.pair.2) :=
  _root_.contMDiff_snd.comp (contMDiff_pair (hf := hf) (hg := hg) (htrans := htrans))

/-- Universal smoothness property: a map `z ↦ ⟨(φ₁ z, φ₂ z), h z⟩` into a transverse fiber
product is `C^∞` if both coordinate maps `φ₁` and `φ₂` are `C^∞`. -/
theorem contMDiff_mk {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {φ₁ : Z → X} {φ₂ : Z → Y} (hφ₁ : ContMDiff IZ IX ∞ φ₁) (hφ₂ : ContMDiff IZ IY ∞ φ₂)
    (h : ∀ z : Z, f (φ₁ z) = g (φ₂ z)) :
    ContMDiff IZ (fiberProductModel EX EY EN) ∞
      (fun z ↦ (⟨(φ₁ z, φ₂ z), h z⟩ : TransverseFiberProduct IX IY IN hf hg htrans)) :=
  (isSmoothEmbedding_pair (hf := hf) (hg := hg) (htrans := htrans)).contMDiff_iff_comp.mpr
    (hφ₁.prodMk hφ₂)

/-- Universal smoothness characterization for any map `φ : Z → X ×_{f, N, g} Y`. -/
theorem contMDiff_comp_iff {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    (φ : Z → TransverseFiberProduct IX IY IN hf hg htrans) :
    ContMDiff IZ (fiberProductModel EX EY EN) ∞ φ ↔
      ContMDiff IZ IX ∞ (fun z ↦ (φ z).pair.1) ∧
        ContMDiff IZ IY ∞ (fun z ↦ (φ z).pair.2) := by
  rw [(isSmoothEmbedding_pair (hf := hf) (hg := hg) (htrans := htrans)).contMDiff_iff_comp]
  exact ⟨fun h ↦ ⟨_root_.contMDiff_fst.comp h, _root_.contMDiff_snd.comp h⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMk h₂⟩

/-- If `g : Y → N` is a `C^∞` submersion, then the first projection `X ×_{f, N, g} Y → X` is a
`C^∞` submersion. -/
theorem isSubmersion_fst (hg_subm : Manifold.IsSubmersion IY IN ∞ g) :
    Manifold.IsSubmersion (fiberProductModel EX EY EN) IX ∞
      (fun p : TransverseFiberProduct IX IY IN hf hg htrans ↦ p.pair.1) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  have hsub := TauCeti.isSubmersion_fst_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans hg_subm
  let Φ := subtypeDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)
  refine (ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv
    (contMDiff_fst (hf := hf) (hg := hg) (htrans := htrans)) (by simp) fun p ↦ ?_).isSubmersion
  have hΦ : IsLocalDiffeomorphAt (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) ∞ Φ p :=
    (Φ.isLocalDiffeomorph) p
  have hcomp_eq : (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.1) =
      (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.1) ∘ Φ :=
    funext fun q ↦ (congrArg (fun r : {q : X × Y // f q.1 = g q.2} ↦ r.1.1)
      (subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) q)).symm
  have hsurj_sub : Surjective
      (mfderiv (fiberProductModel EX EY EN) IX
        (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.1) (Φ p)) :=
    (hsub.isSubmersionAt (Φ p)).surjective_mfderiv (by simp)
  have hsurj_Φ : Surjective
      (mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ p) :=
    (hΦ.isInvertible_mfderiv (by simp)).surjective
  have hmd_sub : MDifferentiableAt (fiberProductModel EX EY EN) IX
      (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.1) (Φ p) :=
    ((hsub.isSubmersionAt (Φ p)).contMDiffAt).mdifferentiableAt (by simp)
  have hmd_Φ : MDifferentiableAt (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ p :=
    hΦ.mdifferentiableAt (by simp)
  rw [hcomp_eq, mfderiv_comp p hmd_sub hmd_Φ]
  exact hsurj_sub.comp hsurj_Φ

/-- If `f : X → N` is a `C^∞` submersion, then the second projection `X ×_{f, N, g} Y → Y` is a
`C^∞` submersion. -/
theorem isSubmersion_snd (hf_subm : Manifold.IsSubmersion IX IN ∞ f) :
    Manifold.IsSubmersion (fiberProductModel EX EY EN) IY ∞
      (fun p : TransverseFiberProduct IX IY IN hf hg htrans ↦ p.pair.2) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  have hsub := TauCeti.isSubmersion_snd_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans hf_subm
  let Φ := subtypeDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)
  refine (ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv
    (contMDiff_snd (hf := hf) (hg := hg) (htrans := htrans)) (by simp) fun p ↦ ?_).isSubmersion
  have hΦ : IsLocalDiffeomorphAt (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) ∞ Φ p :=
    (Φ.isLocalDiffeomorph) p
  have hcomp_eq : (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.2) =
      (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.2) ∘ Φ :=
    funext fun q ↦ (congrArg (fun r : {q : X × Y // f q.1 = g q.2} ↦ r.1.2)
      (subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) q)).symm
  have hsurj_sub : Surjective
      (mfderiv (fiberProductModel EX EY EN) IY
        (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.2) (Φ p)) :=
    (hsub.isSubmersionAt (Φ p)).surjective_mfderiv (by simp)
  have hsurj_Φ : Surjective
      (mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ p) :=
    (hΦ.isInvertible_mfderiv (by simp)).surjective
  have hmd_sub : MDifferentiableAt (fiberProductModel EX EY EN) IY
      (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.2) (Φ p) :=
    ((hsub.isSubmersionAt (Φ p)).contMDiffAt).mdifferentiableAt (by simp)
  have hmd_Φ : MDifferentiableAt (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ p :=
    hΦ.mdifferentiableAt (by simp)
  rw [hcomp_eq, mfderiv_comp p hmd_sub hmd_Φ]
  exact hsurj_sub.comp hsurj_Φ

/-- Factor-swap diffeomorphism `X ×_{f, N, g} Y ≃ₘ^∞ Y ×_{g, N, f} X`. -/
def symmDiffeomorph :
    TransverseFiberProduct IX IY IN hf hg htrans ≃ₘ^∞⟮fiberProductModel EX EY EN,
      fiberProductModel EY EX EN⟯
      TransverseFiberProduct IY IX IN hg hf htrans.symm where
  toFun p := ⟨(p.pair.2, p.pair.1), p.eq.symm⟩
  invFun p := ⟨(p.pair.2, p.pair.1), p.eq.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_mk (contMDiff_snd (hf := hf) (hg := hg) (htrans := htrans))
    (contMDiff_fst (hf := hf) (hg := hg) (htrans := htrans)) (fun p ↦ p.eq.symm)
  contMDiff_invFun := contMDiff_mk (contMDiff_snd (hf := hg) (hg := hf) (htrans := htrans.symm))
    (contMDiff_fst (hf := hg) (hg := hf) (htrans := htrans.symm)) (fun p ↦ p.eq.symm)

@[simp] theorem symmDiffeomorph_apply (p : TransverseFiberProduct IX IY IN hf hg htrans) :
    symmDiffeomorph p = ⟨(p.pair.2, p.pair.1), p.eq.symm⟩ := by
  unfold symmDiffeomorph; rfl

@[simp] theorem symmDiffeomorph_symm_apply
    (p : TransverseFiberProduct IY IX IN hg hf htrans.symm) :
    (symmDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)).symm p =
      ⟨(p.pair.2, p.pair.1), p.eq.symm⟩ := by
  unfold symmDiffeomorph; rfl

/-- Functorial diffeomorphism between transverse fiber products induced by diffeomorphisms
`eX : X ≃ₘ^∞ X'` and `eY : Y ≃ₘ^∞ Y'` intertwining the maps to `N`. -/
def mapDiffeomorph
    {EX' HX' X' EY' HY' Y' : Type*}
    [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX'] [TopologicalSpace HX']
    {IX' : ModelWithCorners ℝ EX' HX'} [IX'.Boundaryless]
    [TopologicalSpace X'] [ChartedSpace HX' X'] [IsManifold IX' ∞ X']
    [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [FiniteDimensional ℝ EY'] [TopologicalSpace HY']
    {IY' : ModelWithCorners ℝ EY' HY'} [IY'.Boundaryless]
    [TopologicalSpace Y'] [ChartedSpace HY' Y'] [IsManifold IY' ∞ Y']
    {f' : X' → N} {g' : Y' → N}
    {hf' : ContMDiff IX' IN ∞ f'} {hg' : ContMDiff IY' IN ∞ g'}
    {htrans' : IsTransversePair IX' IY' IN f' g'}
    (eX : X ≃ₘ^∞⟮IX, IX'⟯ X') (eY : Y ≃ₘ^∞⟮IY, IY'⟯ Y')
    (hfx : ∀ x : X, f' (eX x) = f x) (hgy : ∀ y : Y, g' (eY y) = g y) :
    TransverseFiberProduct IX IY IN hf hg htrans ≃ₘ^∞⟮fiberProductModel EX EY EN,
      fiberProductModel EX' EY' EN⟯
      TransverseFiberProduct IX' IY' IN hf' hg' htrans' where
  toFun p := ⟨(eX p.pair.1, eY p.pair.2), by rw [hfx, hgy, p.eq]⟩
  invFun p := ⟨(eX.symm p.pair.1, eY.symm p.pair.2), by
    rw [← hfx, ← hgy, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply, p.eq]⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  contMDiff_toFun := contMDiff_mk
    (eX.contMDiff.comp (contMDiff_fst (hf := hf) (hg := hg) (htrans := htrans)))
    (eY.contMDiff.comp (contMDiff_snd (hf := hf) (hg := hg) (htrans := htrans)))
    (fun p ↦ by dsimp only [Function.comp_apply]; rw [hfx, hgy, p.eq])
  contMDiff_invFun := contMDiff_mk
    (eX.symm.contMDiff.comp (contMDiff_fst (hf := hf') (hg := hg') (htrans := htrans')))
    (eY.symm.contMDiff.comp (contMDiff_snd (hf := hf') (hg := hg') (htrans := htrans')))
    (fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [← hfx, ← hgy, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply, p.eq])

@[simp] theorem mapDiffeomorph_apply
    {EX' HX' X' EY' HY' Y' : Type*}
    [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX'] [TopologicalSpace HX']
    {IX' : ModelWithCorners ℝ EX' HX'} [IX'.Boundaryless]
    [TopologicalSpace X'] [ChartedSpace HX' X'] [IsManifold IX' ∞ X']
    [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [FiniteDimensional ℝ EY'] [TopologicalSpace HY']
    {IY' : ModelWithCorners ℝ EY' HY'} [IY'.Boundaryless]
    [TopologicalSpace Y'] [ChartedSpace HY' Y'] [IsManifold IY' ∞ Y']
    {f' : X' → N} {g' : Y' → N}
    {hf' : ContMDiff IX' IN ∞ f'} {hg' : ContMDiff IY' IN ∞ g'}
    {htrans' : IsTransversePair IX' IY' IN f' g'}
    (eX : X ≃ₘ^∞⟮IX, IX'⟯ X') (eY : Y ≃ₘ^∞⟮IY, IY'⟯ Y')
    (hfx : ∀ x : X, f' (eX x) = f x) (hgy : ∀ y : Y, g' (eY y) = g y)
    (p : TransverseFiberProduct IX IY IN hf hg htrans) :
    (mapDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)
      (hf' := hf') (hg' := hg') (htrans' := htrans') eX eY hfx hgy p).pair =
      (eX p.pair.1, eY p.pair.2) := by
  unfold mapDiffeomorph; rfl

@[simp] theorem mapDiffeomorph_symm_apply
    {EX' HX' X' EY' HY' Y' : Type*}
    [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX'] [TopologicalSpace HX']
    {IX' : ModelWithCorners ℝ EX' HX'} [IX'.Boundaryless]
    [TopologicalSpace X'] [ChartedSpace HX' X'] [IsManifold IX' ∞ X']
    [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [FiniteDimensional ℝ EY'] [TopologicalSpace HY']
    {IY' : ModelWithCorners ℝ EY' HY'} [IY'.Boundaryless]
    [TopologicalSpace Y'] [ChartedSpace HY' Y'] [IsManifold IY' ∞ Y']
    {f' : X' → N} {g' : Y' → N}
    {hf' : ContMDiff IX' IN ∞ f'} {hg' : ContMDiff IY' IN ∞ g'}
    {htrans' : IsTransversePair IX' IY' IN f' g'}
    (eX : X ≃ₘ^∞⟮IX, IX'⟯ X') (eY : Y ≃ₘ^∞⟮IY, IY'⟯ Y')
    (hfx : ∀ x : X, f' (eX x) = f x) (hgy : ∀ y : Y, g' (eY y) = g y)
    (p : TransverseFiberProduct IX' IY' IN hf' hg' htrans') :
    ((mapDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)
      (hf' := hf') (hg' := hg') (htrans' := htrans') eX eY hfx hgy).symm p).pair =
      (eX.symm p.pair.1, eY.symm p.pair.2) := by
  unfold mapDiffeomorph; rfl

/-- Injectivity of the joint projection differential on `TransverseFiberProduct`. -/
theorem eq_zero_of_mfderiv (p : TransverseFiberProduct IX IY IN hf hg htrans)
    (ξ : TangentSpace (fiberProductModel EX EY EN) p)
    (h₁ : mfderiv (fiberProductModel EX EY EN) IX
      (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.1) p ξ = 0)
    (h₂ : mfderiv (fiberProductModel EX EY EN) IY
      (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.2) p ξ = 0) :
    ξ = 0 := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  let Φ := subtypeDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)
  let ζ := mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ p ξ
  have hζ₁ : mfderiv (fiberProductModel EX EY EN) IX
      (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.1) (Φ p) ζ = 0 := by
    have hcomp := mfderiv_comp p
      ((_root_.contMDiff_fst.comp (TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
        (WithTop.coe_le_coe.mpr le_top) hf hg htrans).contMDiff).mdifferentiable (by simp) (Φ p))
      (Φ.contMDiff.mdifferentiable (by simp) p)
    have hid : (_root_.Prod.fst ∘ (Subtype.val : {q : X × Y // f q.1 = g q.2} → X × Y)) ∘ Φ =
        (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.1) :=
      funext fun q ↦ congrArg (fun r : {q : X × Y // f q.1 = g q.2} ↦ r.1.1)
        (subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) q)
    rw [hid] at hcomp
    have hcomp_apply := congrArg (fun L ↦ L ξ) hcomp
    exact hcomp_apply.symm.trans h₁
  have hζ₂ : mfderiv (fiberProductModel EX EY EN) IY
      (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.2) (Φ p) ζ = 0 := by
    have hcomp := mfderiv_comp p
      ((_root_.contMDiff_snd.comp (TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
        (WithTop.coe_le_coe.mpr le_top) hf hg htrans).contMDiff).mdifferentiable (by simp) (Φ p))
      (Φ.contMDiff.mdifferentiable (by simp) p)
    have hid : (_root_.Prod.snd ∘ (Subtype.val : {q : X × Y // f q.1 = g q.2} → X × Y)) ∘ Φ =
        (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.2) :=
      funext fun q ↦ congrArg (fun r : {q : X × Y // f q.1 = g q.2} ↦ r.1.2)
        (subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) q)
    rw [hid] at hcomp
    have hcomp_apply := congrArg (fun L ↦ L ξ) hcomp
    exact hcomp_apply.symm.trans h₂
  have hζ0 := TauCeti.eq_zero_of_mfderiv_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans (Φ p) ζ hζ₁ hζ₂
  have hsymm := Φ.mfderiv_symm_apply_mfderiv_apply (by simp) p ξ
  rw [← hsymm]
  change mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ.symm (Φ p) ζ = 0
  rw [hζ0, map_zero]

private theorem exists_mfderiv_eq_aux
    (p : TransverseFiberProduct IX IY IN hf hg htrans)
    (q : {q : X × Y // f q.1 = g q.2}) (hq : q.1 = p.pair)
    (u : TangentSpace IX p.pair.1) (w : TangentSpace IY p.pair.2)
    (huw : mfderiv IX IN f p.pair.1 u =
      tangentSpaceCast IN (g p.pair.2) (f p.pair.1) (mfderiv IY IN g p.pair.2 w)) :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) hf hg htrans
    ∃ ζ : TangentSpace (fiberProductModel EX EY EN) q,
      tangentSpaceCast IX q.1.1 p.pair.1
        (mfderiv (fiberProductModel EX EY EN) IX
          (fun r : {r : X × Y // f r.1 = g r.2} ↦ r.1.1) q ζ) = u ∧
      tangentSpaceCast IY q.1.2 p.pair.2
        (mfderiv (fiberProductModel EX EY EN) IY
          (fun r : {r : X × Y // f r.1 = g r.2} ↦ r.1.2) q ζ) = w := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  rcases p with ⟨⟨x, y⟩, hxy⟩
  rcases q with ⟨⟨x', y'⟩, hxy'⟩
  dsimp only at hq
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hq
  obtain ⟨ζ, h₁, h₂⟩ := TauCeti.exists_mfderiv_eq_of_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans ⟨(x', y'), hxy'⟩ u w huw
  exact ⟨ζ, h₁, h₂⟩

/-- Surjectivity onto matching pairs of tangent vectors: every `(u, w) ∈ T_x X × T_y Y` with
`df_x(u) = dg_y(w)` lifts to a tangent vector `ξ ∈ T_{(x, y)} (X ×_{f, N, g} Y)`. -/
theorem exists_mfderiv_eq (p : TransverseFiberProduct IX IY IN hf hg htrans)
    (u : TangentSpace IX p.pair.1) (w : TangentSpace IY p.pair.2)
    (huw : mfderiv IX IN f p.pair.1 u =
      tangentSpaceCast IN (g p.pair.2) (f p.pair.1) (mfderiv IY IN g p.pair.2 w)) :
    ∃ ξ : TangentSpace (fiberProductModel EX EY EN) p,
      mfderiv (fiberProductModel EX EY EN) IX
        (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.1) p ξ = u ∧
      mfderiv (fiberProductModel EX EY EN) IY
        (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.2) p ξ = w := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) hf hg htrans
  have _ := subtype_isManifold (hf := hf) (hg := hg) (htrans := htrans)
  let Φ := subtypeDiffeomorph (hf := hf) (hg := hg) (htrans := htrans)
  have hΦp : (Φ p).1 = p.pair :=
    congrArg Subtype.val (subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) p)
  obtain ⟨ζ, hζ₁, hζ₂⟩ := exists_mfderiv_eq_aux p (Φ p) hΦp u w huw
  refine ⟨mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ.symm (Φ p) ζ,
    ?_, ?_⟩
  · have hcomp := mfderiv_comp (Φ p)
      ((contMDiff_fst (hf := hf) (hg := hg) (htrans := htrans)).mdifferentiable (by simp)
        (Φ.symm (Φ p)))
      (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ p))
    have hid : (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.1) ∘ Φ.symm =
        fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.1 := by
      funext q
      have hq := subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) (Φ.symm q)
      rw [Diffeomorph.apply_symm_apply] at hq
      exact (congrArg (fun r : {q : X × Y // f q.1 = g q.2} ↦ r.1.1) hq).symm
    rw [hid, Diffeomorph.symm_apply_apply] at hcomp
    have hfst := congrArg (fun L ↦ L ζ) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at hfst
    have hp1 : (Φ p).1.1 = p.pair.1 := congrArg Prod.fst hΦp
    have hself : tangentSpaceCast IX p.pair.1 p.pair.1
        (mfderiv (fiberProductModel EX EY EN) IX
          (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.1) p
          (mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ.symm (Φ p) ζ)) =
        tangentSpaceCast IX (Φ p).1.1 p.pair.1
          (mfderiv (fiberProductModel EX EY EN) IX
            (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.1) (Φ p) ζ) := by
      have hrew : ∀ {a b : X} (hab : a = b) (v : TangentSpace IX a) (v' : TangentSpace IX b),
          v' = v → tangentSpaceCast IX b b v' = tangentSpaceCast IX a b v := by
        rintro a _ rfl v v' rfl; rfl
      exact hrew hp1 _ _ hfst.symm
    exact hself.trans hζ₁
  · have hcomp := mfderiv_comp (Φ p)
      ((contMDiff_snd (hf := hf) (hg := hg) (htrans := htrans)).mdifferentiable (by simp)
        (Φ.symm (Φ p)))
      (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ p))
    have hid : (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.2) ∘ Φ.symm =
        fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.2 := by
      funext q
      have hq := subtypeDiffeomorph_apply (hf := hf) (hg := hg) (htrans := htrans) (Φ.symm q)
      rw [Diffeomorph.apply_symm_apply] at hq
      exact (congrArg (fun r : {q : X × Y // f q.1 = g q.2} ↦ r.1.2) hq).symm
    rw [hid, Diffeomorph.symm_apply_apply] at hcomp
    have hsnd := congrArg (fun L ↦ L ζ) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at hsnd
    have hp2 : (Φ p).1.2 = p.pair.2 := congrArg Prod.snd hΦp
    have hself : tangentSpaceCast IY p.pair.2 p.pair.2
        (mfderiv (fiberProductModel EX EY EN) IY
          (fun q : TransverseFiberProduct IX IY IN hf hg htrans ↦ q.pair.2) p
          (mfderiv (fiberProductModel EX EY EN) (fiberProductModel EX EY EN) Φ.symm (Φ p) ζ)) =
        tangentSpaceCast IY (Φ p).1.2 p.pair.2
          (mfderiv (fiberProductModel EX EY EN) IY
            (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.1.2) (Φ p) ζ) := by
      have hrew : ∀ {a b : Y} (hab : a = b) (v : TangentSpace IY a) (v' : TangentSpace IY b),
          v' = v → tangentSpaceCast IY b b v' = tangentSpaceCast IY a b v := by
        rintro a _ rfl v v' rfl; rfl
      exact hrew hp2 _ _ hsnd.symm
    exact hself.trans hζ₂

/-- If `X ×_{f, N, g} Y` is nonempty, then `finrank ℝ EN ≤ finrank ℝ EX + finrank ℝ EY`. -/
theorem finrank_le_add_of_nonempty (p : TransverseFiberProduct IX IY IN hf hg htrans) :
    Module.finrank ℝ EN ≤ Module.finrank ℝ EX + Module.finrank ℝ EY := by
  have ht := htrans p.pair p.eq
  let φ : (TangentSpace IX p.pair.1 × TangentSpace IY p.pair.2) →ₗ[ℝ]
      TangentSpace IN (f p.pair.1) :=
    (mfderiv IX IN f p.pair.1).toLinearMap.comp (LinearMap.fst ℝ _ _) +
      (((tangentSpaceCast IN (g p.pair.2) (f p.pair.1)).toContinuousLinearMap).comp
        (mfderiv IY IN g p.pair.2)).toLinearMap.comp (LinearMap.snd ℝ _ _)
  have hsurj : Surjective φ := by
    intro w
    rw [Submodule.eq_top_iff'] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (ht w)
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨(u, v), hab⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod] at hle
  exact hle

end ManifoldStructure

end TransverseFiberProduct

end PaperLib.Manifold

end
