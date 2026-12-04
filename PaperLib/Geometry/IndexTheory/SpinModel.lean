/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import PaperLib.Geometry.IndexTheory.InteriorModel
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Self-Modelled Reduction for Chiral Spin Dirac Operators

Lifts untwisted chiral Spin Dirac pairs `(Dpos, Dneg)` from a closed boundaryless oriented
Riemannian manifold `(M, g, o)` modelled on an arbitrary `ModelWithCorners ℝ E H` to its
self-modelled copy `InteriorCopy I M` over `𝓘(ℝ, E)` via pullback vector bundles, reducing
`atiyahSinger_spin_dirac_index` to nonempty closed manifolds modelled on `𝓘(ℝ, E)`.

## Main declarations

- `TauCeti.RiemannianIsometry.integral_aHatDensity_eq`: invariance of the `Â`-genus integral
  under orientation-preserving Riemannian isometries.
- `TauCeti.spin_dirac_of_modelWithCornersSelf`: reduction of `atiyahSinger_spin_dirac_index` to
  nonempty closed manifolds modelled on `𝓘(ℝ, E)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle MeasureTheory Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold

open TauCeti

namespace TauCeti.RiemannianIsometry



/-- An orientation-preserving Riemannian isometry preserves the Atiyah–Singer `Â`-genus
integral. -/
theorem integral_aHatDensity_eq
    {E H M H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ E (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {k : ℕ} (hdim : finrank ℝ E = 4 * k)
    (oM : Manifold.Orientation I M (Fin (4 * k))) (oN : Manifold.Orientation J N (Fin (4 * k)))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x) :
    ∫ y, aHatDensity J N k hdim oN y ∂riemannianVolume J N =
      ∫ x, aHatDensity I M k hdim oM x ∂riemannianVolume I M := by
  let e : M ≃ᵐ N := Φ.toDiffeomorph.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (riemannianVolume I M) (riemannianVolume J N) :=
    Φ.measurePreserving_riemannianVolume
  rw [← hmp.integral_comp' (fun y ↦ aHatDensity J N k hdim oN y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change aHatDensity J N k hdim oN (Φ x) = aHatDensity I M k hdim oM x
  rw [aHatDensity_def, aHatDensity_def]
  exact Φ.chernWeilGenusDensity_map hdim hdim oM oN hΦ (aHatSeries ℚ) x

end TauCeti.RiemannianIsometry

namespace IndexTheory

section DependentCastHelpers

private theorem cast_congrArg_add {M : Type*} {S : M → Type*} [∀ x, Add (S x)]
    {x₀ x₁ : M} (h : x₀ = x₁) (a b : S x₀) :
    cast (congrArg S h) (a + b) = cast (congrArg S h) a + cast (congrArg S h) b := by
  subst h; rfl

private theorem cast_congrArg_smul {𝕜 M : Type*} {S : M → Type*} [∀ x, SMul 𝕜 (S x)]
    {x₀ x₁ : M} (h : x₀ = x₁) (c : 𝕜) (a : S x₀) :
    cast (congrArg S h) (c • a) = c • cast (congrArg S h) a := by
  subst h; rfl

private theorem cast_congrArg_apply {M : Type*} {S : M → Type*} (σ : ∀ x, S x)
    {x₀ x₁ : M} (h : x₀ = x₁) :
    cast (congrArg S h) (σ x₀) = σ x₁ := by
  subst h; rfl

private theorem heq_of_eq_arg {α : Type*} {P : α → Type*} (f : ∀ a, P a)
    {a b : α} (h : a = b) :
    HEq (f a) (f b) := by
  subst h; rfl

end DependentCastHelpers

universe u uE uH uFp uSp uFn uSn

section SpinPullHelpers

variable {E : Type uE} {H : Type uH}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]

private def isoContMDiffMap (I : ModelWithCorners ℝ E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    C^∞⟮𝓘(ℝ, E), InteriorCopy I M; I, M⟯ :=
  ⟨⇑(InteriorCopy.riemannianIsometry I (M := M)),
    (InteriorCopy.riemannianIsometry I (M := M)).contMDiff⟩

private def isoInvContMDiffMap (I : ModelWithCorners ℝ E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] :
    C^∞⟮I, M; 𝓘(ℝ, E), InteriorCopy I M⟯ :=
  ⟨⇑(InteriorCopy.diffeomorph I (M := M)),
    (InteriorCopy.diffeomorph I (M := M)).contMDiff⟩

variable {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [IsManifold I ∞ M]

private theorem isoContMDiffMap_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (y : InteriorCopy I M) :
    isoContMDiffMap I M y = y.ofInteriorCopy :=
  congrFun (InteriorCopy.coe_riemannianIsometry I (M := M)) y

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem isoInvContMDiffMap_apply (x : M) :
    isoInvContMDiffMap I M x = ⟨x⟩ :=
  congrFun (InteriorCopy.coe_diffeomorph I (M := M)) x

private theorem isoContMDiffMap_comp_symm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) :
    isoContMDiffMap I M (isoInvContMDiffMap I M x) = x := by
  rw [isoInvContMDiffMap_apply, isoContMDiffMap_apply]

private theorem isoInvContMDiffMap_comp
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (y : InteriorCopy I M) :
    isoInvContMDiffMap I M (isoContMDiffMap I M y) = y := by
  rw [isoContMDiffMap_apply, isoInvContMDiffMap_apply]

private theorem isoContMDiffMap_inner_mfderiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (y : InteriorCopy I M) (v w : TangentSpace 𝓘(ℝ, E) y) :
    ⟪mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y v,
        mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (InteriorCopy.riemannianIsometry I (M := M)).inner_mfderiv y v w

private def isoMfderivEquiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (y : InteriorCopy I M) :
    TangentSpace 𝓘(ℝ, E) y ≃ₗᵢ[ℝ] TangentSpace I (isoContMDiffMap I M y) :=
  (InteriorCopy.riemannianIsometry I (M := M)).mfderivToLinearIsometryEquiv y

private theorem isoMfderivEquiv_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (y : InteriorCopy I M) (v : TangentSpace 𝓘(ℝ, E) y) :
    isoMfderivEquiv (I := I) (M := M) y v = mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y v :=
  (InteriorCopy.riemannianIsometry I (M := M)).mfderivToLinearIsometryEquiv_apply y v

end SpinPullHelpers

section SpinPullback

variable {E : Type uE} {H : Type uH}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]

private def SpinPull (I : ModelWithCorners ℝ E H) {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : M → Type*) (y : InteriorCopy I M) : Type _ :=
  S (isoContMDiffMap I M y)

variable {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section SpinPullInstances

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
  [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]

private instance instNormedAddCommGroupSpinPull (y : InteriorCopy I M) :
    NormedAddCommGroup (SpinPull I S y) :=
  inferInstanceAs (NormedAddCommGroup (S (isoContMDiffMap I M y)))

private instance instInnerProductSpaceSpinPull (y : InteriorCopy I M) :
    InnerProductSpace ℂ (SpinPull I S y) :=
  inferInstanceAs (InnerProductSpace ℂ (S (isoContMDiffMap I M y)))

private instance instIsScalarTowerSpinPull (y : InteriorCopy I M) :
    IsScalarTower ℝ ℂ (SpinPull I S y) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (S (isoContMDiffMap I M y)))

private instance instContinuousSMulRealSpinPull (y : InteriorCopy I M) :
    ContinuousSMul ℝ (SpinPull I S y) :=
  inferInstanceAs (ContinuousSMul ℝ (S (isoContMDiffMap I M y)))

private instance instTopologicalSpaceTotalSpaceSpinPull :
    TopologicalSpace (TotalSpace F (SpinPull I S)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace F
    ((isoContMDiffMap I M : InteriorCopy I M → M) *ᵖ S)))

private instance instFiberBundleSpinPull : FiberBundle F (SpinPull I S) :=
  let fb := (inferInstance : FiberBundle F
    ((isoContMDiffMap I M : InteriorCopy I M → M) *ᵖ S))
  { totalSpaceMk_isInducing' := fun x ↦ ⟨(fb.totalSpaceMk_isInducing' x).eq_induced⟩
    trivializationAtlas' := fb.trivializationAtlas'
    trivializationAt' := fb.trivializationAt'
    mem_baseSet_trivializationAt' := fb.mem_baseSet_trivializationAt'
    trivialization_mem_atlas' := fb.trivialization_mem_atlas' }

private instance instVectorBundleRealSpinPull : VectorBundle ℝ F (SpinPull I S) :=
  let vb := (inferInstance : VectorBundle ℝ F
    ((isoContMDiffMap I M : InteriorCopy I M → M) *ᵖ S))
  { trivialization_linear' := vb.trivialization_linear'
    continuousOn_coordChange' := vb.continuousOn_coordChange' }

private instance instVectorBundleComplexSpinPull : VectorBundle ℂ F (SpinPull I S) :=
  let vb := (inferInstance : VectorBundle ℂ F
    ((isoContMDiffMap I M : InteriorCopy I M → M) *ᵖ S))
  { trivialization_linear' := vb.trivialization_linear'
    continuousOn_coordChange' := vb.continuousOn_coordChange' }

private instance instContMDiffVectorBundleSpinPull :
    ContMDiffVectorBundle ∞ F (SpinPull I S) 𝓘(ℝ, E) :=
  let cb := (inferInstance : ContMDiffVectorBundle ∞ F
    ((isoContMDiffMap I M : InteriorCopy I M → M) *ᵖ S) 𝓘(ℝ, E))
  { contMDiffOn_coordChangeL := cb.contMDiffOn_coordChangeL }

end SpinPullInstances

private def sectionDown {S : M → Type*}
    (s' : Π y : InteriorCopy I M, SpinPull I S y) (x : M) : S x :=
  cast (congrArg S (isoContMDiffMap_comp_symm (I := I) (M := M) x))
    (s' (isoInvContMDiffMap I M x))

private theorem sectionDown_apply {S : M → Type*}
    (s' : Π y : InteriorCopy I M, SpinPull I S y) (y : InteriorCopy I M) :
    sectionDown s' (isoContMDiffMap I M y) = s' y :=
  eq_of_heq ((cast_heq _ _).trans (heq_of_eq_arg s' (isoInvContMDiffMap_comp (I := I) (M := M) y)))

private theorem sectionDown_add {S : M → Type*} [∀ x, NormedAddCommGroup (S x)]
    (s₁' s₂' : Π y : InteriorCopy I M, SpinPull I S y) :
    sectionDown (fun y ↦ s₁' y + s₂' y) = sectionDown s₁' + sectionDown s₂' := by
  funext x
  exact cast_congrArg_add (isoContMDiffMap_comp_symm (I := I) (M := M) x) _ _

private theorem sectionDown_smul {S : M → Type*}
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    (c : ℂ) (s' : Π y : InteriorCopy I M, SpinPull I S y) :
    sectionDown (fun y ↦ c • s' y) = c • sectionDown s' := by
  funext x
  exact cast_congrArg_smul (isoContMDiffMap_comp_symm (I := I) (M := M) x) c _

private theorem sectionDown_fun_smul {S : M → Type*}
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    (g : M → ℝ) (s' : Π y : InteriorCopy I M, SpinPull I S y) :
    sectionDown (fun y ↦ g (isoContMDiffMap I M y) • s' y) = g • sectionDown s' := by
  funext x
  dsimp only [sectionDown, Pi.smul_apply']
  let a : S (isoContMDiffMap I M (isoInvContMDiffMap I M x)) :=
    s' (isoInvContMDiffMap I M x)
  change cast (congrArg S (isoContMDiffMap_comp_symm (I := I) (M := M) x))
    (g (isoContMDiffMap I M (isoInvContMDiffMap I M x)) • a) =
    g x • cast (congrArg S (isoContMDiffMap_comp_symm (I := I) (M := M) x)) a
  rw [cast_congrArg_smul (isoContMDiffMap_comp_symm (I := I) (M := M) x)]
  congr 1
  exact congrArg g (isoContMDiffMap_comp_symm (I := I) (M := M) x)

private theorem sectionDown_pull (S : M → Type*) (s : Π x : M, S x) :
    sectionDown (I := I) (S := S) (fun y ↦ s (isoContMDiffMap I M y)) = s := by
  funext x
  exact cast_congrArg_apply s (isoContMDiffMap_comp_symm (I := I) (M := M) x)

private theorem contMDiff_sectionDown {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)]
    [FiberBundle F S]
    {s' : Π y : InteriorCopy I M, SpinPull I S y}
    (hs' : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun y : InteriorCopy I M ↦ TotalSpace.mk' F y (s' y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x : M ↦ TotalSpace.mk' F x (sectionDown s' x)) := by
  let f := isoContMDiffMap I M
  let d := isoInvContMDiffMap I M
  have hs'pb : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun y : InteriorCopy I M ↦
        TotalSpace.mk' F (E := (f : InteriorCopy I M → M) *ᵖ S) y (s' y)) := hs'
  have hcd := (Bundle.Pullback.contMDiff_lift f f.contMDiff).comp (hs'pb.comp d.contMDiff)
  refine hcd.congr fun x ↦ ?_
  have hfst : x = f (d x) := (isoContMDiffMap_comp_symm (I := I) (M := M) x).symm
  have hsnd : HEq (sectionDown s' x) (s' (d x)) :=
    cast_heq (congrArg S (isoContMDiffMap_comp_symm (I := I) (M := M) x)) (s' (d x))
  exact TotalSpace.ext hfst hsnd

private theorem mdifferentiableAt_sectionDown {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)]
    [FiberBundle F S]
    {s' : Π y : InteriorCopy I M, SpinPull I S y} {y : InteriorCopy I M}
    (hs' : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun z : InteriorCopy I M ↦ TotalSpace.mk' F z (s' z)) y) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x : M ↦ TotalSpace.mk' F x (sectionDown s' x)) (isoContMDiffMap I M y) := by
  let f := isoContMDiffMap I M
  let d := isoInvContMDiffMap I M
  have hd : MDifferentiableAt I 𝓘(ℝ, E) d (f y) :=
    d.contMDiff.mdifferentiable (by simp) (f y)
  have hs'pb : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun z : InteriorCopy I M ↦
        TotalSpace.mk' F (E := (f : InteriorCopy I M → M) *ᵖ S) z (s' z)) (d (f y)) := by
    change MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun z : InteriorCopy I M ↦ TotalSpace.mk' F z (s' z)) (d (f y))
    rwa [isoInvContMDiffMap_comp (I := I) (M := M) y]
  have hlift : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
      (Pullback.lift f :
        TotalSpace F ((f : InteriorCopy I M → M) *ᵖ S) → TotalSpace F S)
      (TotalSpace.mk' F (E := (f : InteriorCopy I M → M) *ᵖ S) (d (f y)) (s' (d (f y)))) :=
    (Bundle.Pullback.contMDiff_lift f f.contMDiff).mdifferentiable (by simp) _
  have hcomp := hlift.comp (f y) (hs'pb.comp (f y) hd)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  have hfst : x = f (d x) := (isoContMDiffMap_comp_symm (I := I) (M := M) x).symm
  have hsnd : HEq (sectionDown s' x) (s' (d x)) :=
    cast_heq (congrArg S (isoContMDiffMap_comp_symm (I := I) (M := M) x)) (s' (d x))
  exact TotalSpace.ext hfst hsnd

private def spinPullSection
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S] :
    Cₛ^∞⟮I; F, S⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, E); F, SpinPull I S⟯ where
  toFun s :=
    { toFun := fun y ↦ s (isoContMDiffMap I M y)
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
          (fun y : InteriorCopy I M ↦
            TotalSpace.mk' F (E := (isoContMDiffMap I M : InteriorCopy I M → M) *ᵖ S)
              y (s (isoContMDiffMap I M y)))
        rw [Bundle.Pullback.contMDiff_iff (isoContMDiffMap I M)
          (isoContMDiffMap I M).contMDiff]
        exact ⟨contMDiff_id, s.contMDiff.comp (isoContMDiffMap I M).contMDiff⟩ }
  invFun s' :=
    { toFun := sectionDown s'
      contMDiff_toFun := contMDiff_sectionDown s'.contMDiff }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv s := by
    ext x
    exact congrFun (sectionDown_pull S s) x
  right_inv s' := by
    ext y
    exact sectionDown_apply s' y

private theorem spinPullSection_smul
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
    (g : C^∞⟮𝓘(ℝ, E), InteriorCopy I M; ℝ⟯) (s : Cₛ^∞⟮I; F, S⟯) :
    spinPullSection (I := I) (F := F) (S := S) (g.comp (isoInvContMDiffMap I M) • s) =
      g • spinPullSection (I := I) (F := F) (S := S) s := by
  ext y
  rw [ContMDiffSection.smul_apply]
  change (g.comp (isoInvContMDiffMap I M) • s) (isoContMDiffMap I M y) =
    g y • s (isoContMDiffMap I M y)
  rw [ContMDiffSection.smul_apply, ContMDiffMap.comp_apply,
    isoInvContMDiffMap_comp (I := I) (M := M)]

private def pullDiffOp
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    {S₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ S₁)]
    [∀ x, NormedAddCommGroup (S₁ x)] [∀ x, InnerProductSpace ℂ (S₁ x)]
    [FiberBundle F₁ S₁] [VectorBundle ℝ F₁ S₁] [VectorBundle ℂ F₁ S₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {S₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ S₂)]
    [∀ x, NormedAddCommGroup (S₂ x)] [∀ x, InnerProductSpace ℂ (S₂ x)]
    [FiberBundle F₂ S₂] [VectorBundle ℝ F₂ S₂] [VectorBundle ℂ F₂ S₂]
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₁, S₁⟯ Cₛ^∞⟮I; F₂, S₂⟯ 1) :
    differentialOperators ℝ C^∞⟮𝓘(ℝ, E), InteriorCopy I M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, E); F₁, SpinPull I S₁⟯
      Cₛ^∞⟮𝓘(ℝ, E); F₂, SpinPull I S₂⟯ 1 := by
  let d := isoInvContMDiffMap I M
  let e₁ := spinPullSection (I := I) (F := F₁) (S := S₁)
  let e₂ := spinPullSection (I := I) (F := F₂) (S := S₂)
  let L : Cₛ^∞⟮𝓘(ℝ, E); F₁, SpinPull I S₁⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, E); F₂, SpinPull I S₂⟯ :=
    (e₂.toLinearMap.restrictScalars ℝ).comp (D.1.comp (e₁.symm.toLinearMap.restrictScalars ℝ))
  refine ⟨L, (mem_differentialOperators_succ_iff ..).2 fun g ↦
    (mem_differentialOperators_zero_iff ..).2 fun h ψ' ↦ ?_⟩
  let g₀ : C^∞⟮I, M; ℝ⟯ := g.comp d
  let h₀ : C^∞⟮I, M; ℝ⟯ := h.comp d
  have hpull_smul : ∀ (k₀ : C^∞⟮𝓘(ℝ, E), InteriorCopy I M; ℝ⟯)
      (u : Cₛ^∞⟮𝓘(ℝ, E); F₁, SpinPull I S₁⟯),
      e₁.symm (k₀ • u) = (k₀.comp d) • e₁.symm u := fun k₀ u ↦ by
    apply e₁.injective
    rw [e₁.apply_symm_apply, spinPullSection_smul k₀ (e₁.symm u), e₁.apply_symm_apply]
  have he₂_smul : ∀ (k₀ : C^∞⟮𝓘(ℝ, E), InteriorCopy I M; ℝ⟯)
      (v : Cₛ^∞⟮I; F₂, S₂⟯),
      e₂ ((k₀.comp d) • v) = k₀ • e₂ v := spinPullSection_smul
  have hsmul_comm : ∀ u, smulCommutator ℝ g L u = e₂ (smulCommutator ℝ g₀ D.1 (e₁.symm u)) :=
    fun u ↦ by
      rw [smulCommutator_apply_apply, smulCommutator_apply_apply, map_sub]
      dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.restrictScalars_apply]
      rw [hpull_smul g u, he₂_smul g (D.1 (e₁.symm u))]
  rw [hsmul_comm (h • ψ'), hsmul_comm ψ', hpull_smul h ψ',
    (mem_differentialOperators_zero_iff ..).1
      ((mem_differentialOperators_succ_iff ..).1 D.2 g₀) h₀ (e₁.symm ψ'),
    he₂_smul h (smulCommutator ℝ g₀ D.1 (e₁.symm ψ'))]

private theorem pullDiffOp_apply
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    {S₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ S₁)]
    [∀ x, NormedAddCommGroup (S₁ x)] [∀ x, InnerProductSpace ℂ (S₁ x)]
    [FiberBundle F₁ S₁] [VectorBundle ℝ F₁ S₁] [VectorBundle ℂ F₁ S₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {S₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ S₂)]
    [∀ x, NormedAddCommGroup (S₂ x)] [∀ x, InnerProductSpace ℂ (S₂ x)]
    [FiberBundle F₂ S₂] [VectorBundle ℝ F₂ S₂] [VectorBundle ℂ F₂ S₂]
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₁, S₁⟯ Cₛ^∞⟮I; F₂, S₂⟯ 1)
    (ψ' : Cₛ^∞⟮𝓘(ℝ, E); F₁, SpinPull I S₁⟯) :
    (pullDiffOp D).1 ψ' =
      spinPullSection (I := I) (F := F₂) (S := S₂)
        (D.1 ((spinPullSection (I := I) (F := F₁) (S := S₁)).symm ψ')) :=
  rfl

section T2SpinPullback

variable [T2Space M]

private theorem tangentPrincipalSymbol_pullDiffOp
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [FiniteDimensional ℂ F₁]
    {S₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ S₁)]
    [∀ x, NormedAddCommGroup (S₁ x)] [∀ x, InnerProductSpace ℂ (S₁ x)]
    [FiberBundle F₁ S₁] [VectorBundle ℝ F₁ S₁] [VectorBundle ℂ F₁ S₁]
    [ContMDiffVectorBundle ∞ F₁ S₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [FiniteDimensional ℂ F₂]
    {S₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ S₂)]
    [∀ x, NormedAddCommGroup (S₂ x)] [∀ x, InnerProductSpace ℂ (S₂ x)]
    [FiberBundle F₂ S₂] [VectorBundle ℝ F₂ S₂] [VectorBundle ℂ F₂ S₂]
    [ContMDiffVectorBundle ∞ F₂ S₂ I]
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₁, S₁⟯ Cₛ^∞⟮I; F₂, S₂⟯ 1)
    (y : InteriorCopy I M) (v : TangentSpace 𝓘(ℝ, E) y) (u : SpinPull I S₁ y) :
    tangentPrincipalSymbol 𝓘(ℝ, E) F₁ _ F₂ _ (pullDiffOp D) y
        BoundarylessManifold.isInteriorPoint v u =
      tangentPrincipalSymbol I F₁ S₁ F₂ S₂ D (isoContMDiffMap I M y)
        BoundarylessManifold.isInteriorPoint (mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y v) u := by
  let f := isoContMDiffMap I M
  let d := isoInvContMDiffMap I M
  let e₁ := spinPullSection (I := I) (F := F₁) (S := S₁)
  let e₂ := spinPullSection (I := I) (F := F₂) (S := S₂)
  let ξ₀ : TangentSpace I (f y) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (TangentSpace I (f y)) (mfderiv 𝓘(ℝ, E) I f y v)
  obtain ⟨g₀, hg₀⟩ := (smoothVanishingIdeal I (f y)).toCotangent_surjective
    ((smoothCotangentEquiv BoundarylessManifold.isInteriorPoint).symm ξ₀)
  have hg₀_zero : g₀.1 (f y) = 0 := mem_smoothVanishingIdeal_iff.mp g₀.2
  have hg₀_mfderiv : mfderiv I 𝓘(ℝ, ℝ) g₀.1 (f y) = ξ₀ := by
    ext w
    rw [← mvfderiv_apply_eq_mfderiv_apply g₀.1 (f y) w,
      ← smoothCotangentEquiv_toCotangent BoundarylessManifold.isInteriorPoint g₀,
      hg₀, LinearEquiv.apply_symm_apply]
    rfl
  let g : C^∞⟮𝓘(ℝ, E), InteriorCopy I M; ℝ⟯ := g₀.1.comp f
  have hg_zero : g y = 0 := hg₀_zero
  have hg_mfderiv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y =
      InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) y) v := by
    ext w
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) y
      (g₀.1.contMDiff.mdifferentiable (by simp) (f y))
      (f.contMDiff.mdifferentiable (by simp) y)
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (g₀.1 ∘ f) y) w = _
    have h1 : (mfderiv I 𝓘(ℝ, ℝ) g₀.1 (f y)) (mfderiv 𝓘(ℝ, E) I f y w) =
        ξ₀ (mfderiv 𝓘(ℝ, E) I f y w) :=
      congrArg (fun L : TangentSpace I (f y) →L[ℝ] ℝ ↦ L (mfderiv 𝓘(ℝ, E) I f y w)) hg₀_mfderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, h1]
    simp only [ξ₀, InnerProductSpace.toDual_apply_apply]
    exact isoContMDiffMap_inner_mfderiv y v w
  obtain ⟨s', hs', hs'y⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) F₁ ∞ u
  let ψ' : Cₛ^∞⟮𝓘(ℝ, E); F₁, SpinPull I S₁⟯ := ⟨s', hs'⟩
  have hψ'y : ψ' y = u := hs'y
  have hg_comp : g.comp d = g₀.1 := by
    ext x
    change g₀.1 (f (d x)) = g₀.1 x
    rw [isoContMDiffMap_comp_symm (I := I) (M := M)]
  have hpull_smul : e₁.symm (g • ψ') = g₀.1 • e₁.symm ψ' := by
    apply e₁.injective
    rw [e₁.apply_symm_apply, ← hg_comp, spinPullSection_smul g (e₁.symm ψ'),
      e₁.apply_symm_apply]
  rw [tangentPrincipalSymbol_def, ← hg_mfderiv, ← hψ'y,
    bundlePrincipalSymbol_one_mfderiv 𝓘(ℝ, E) F₁ _ F₂ _ (pullDiffOp D) y
      BoundarylessManifold.isInteriorPoint g hg_zero ψ',
    pullDiffOp_apply, pullDiffOp_apply, hpull_smul]
  have he₁_fy : (e₁.symm ψ') (f y) = u := by
    change sectionDown ψ' (f y) = u
    rw [sectionDown_apply ψ' y, hψ'y]
  have hfg : g y = g₀.1 (f y) := rfl
  have hsub : (e₂ (D.1 (g₀.1 • e₁.symm ψ')) - g • e₂ (D.1 (e₁.symm ψ'))) y =
      (D.1 (g₀.1 • e₁.symm ψ') - g₀.1 • D.1 (e₁.symm ψ')) (f y) := by
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply]
    change (D.1 (g₀.1 • e₁.symm ψ')) (f y) - g y • (D.1 (e₁.symm ψ')) (f y) =
      (D.1 (g₀.1 • e₁.symm ψ')) (f y) - g₀.1 (f y) • (D.1 (e₁.symm ψ')) (f y)
    rw [hfg]
  have hsym := bundlePrincipalSymbol_one_mfderiv I F₁ S₁ F₂ S₂ D (f y)
    BoundarylessManifold.isInteriorPoint g₀.1 hg₀_zero (e₁.symm ψ')
  refine hsub.trans ?_
  rw [← hsym, he₁_fy, hg₀_mfderiv, hψ'y, tangentPrincipalSymbol_def]

private theorem isChiralDiracSymbolPair_pullDiffOp
    {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
    {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
    [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
    [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
    [ContMDiffVectorBundle ∞ Fpos Spos I]
    {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
    {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
    [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
    [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
    [ContMDiffVectorBundle ∞ Fneg Sneg I]
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1)
    (hSym : ∀ x : M, IsChiralDiracSymbolPair
      (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x BoundarylessManifold.isInteriorPoint)
      (-(tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x BoundarylessManifold.isInteriorPoint)))
    (y : InteriorCopy I M) :
    IsChiralDiracSymbolPair
      (tangentPrincipalSymbol 𝓘(ℝ, E) Fpos _ Fneg _ (pullDiffOp Dpos) y
        BoundarylessManifold.isInteriorPoint)
      (-(tangentPrincipalSymbol 𝓘(ℝ, E) Fneg _ Fpos _ (pullDiffOp Dneg) y
        BoundarylessManifold.isInteriorPoint)) := by
  let f := isoContMDiffMap I M
  have hnorm : ∀ v : TangentSpace 𝓘(ℝ, E) y, ‖mfderiv 𝓘(ℝ, E) I f y v‖ = ‖v‖ := fun v ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    exact isoContMDiffMap_inner_mfderiv y v v
  have hSymFy := (isChiralDiracSymbolPair_iff
    (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y) BoundarylessManifold.isInteriorPoint)
    (-(tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
      BoundarylessManifold.isInteriorPoint))).mp (hSym (f y))
  rw [isChiralDiracSymbolPair_iff]
  constructor <;> intro v <;> ext u
  · have h := LinearMap.ext_iff.mp (hSymFy.1 (mfderiv 𝓘(ℝ, E) I f y v)) u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hnorm v] at h ⊢
    let w : SpinPull I Sneg y :=
      tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y) BoundarylessManifold.isInteriorPoint
        (mfderiv 𝓘(ℝ, E) I f y v) u
    rw [tangentPrincipalSymbol_pullDiffOp Dpos y v u]
    change -(tangentPrincipalSymbol 𝓘(ℝ, E) Fneg (SpinPull I Sneg) Fpos (SpinPull I Spos)
      (pullDiffOp Dneg) y BoundarylessManifold.isInteriorPoint v w) = _
    rw [tangentPrincipalSymbol_pullDiffOp Dneg y v w]
    exact h
  · have h := LinearMap.ext_iff.mp (hSymFy.2 (mfderiv 𝓘(ℝ, E) I f y v)) u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hnorm v] at h ⊢
    let w : SpinPull I Spos y :=
      -(tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
        BoundarylessManifold.isInteriorPoint (mfderiv 𝓘(ℝ, E) I f y v) u)
    change tangentPrincipalSymbol 𝓘(ℝ, E) Fpos (SpinPull I Spos) Fneg (SpinPull I Sneg)
      (pullDiffOp Dpos) y BoundarylessManifold.isInteriorPoint v
      (-(tangentPrincipalSymbol 𝓘(ℝ, E) Fneg (SpinPull I Sneg) Fpos (SpinPull I Spos)
        (pullDiffOp Dneg) y BoundarylessManifold.isInteriorPoint v u)) = _
    rw [tangentPrincipalSymbol_pullDiffOp Dneg y v u]
    change tangentPrincipalSymbol 𝓘(ℝ, E) Fpos (SpinPull I Spos) Fneg (SpinPull I Sneg)
      (pullDiffOp Dpos) y BoundarylessManifold.isInteriorPoint v w = _
    rw [tangentPrincipalSymbol_pullDiffOp Dpos y v w]
    exact h

private def covPull {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    [FiberBundle F S]
    (cov : CovariantDerivative I F S) :
    CovariantDerivative 𝓘(ℝ, E) F (SpinPull I S) where
  toFun σ' y :=
    (cov (sectionDown σ') (isoContMDiffMap I M y)).comp
      (mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ₁ σ₂ x} hσ₁ hσ₂ _ ↦ by
        ext v
        have h1 := mdifferentiableAt_sectionDown hσ₁
        have h2 := mdifferentiableAt_sectionDown hσ₂
        have hadd := cov.isCovariantDerivativeOnUniv.add h1 h2 (Set.mem_univ _)
        simp only [ContinuousLinearMap.comp_apply]
        change (cov (sectionDown (fun z ↦ σ₁ z + σ₂ z)) (isoContMDiffMap I M x)) _ = _
        rw [sectionDown_add, hadd]
        simp only [add_apply]
        rfl
      leibniz := fun {σ' g y} hσ hg _ ↦ by
        let f := isoContMDiffMap I M
        let d := isoInvContMDiffMap I M
        ext v
        have h1 := mdifferentiableAt_sectionDown hσ
        have hd : MDifferentiableAt I 𝓘(ℝ, E) d (f y) :=
          d.contMDiff.mdifferentiable (by simp) (f y)
        have hgd : MDifferentiableAt I 𝓘(ℝ, ℝ) (g ∘ d) (f y) := by
          have hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (d (f y)) := by
            rwa [isoInvContMDiffMap_comp (I := I) (M := M)]
          exact hg'.comp (f y) hd
        have hleb := cov.isCovariantDerivativeOnUniv.leibniz h1 hgd (Set.mem_univ _)
        have hsec : sectionDown (fun z ↦ g z • σ' z) = (g ∘ d) • sectionDown σ' := by
          have hsm : (fun z ↦ g z • σ' z) = fun z ↦ (g ∘ d) (f z) • σ' z := by
            funext z
            change g z • σ' z = g (d (f z)) • σ' z
            rw [isoInvContMDiffMap_comp (I := I) (M := M)]
          rw [hsm]
          exact sectionDown_fun_smul (g ∘ d) σ'
        have hcomp_mf :
            (mfderiv I 𝓘(ℝ, ℝ) (g ∘ d) (f y)) (mfderiv 𝓘(ℝ, E) I f y v) =
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y) v := by
          have hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (d (f y)) := by
            rwa [isoInvContMDiffMap_comp (I := I) (M := M)]
          have h1' := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) (f y) hg' hd
          rw [h1', ContinuousLinearMap.comp_apply]
          have hcomp_fd := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E)) y
            hd (f.contMDiff.mdifferentiable (by simp) y)
          have hfd_id : (⇑d ∘ ⇑f) = id := funext (isoInvContMDiffMap_comp (I := I) (M := M))
          have hmf_eq : (mfderiv I 𝓘(ℝ, E) d (f y)) (mfderiv 𝓘(ℝ, E) I f y v) = v := by
            rw [← ContinuousLinearMap.comp_apply, ← hcomp_fd]
            change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑d ∘ ⇑f) y) v = v
            rw [hfd_id, mfderiv_id, ContinuousLinearMap.id_apply]
          rw [hmf_eq, isoInvContMDiffMap_comp (I := I) (M := M)]
        simp only [ContinuousLinearMap.comp_apply]
        change (cov (sectionDown (fun z ↦ g z • σ' z)) (f y)) (mfderiv 𝓘(ℝ, E) I f y v) = _
        rw [hsec, hleb]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [sectionDown_apply σ' y]
        have hpt : (g ∘ d) (f y) = g y := by
          change g (d (f y)) = g y
          rw [isoInvContMDiffMap_comp (I := I) (M := M)]
        rw [hpt]
        congr 1
        exact congrArg (· • σ' y) hcomp_mf }

private theorem contMDiffCovariantDerivative_covPull
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    [FiberBundle F S] [VectorBundle ℝ F S]
    [ContMDiffVectorBundle ∞ F S I]
    (cov : CovariantDerivative I F S) [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative (covPull cov) ∞ := by
  let _ : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  let f := isoContMDiffMap I M
  let Φ := InteriorCopy.riemannianIsometry I (M := M)
  refine ⟨⟨fun {σ'} hσ' ↦ ?_⟩⟩
  rw [contMDiffOn_univ, TauCeti.Manifold.contMDiff_hom_iff]
  intro X' hX'
  have hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M ↦ TotalSpace.mk' F x (sectionDown σ' x)) :=
    contMDiff_sectionDown (contMDiffOn_univ.mp hσ')
  let X : Π x : M, TangentSpace I x := VectorField.mpullback I 𝓘(ℝ, E) Φ.symm X'
  have hX : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) :=
    Φ.symm.isLocalRiemannianIsometry.contMDiff_mpullback hX'
  have hcov_cd : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M ↦ TotalSpace.mk' F x (cov (sectionDown σ') x (X x))) :=
    cov.contMDiff_apply hX hσ
  change ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
    (fun y : InteriorCopy I M ↦
      TotalSpace.mk' F (E := (f : InteriorCopy I M → M) *ᵖ S) y (covPull cov σ' y (X' y)))
  rw [Bundle.Pullback.contMDiff_iff f f.contMDiff]
  refine ⟨contMDiff_id, ?_⟩
  have hlift : (fun y ↦ Pullback.lift f
      (TotalSpace.mk' F (E := (f : InteriorCopy I M → M) *ᵖ S) y (covPull cov σ' y (X' y)))) =
      fun y ↦ TotalSpace.mk' F (E := S) (f y) (cov (sectionDown σ') (f y) (X (f y))) := by
    funext y
    refine TotalSpace.ext rfl ?_
    change HEq (cov (sectionDown σ') (f y) (mfderiv 𝓘(ℝ, E) I f y (X' y)))
      (cov (sectionDown σ') (f y) (X (f y)))
    have hXfy : mfderiv 𝓘(ℝ, E) I f y (X' y) = X (f y) := by
      let vdiff : TangentSpace I (Φ y) := mfderiv 𝓘(ℝ, E) I Φ y (X' y) - X (Φ y)
      have heq_pt : Φ.symm (Φ y) = y := Φ.symm_apply_apply y
      have hmp := Φ.symm.isLocalRiemannianIsometry.mfderiv_apply_mpullback X' (Φ y)
      have heq_X' : (X' (Φ.symm (Φ y)) : E) = X' y := congrArg (fun z ↦ (X' z : E)) heq_pt
      have h1' : ((mfderiv I 𝓘(ℝ, E) Φ.symm (Φ y)) (X (Φ y)) : E) = X' y :=
        hmp.trans heq_X'
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E)) y
        (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ y))
        (Φ.contMDiff.mdifferentiable (by simp) y)
      have hid_eq : (fun x : InteriorCopy I M ↦ Φ.symm (Φ x)) = id :=
        funext Φ.symm_apply_apply
      have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (⇑Φ.symm.toDiffeomorph ∘ ⇑Φ) y : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y) := by
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ Φ.symm (Φ x)) y = _
        rw [hid_eq, mfderiv_id]
      have hv := DFunLike.congr_fun (h1.symm.trans hcomp) (X' y)
      have h2' : ((mfderiv I 𝓘(ℝ, E) Φ.symm (Φ y)) (mfderiv 𝓘(ℝ, E) I Φ y (X' y)) : E) = X' y := by
        change (mfderiv I 𝓘(ℝ, E) Φ.symm (Φ y)) (mfderiv 𝓘(ℝ, E) I Φ y (X' y)) =
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y)) (X' y)
        exact hv.symm
      have hmap0 : mfderiv I 𝓘(ℝ, E) Φ.symm (Φ y) vdiff = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (h2'.trans h1'.symm)
      have hinner := Φ.symm.isLocalRiemannianIsometry.inner_mfderiv (Φ y) vdiff vdiff
      rw [hmap0, inner_zero_left] at hinner
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner.symm)
    rw [hXfy]
  rw [hlift]
  exact hcov_cd.comp f.contMDiff

private theorem curvatureTensor_covPull
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    [FiberBundle F S] [VectorBundle ℝ F S]
    [ContMDiffVectorBundle ∞ F S I]
    (cov : CovariantDerivative I F S) [ContMDiffCovariantDerivative cov ∞]
    (hcov : ContMDiffCovariantDerivative (covPull cov) ∞)
    (y : InteriorCopy I M) (u v : TangentSpace 𝓘(ℝ, E) y)
    (w : SpinPull I S y) :
    (covPull cov).curvatureTensor y u v w =
      cov.curvatureTensor (isoContMDiffMap I M y)
        (mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y u)
        (mfderiv 𝓘(ℝ, E) I (isoContMDiffMap I M) y v) w := by
  let _ : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  let _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) (InteriorCopy I M) :=
    IsManifold.of_le (n := ∞) (by simp)
  let f := isoContMDiffMap I M
  let Φ := InteriorCopy.riemannianIsometry I (M := M)
  obtain ⟨X, hX, hXu, hXf⟩ := Φ.isLocalRiemannianIsometry.exists_contMDiff_mpullback_apply_eq u
  obtain ⟨Y, hY, hYv, hYf⟩ := Φ.isLocalRiemannianIsometry.exists_contMDiff_mpullback_apply_eq v
  obtain ⟨σ, hσ, hσw⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ (x := f y) w
  let X' := VectorField.mpullback 𝓘(ℝ, E) I Φ X
  let Y' := VectorField.mpullback 𝓘(ℝ, E) I Φ Y
  let σ' : Π z : InteriorCopy I M, SpinPull I S z := fun z ↦ σ (f z)
  have hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun z ↦ TotalSpace.mk' E z (X' z)) :=
    Φ.isLocalRiemannianIsometry.contMDiff_mpullback hX
  have hY' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun z ↦ TotalSpace.mk' E z (Y' z)) :=
    Φ.isLocalRiemannianIsometry.contMDiff_mpullback hY
  have hσ' : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : InteriorCopy I M ↦ TotalSpace.mk' F z (σ' z)) := by
    change ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun z : InteriorCopy I M ↦
        TotalSpace.mk' F (E := (f : InteriorCopy I M → M) *ᵖ S) z (σ (f z)))
    rw [Bundle.Pullback.contMDiff_iff f f.contMDiff]
    exact ⟨contMDiff_id, hσ.comp f.contMDiff⟩
  change (covPull cov).curvatureTensor y u v w =
    cov.curvatureTensor (Φ y) (mfderiv 𝓘(ℝ, E) I Φ y u) (mfderiv 𝓘(ℝ, E) I Φ y v) w
  have hXu' : X' y = u := hXu
  have hYv' : Y' y = v := hYv
  rw [← hXf, ← hYf, ← hXu', ← hYv', ← hσw]
  change (covPull cov).curvatureTensor y (X' y) (Y' y) (σ' y) =
    cov.curvatureTensor (f y) (X (f y)) (Y (f y)) (σ (f y))
  rw [curvatureTensor_apply (covPull cov) y hX' hY' hσ',
    curvatureTensor_apply cov (f y) hX hY hσ]
  rw [curvatureOperator_apply, curvatureOperator_apply]
  have hdown : sectionDown σ' = σ := sectionDown_pull S σ
  have hval (Z : Π x : M, TangentSpace I x) :
      (fun z ↦ covPull cov σ' z (VectorField.mpullback 𝓘(ℝ, E) I Φ Z z)) =
        fun z ↦ (cov σ (f z) (Z (f z)) : SpinPull I S z) := funext fun z ↦ by
    change cov (sectionDown σ') (Φ z)
      (mfderiv 𝓘(ℝ, E) I Φ z (VectorField.mpullback 𝓘(ℝ, E) I Φ Z z)) = cov σ (Φ z) (Z (Φ z))
    rw [hdown, Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback Z z]
  have hcovY : sectionDown (fun z ↦ covPull cov σ' z (Y' z)) =
      fun x ↦ cov σ x (Y x) := by
    rw [hval Y]; exact sectionDown_pull S (fun x ↦ cov σ x (Y x))
  have hcovX : sectionDown (fun z ↦ covPull cov σ' z (X' z)) =
      fun x ↦ cov σ x (X x) := by
    rw [hval X]; exact sectionDown_pull S (fun x ↦ cov σ x (X x))
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hbr : mlieBracket 𝓘(ℝ, E) X' Y' y =
      VectorField.mpullback 𝓘(ℝ, E) I Φ (mlieBracket I X Y) y :=
    (mpullback_mlieBracket (hX.mdifferentiable (by simp) (f y))
      (hY.mdifferentiable (by simp) (f y)) Φ.contMDiff.contMDiffAt (by simp)).symm
  change (cov (sectionDown (fun z ↦ covPull cov σ' z (Y' z))) (Φ y))
      (mfderiv 𝓘(ℝ, E) I Φ y (VectorField.mpullback 𝓘(ℝ, E) I Φ X y)) -
    (cov (sectionDown (fun z ↦ covPull cov σ' z (X' z))) (Φ y))
      (mfderiv 𝓘(ℝ, E) I Φ y (VectorField.mpullback 𝓘(ℝ, E) I Φ Y y)) -
    (cov (sectionDown σ') (Φ y))
      (mfderiv 𝓘(ℝ, E) I Φ y (mlieBracket 𝓘(ℝ, E) X' Y' y)) = _
  rw [hcovY, hcovX, hdown, hbr,
    Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback X y,
    Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback Y y,
    Φ.isLocalRiemannianIsometry.mfderiv_apply_mpullback (mlieBracket I X Y) y]
  rfl

end T2SpinPullback

private theorem riemannianVolumeForm_eq_one_map {m : ℕ}
    (oM : Manifold.Orientation I M (Fin m))
    (oN : Manifold.Orientation 𝓘(ℝ, E) (InteriorCopy I M) (Fin m))
    (hΦ : ∀ y, Manifold.Orientation.IsOrientationPreservingAt oN oM
      (InteriorCopy.riemannianIsometry I (M := M)) y)
    (y : InteriorCopy I M) (e' : OrthonormalBasis (Fin m) ℝ (TangentSpace 𝓘(ℝ, E) y))
    (he' : riemannianVolumeForm oN y e' = 1) :
    riemannianVolumeForm oM (isoContMDiffMap I M y)
      (e'.map (isoMfderivEquiv (I := I) (M := M) y)) = 1 := by
  let Φ := InteriorCopy.riemannianIsometry I (M := M)
  have he'_or : e'.toBasis.orientation = Manifold.Orientation.orientationAt oN y := by
    by_contra hne
    have hneg := riemannianVolumeForm_apply_orthonormal_of_opposite oN y e' hne
    rw [he'] at hneg
    norm_num at hneg
  refine riemannianVolumeForm_apply_orthonormal oM (Φ y) _ ?_
  have hpres := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oN oM Φ y
    (Φ.mfderivToLinearIsometryEquiv y).toContinuousLinearEquiv
    (ContinuousLinearMap.ext fun v ↦ Φ.mfderivToLinearIsometryEquiv_apply y v)).1 (hΦ y)
  rw [← hpres, ← he'_or]
  exact Module.Basis.orientation_map e'.toBasis (Φ.mfderivToLinearIsometryEquiv y).toLinearEquiv

section CompactSpinPullback

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type uFp} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
  [FiniteDimensional ℂ Fpos]
  {Spos : M → Type uSp} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type uFn} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
  [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type uSn} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]

private theorem hasLichnerowiczEnergyBound_pull
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℂ (S x)]
    [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
    {s : Cₛ^∞⟮I; F, S⟯} (hs : HasLichnerowiczEnergyBound s) :
    HasLichnerowiczEnergyBound (spinPullSection (I := I) (F := F) (S := S) s) := by
  let f := isoContMDiffMap I M
  let Φ := InteriorCopy.riemannianIsometry I (M := M)
  rw [hasLichnerowiczEnergyBound_def] at hs ⊢
  obtain ⟨hs_cont, e, he_cont, he_nonneg, hint⟩ := hs
  refine ⟨hs_cont.comp f.contMDiff.continuous, fun y ↦ e (f y),
    he_cont.comp f.contMDiff.continuous, fun y ↦ he_nonneg (f y), ?_⟩
  let measEq : InteriorCopy I M ≃ᵐ M := Φ.toDiffeomorph.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving measEq
      (riemannianVolume 𝓘(ℝ, E) (InteriorCopy I M)) (riemannianVolume I M) :=
    Φ.measurePreserving_riemannianVolume
  have hEq : ∫ y : InteriorCopy I M, (e (f y) + (1 / 4 : ℝ) *
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) (InteriorCopy I M)).scalarCurvature y *
        ‖(spinPullSection (I := I) s) y‖ ^ 2)
      ∂riemannianVolume 𝓘(ℝ, E) (InteriorCopy I M) =
      ∫ x : M, (e x + (1 / 4 : ℝ) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * ‖s x‖ ^ 2)
        ∂riemannianVolume I M := by
    rw [← hmp.integral_comp' (fun x : M ↦ e x + (1 / 4 : ℝ) *
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * ‖s x‖ ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hsc := Φ.isLocalRiemannianIsometry.scalarCurvature_map y
    have hnorm : ‖(spinPullSection (I := I) s) y‖ = ‖s (f y)‖ := rfl
    change e (f y) + (1 / 4 : ℝ) *
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) (InteriorCopy I M)).scalarCurvature y *
          ‖(spinPullSection (I := I) s) y‖ ^ 2 =
      e (Φ y) + (1 / 4 : ℝ) *
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature (Φ y) * ‖s (Φ y)‖ ^ 2
    rw [hnorm]
    have hfy : f y = Φ y := rfl
    rw [hsc, hfy]
  exact hEq.trans_le hint

private theorem isChiralSpinDiracPair_pullDiffOp
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair (k := k) o Dpos Dneg) :
    IsChiralSpinDiracPair (k := k) (InteriorCopy.orientation I hdim o)
      (pullDiffOp Dpos) (pullDiffOp Dneg) := by
  let f := isoContMDiffMap I M
  let Φ := InteriorCopy.riemannianIsometry I (M := M)
  let o' := InteriorCopy.orientation I hdim o
  let ePos := spinPullSection (I := I) (F := Fpos) (S := Spos)
  let eNeg := spinPullSection (I := I) (F := Fneg) (S := Sneg)
  have hΦ := InteriorCopy.isOrientationPreservingAt_riemannianIsometry I hdim o
  rcases (isChiralSpinDiracPair_def o Dpos Dneg).mp hD with
    ⟨hcPosD, hcNegD, hSym, hfp, hfn, hvolD, hadjD, hkerPosD, hkerNegD, hcurv⟩
  rw [isChiralSpinDiracPair_def]
  refine ⟨fun c ψ' ↦ ?_, fun c φ' ↦ ?_,
    isChiralDiracSymbolPair_pullDiffOp Dpos Dneg hSym, hfp, hfn,
    fun y e' he' ↦ ?_, fun ψ' φ' ↦ ?_, fun ψ' hψ' ↦ ?_, fun φ' hφ' ↦ ?_, ?_⟩
  · rw [pullDiffOp_apply, pullDiffOp_apply, map_smul, hcPosD c (ePos.symm ψ'), map_smul]
  · rw [pullDiffOp_apply, pullDiffOp_apply, map_smul, hcNegD c (eNeg.symm φ'), map_smul]
  · let e := e'.map (isoMfderivEquiv (I := I) (M := M) y)
    have he : riemannianVolumeForm o (f y) e = 1 :=
      riemannianVolumeForm_eq_one_map o o' hΦ y e' he'
    have hvol := hvolD (f y) e he
    ext u
    let u0 : Spos (f y) := u
    have hu : ((-1 : ℝ) ^ (k + 1) • chiralVolumeSymbol Dpos Dneg (f y) e) u0 = u0 := by
      have hlin := LinearMap.ext_iff.mp hvol u0
      simpa only [LinearMap.id_apply] using hlin
    have hvol_eq : chiralVolumeSymbol (pullDiffOp Dpos) (pullDiffOp Dneg) y e' u =
        chiralVolumeSymbol Dpos Dneg (f y) e u0 := by
      simp only [chiralVolumeSymbol_def, List.ofFn_eq_map]
      have hstep : ∀ (a b : Fin (4 * (k + 1))) (w : SpinPull I Spos y),
          (tangentPrincipalSymbol 𝓘(ℝ, E) Fneg _ Fpos _ (pullDiffOp Dneg) y
              BoundarylessManifold.isInteriorPoint (e' a) ∘ₗ
            tangentPrincipalSymbol 𝓘(ℝ, E) Fpos _ Fneg _ (pullDiffOp Dpos) y
              BoundarylessManifold.isInteriorPoint (e' b)) w =
            (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
                BoundarylessManifold.isInteriorPoint (e a) ∘ₗ
              tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
                BoundarylessManifold.isInteriorPoint (e b)) w := fun a b w ↦ by
        simp only [LinearMap.comp_apply, e, OrthonormalBasis.map_apply, isoMfderivEquiv_apply]
        let z : SpinPull I Sneg y :=
          tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
            BoundarylessManifold.isInteriorPoint (mfderiv 𝓘(ℝ, E) I f y (e' b)) w
        rw [tangentPrincipalSymbol_pullDiffOp Dpos y (e' b) w]
        change tangentPrincipalSymbol 𝓘(ℝ, E) Fneg (SpinPull I Sneg) Fpos (SpinPull I Spos)
          (pullDiffOp Dneg) y BoundarylessManifold.isInteriorPoint (e' a) z = _
        rw [tangentPrincipalSymbol_pullDiffOp Dneg y (e' a) z]
        rfl
      have hprod : ∀ (l : List (Fin (2 * (k + 1)))) (w : SpinPull I Spos y),
          ((l.map fun a ↦
              tangentPrincipalSymbol 𝓘(ℝ, E) Fneg _ Fpos _ (pullDiffOp Dneg) y
                BoundarylessManifold.isInteriorPoint (e' ⟨2 * a.1, by omega⟩) ∘ₗ
              tangentPrincipalSymbol 𝓘(ℝ, E) Fpos _ Fneg _ (pullDiffOp Dpos) y
                BoundarylessManifold.isInteriorPoint (e' ⟨2 * a.1 + 1, by omega⟩)).prod w :
              Spos (f y)) =
            (l.map fun a ↦
              tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
                BoundarylessManifold.isInteriorPoint (e ⟨2 * a.1, by omega⟩) ∘ₗ
              tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
                BoundarylessManifold.isInteriorPoint
                (e ⟨2 * a.1 + 1, by omega⟩)).prod (w : Spos (f y)) := by
        intro l
        induction l with
        | nil => intro w; rfl
        | cons a l ih =>
          intro w
          let tail1 : SpinPull I Spos y :=
            (l.map fun b ↦
              tangentPrincipalSymbol 𝓘(ℝ, E) Fneg _ Fpos _ (pullDiffOp Dneg) y
                BoundarylessManifold.isInteriorPoint (e' ⟨2 * b.1, by omega⟩) ∘ₗ
              tangentPrincipalSymbol 𝓘(ℝ, E) Fpos _ Fneg _ (pullDiffOp Dpos) y
                BoundarylessManifold.isInteriorPoint (e' ⟨2 * b.1 + 1, by omega⟩)).prod w
          let tail2 : Spos (f y) :=
            (l.map fun b ↦
              tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
                BoundarylessManifold.isInteriorPoint (e ⟨2 * b.1, by omega⟩) ∘ₗ
              tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
                BoundarylessManifold.isInteriorPoint
                (e ⟨2 * b.1 + 1, by omega⟩)).prod (w : Spos (f y))
          have htail : (tail1 : Spos (f y)) = tail2 := ih w
          have h1 :
              (((a :: l).map fun b ↦
                  tangentPrincipalSymbol 𝓘(ℝ, E) Fneg _ Fpos _ (pullDiffOp Dneg) y
                    BoundarylessManifold.isInteriorPoint (e' ⟨2 * b.1, by omega⟩) ∘ₗ
                  tangentPrincipalSymbol 𝓘(ℝ, E) Fpos _ Fneg _ (pullDiffOp Dpos) y
                    BoundarylessManifold.isInteriorPoint
                    (e' ⟨2 * b.1 + 1, by omega⟩)).prod w) =
                (tangentPrincipalSymbol 𝓘(ℝ, E) Fneg _ Fpos _ (pullDiffOp Dneg) y
                    BoundarylessManifold.isInteriorPoint (e' ⟨2 * a.1, by omega⟩) ∘ₗ
                  tangentPrincipalSymbol 𝓘(ℝ, E) Fpos _ Fneg _ (pullDiffOp Dpos) y
                    BoundarylessManifold.isInteriorPoint (e' ⟨2 * a.1 + 1, by omega⟩)) tail1 :=
            rfl
          have h2 :
              (((a :: l).map fun b ↦
                  tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
                    BoundarylessManifold.isInteriorPoint (e ⟨2 * b.1, by omega⟩) ∘ₗ
                  tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
                    BoundarylessManifold.isInteriorPoint
                    (e ⟨2 * b.1 + 1, by omega⟩)).prod (w : Spos (f y))) =
                (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
                    BoundarylessManifold.isInteriorPoint (e ⟨2 * a.1, by omega⟩) ∘ₗ
                  tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
                    BoundarylessManifold.isInteriorPoint
                    (e ⟨2 * a.1 + 1, by omega⟩)) tail2 := rfl
          rw [h1, h2, hstep ⟨2 * a.1, by omega⟩ ⟨2 * a.1 + 1, by omega⟩ tail1, htail]
      exact hprod (List.finRange (2 * (k + 1))) u
    have hres : ((-1 : ℝ) ^ (k + 1) • chiralVolumeSymbol (pullDiffOp Dpos) (pullDiffOp Dneg) y e')
          u = u0 := by
      change (-1 : ℝ) ^ (k + 1) •
        chiralVolumeSymbol (pullDiffOp Dpos) (pullDiffOp Dneg) y e' u = u0
      rw [hvol_eq]
      exact hu
    exact hres
  · let measEq : InteriorCopy I M ≃ᵐ M := Φ.toDiffeomorph.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving measEq
        (riemannianVolume 𝓘(ℝ, E) (InteriorCopy I M)) (riemannianVolume I M) :=
      Φ.measurePreserving_riemannianVolume
    have h1 : ∫ y : InteriorCopy I M, ⟪(pullDiffOp Dpos).1 ψ' y, φ' y⟫_ℂ
        ∂riemannianVolume 𝓘(ℝ, E) (InteriorCopy I M) =
        ∫ x : M, ⟪Dpos.1 (ePos.symm ψ') x, (eNeg.symm φ') x⟫_ℂ ∂riemannianVolume I M := by
      rw [← hmp.integral_comp' (fun x : M ↦ ⟪Dpos.1 (ePos.symm ψ') x, (eNeg.symm φ') x⟫_ℂ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hφ'y : (eNeg.symm φ') (f y) = φ' y := sectionDown_apply φ' y
      rw [pullDiffOp_apply]
      change ⟪Dpos.1 (ePos.symm ψ') (f y), φ' y⟫_ℂ =
        ⟪Dpos.1 (ePos.symm ψ') (Φ y), (eNeg.symm φ') (Φ y)⟫_ℂ
      rw [← hφ'y]
      rfl
    have h2 : ∫ y : InteriorCopy I M, ⟪ψ' y, (pullDiffOp Dneg).1 φ' y⟫_ℂ
        ∂riemannianVolume 𝓘(ℝ, E) (InteriorCopy I M) =
        ∫ x : M, ⟪(ePos.symm ψ') x, Dneg.1 (eNeg.symm φ') x⟫_ℂ ∂riemannianVolume I M := by
      rw [← hmp.integral_comp' (fun x : M ↦ ⟪(ePos.symm ψ') x, Dneg.1 (eNeg.symm φ') x⟫_ℂ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hψ'y : (ePos.symm ψ') (f y) = ψ' y := sectionDown_apply ψ' y
      rw [pullDiffOp_apply]
      change ⟪ψ' y, Dneg.1 (eNeg.symm φ') (f y)⟫_ℂ =
        ⟪(ePos.symm ψ') (Φ y), Dneg.1 (eNeg.symm φ') (Φ y)⟫_ℂ
      rw [← hψ'y]
      rfl
    rw [h1, h2, hadjD (ePos.symm ψ') (eNeg.symm φ')]
  · have hker : ePos.symm ψ' ∈ LinearMap.ker Dpos.1 := by
      rw [LinearMap.mem_ker]
      have h0 : (pullDiffOp Dpos).1 ψ' = 0 := LinearMap.mem_ker.mp hψ'
      rw [pullDiffOp_apply] at h0
      exact eNeg.injective (by rw [map_zero]; exact h0)
    have hb := hasLichnerowiczEnergyBound_pull (hkerPosD (ePos.symm ψ') hker)
    rwa [ePos.apply_symm_apply] at hb
  · have hker : eNeg.symm φ' ∈ LinearMap.ker Dneg.1 := by
      rw [LinearMap.mem_ker]
      have h0 : (pullDiffOp Dneg).1 φ' = 0 := LinearMap.mem_ker.mp hφ'
      rw [pullDiffOp_apply] at h0
      exact ePos.injective (by rw [map_zero]; exact h0)
    have hb := hasLichnerowiczEnergyBound_pull (hkerNegD (eNeg.symm φ') hker)
    rwa [eNeg.apply_symm_apply] at hb
  · rw [hasUntwistedSpinCurvature_def] at hcurv ⊢
    obtain ⟨covPos, covNeg, hcdPos, hcdNeg, hcPos, hcNeg, hcurvPos, hcurvNeg⟩ := hcurv
    let _ := hcdPos
    let _ := hcdNeg
    have hcdPos' := contMDiffCovariantDerivative_covPull covPos
    have hcdNeg' := contMDiffCovariantDerivative_covPull covNeg
    refine ⟨covPull covPos, covPull covNeg, hcdPos', hcdNeg', ?_, ?_, ?_, ?_⟩
    · intro c ψ' y v
      change (covPos (sectionDown fun y ↦ c • ψ' y) (f y)) (mfderiv 𝓘(ℝ, E) I f y v) =
        c • (covPos (sectionDown ψ') (f y)) (mfderiv 𝓘(ℝ, E) I f y v)
      rw [sectionDown_smul c ψ']
      exact hcPos c (ePos.symm ψ') (f y) (mfderiv 𝓘(ℝ, E) I f y v)
    · intro c φ' y v
      change (covNeg (sectionDown fun y ↦ c • φ' y) (f y)) (mfderiv 𝓘(ℝ, E) I f y v) =
        c • (covNeg (sectionDown φ') (f y)) (mfderiv 𝓘(ℝ, E) I f y v)
      rw [sectionDown_smul c φ']
      exact hcNeg c (eNeg.symm φ') (f y) (mfderiv 𝓘(ℝ, E) I f y v)
    · intro _ y e' u v
      ext w
      let w0 : Spos (f y) := w
      have hcp := LinearMap.ext_iff.mp
        (hcurvPos (f y) (e'.map (isoMfderivEquiv (I := I) (M := M) y))
          (mfderiv 𝓘(ℝ, E) I f y u) (mfderiv 𝓘(ℝ, E) I f y v)) w0
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        OrthonormalBasis.map_apply] at hcp
      rw [curvatureTensor_covPull covPos hcdPos' y u v w, hcp]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hic := Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv y u v (e' a) (e' b)
      change ⟪((((CovariantDerivative.leviCivitaConnection I M).curvatureTensor (f y))
          (mfderiv 𝓘(ℝ, E) I f y u)) (mfderiv 𝓘(ℝ, E) I f y v))
          (mfderiv 𝓘(ℝ, E) I f y (e' a)),
        mfderiv 𝓘(ℝ, E) I f y (e' b)⟫_ℝ = _ at hic
      rw [isoMfderivEquiv_apply (I := I) (M := M) y (e' a),
        isoMfderivEquiv_apply (I := I) (M := M) y (e' b), hic]
      congr 1
      rw [tangentPrincipalSymbol_pullDiffOp Dpos y (e' b) w]
      let z : SpinPull I Sneg y :=
        tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos (f y)
          BoundarylessManifold.isInteriorPoint (mfderiv 𝓘(ℝ, E) I f y (e' b)) w0
      exact (tangentPrincipalSymbol_pullDiffOp Dneg y (e' a) z).symm
    · intro _ y e' u v
      ext w
      let w0 : Sneg (f y) := w
      have hcn := LinearMap.ext_iff.mp
        (hcurvNeg (f y) (e'.map (isoMfderivEquiv (I := I) (M := M) y))
          (mfderiv 𝓘(ℝ, E) I f y u) (mfderiv 𝓘(ℝ, E) I f y v)) w0
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        OrthonormalBasis.map_apply] at hcn
      rw [curvatureTensor_covPull covNeg hcdNeg' y u v w, hcn]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hic := Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv y u v (e' a) (e' b)
      change ⟪((((CovariantDerivative.leviCivitaConnection I M).curvatureTensor (f y))
          (mfderiv 𝓘(ℝ, E) I f y u)) (mfderiv 𝓘(ℝ, E) I f y v))
          (mfderiv 𝓘(ℝ, E) I f y (e' a)),
        mfderiv 𝓘(ℝ, E) I f y (e' b)⟫_ℝ = _ at hic
      rw [isoMfderivEquiv_apply (I := I) (M := M) y (e' a),
        isoMfderivEquiv_apply (I := I) (M := M) y (e' b), hic]
      congr 1
      rw [tangentPrincipalSymbol_pullDiffOp Dneg y (e' b) w]
      let z : SpinPull I Spos y :=
        tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg (f y)
          BoundarylessManifold.isInteriorPoint (mfderiv 𝓘(ℝ, E) I f y (e' b)) w0
      exact (tangentPrincipalSymbol_pullDiffOp Dpos y (e' a) z).symm

end CompactSpinPullback

end SpinPullback

/-- If `atiyahSinger_spin_dirac_index` holds for every nonempty closed oriented smooth Riemannian
`4(k + 1)`-manifold modelled on `𝓘(ℝ, E)`, then it holds for every closed oriented smooth
Riemannian `4(k + 1)`-manifold without boundary over an arbitrary `ModelWithCorners ℝ E H`. -/
theorem spin_dirac_of_modelWithCornersSelf
    {E : Type uE} {H : Type uH} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation I M (Fin (4 * (k + 1))))
    {Fpos : Type uFp} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [FiniteDimensional ℂ Fpos]
    {Spos : M → Type uSp} [TopologicalSpace (TotalSpace Fpos Spos)]
    [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
    [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
    [ContMDiffVectorBundle ∞ Fpos Spos I]
    {Fneg : Type uFn} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
    [FiniteDimensional ℂ Fneg]
    {Sneg : M → Type uSn} [TopologicalSpace (TotalSpace Fneg Sneg)]
    [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
    [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
    [ContMDiffVectorBundle ∞ Fneg Sneg I]
    {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (hself : ∀ (N : Type u) [_tN : TopologicalSpace N] [ChartedSpace E N] [CompactSpace N]
      [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N] [IsManifold 𝓘(ℝ, E) ∞ N]
      [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)]
      [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)]
      (oN : Manifold.Orientation 𝓘(ℝ, E) N (Fin (4 * (k + 1))))
      {SposN : N → Type uSp} [TopologicalSpace (TotalSpace Fpos SposN)]
      [∀ y, NormedAddCommGroup (SposN y)] [∀ y, InnerProductSpace ℂ (SposN y)]
      [FiberBundle Fpos SposN] [VectorBundle ℝ Fpos SposN] [VectorBundle ℂ Fpos SposN]
      [ContMDiffVectorBundle ∞ Fpos SposN 𝓘(ℝ, E)]
      {SnegN : N → Type uSn} [TopologicalSpace (TotalSpace Fneg SnegN)]
      [∀ y, NormedAddCommGroup (SnegN y)] [∀ y, InnerProductSpace ℂ (SnegN y)]
      [FiberBundle Fneg SnegN] [VectorBundle ℝ Fneg SnegN] [VectorBundle ℂ Fneg SnegN]
      [ContMDiffVectorBundle ∞ Fneg SnegN 𝓘(ℝ, E)]
      {DposN :
        differentialOperators ℝ C^∞⟮𝓘(ℝ, E), N; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, SposN⟯
          Cₛ^∞⟮𝓘(ℝ, E); Fneg, SnegN⟯ 1}
      {DnegN :
        differentialOperators ℝ C^∞⟮𝓘(ℝ, E), N; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, SnegN⟯
          Cₛ^∞⟮𝓘(ℝ, E); Fpos, SposN⟯ 1}
      (hDN : IsChiralSpinDiracPair oN DposN DnegN),
      (((Module.finrank ℂ (LinearMap.ker hDN.toComplexLinearMapPos) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker hDN.toComplexLinearMapNeg) : ℤ) : ℤ) : ℝ) =
        ∫ y, aHatDensity 𝓘(ℝ, E) N (k + 1) hdim oN y ∂riemannianVolume 𝓘(ℝ, E) N) :
    (((Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) : ℤ) : ℤ) : ℝ) =
      ∫ x, aHatDensity I M (k + 1) hdim o x ∂riemannianVolume I M := by
  by_cases hM : Nonempty M
  · let Φ := InteriorCopy.riemannianIsometry I (M := M)
    let o' := InteriorCopy.orientation I hdim o
    have hΦ := InteriorCopy.isOrientationPreservingAt_riemannianIsometry I hdim o
    let hD' := isChiralSpinDiracPair_pullDiffOp (hdim := hdim) hD
    let ePos := spinPullSection (I := I) (F := Fpos) (S := Spos)
    let eNeg := spinPullSection (I := I) (F := Fneg) (S := Sneg)
    have hkerPos : LinearMap.ker hD'.toComplexLinearMapPos ≃ₗ[ℂ]
        LinearMap.ker hD.toComplexLinearMapPos :=
      { toFun := fun ⟨ψ', hψ'⟩ ↦ ⟨ePos.symm ψ', by
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapPos_def]
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapPos_def] at hψ'
          rw [pullDiffOp_apply] at hψ'
          exact eNeg.injective (by rw [map_zero]; exact hψ')⟩
        invFun := fun ⟨ψ, hψ⟩ ↦ ⟨ePos ψ, by
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapPos_def]
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapPos_def] at hψ
          rw [pullDiffOp_apply, ePos.symm_apply_apply, hψ, map_zero]⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        left_inv := fun ⟨ψ', _⟩ ↦ by ext; simp
        right_inv := fun ⟨ψ, _⟩ ↦ by ext; simp }
    have hkerNeg : LinearMap.ker hD'.toComplexLinearMapNeg ≃ₗ[ℂ]
        LinearMap.ker hD.toComplexLinearMapNeg :=
      { toFun := fun ⟨φ', hφ'⟩ ↦ ⟨eNeg.symm φ', by
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapNeg_def]
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapNeg_def] at hφ'
          rw [pullDiffOp_apply] at hφ'
          exact ePos.injective (by rw [map_zero]; exact hφ')⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨eNeg φ, by
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapNeg_def]
          rw [LinearMap.mem_ker, IsChiralSpinDiracPair.toComplexLinearMapNeg_def] at hφ
          rw [pullDiffOp_apply, eNeg.symm_apply_apply, hφ, map_zero]⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        left_inv := fun ⟨φ', _⟩ ↦ by ext; simp
        right_inv := fun ⟨φ, _⟩ ↦ by ext; simp }
    rw [← hkerPos.finrank_eq, ← hkerNeg.finrank_eq,
      Φ.integral_aHatDensity_eq hdim o' o hΦ]
    exact hself (InteriorCopy I M) o' hD'
  · rw [not_nonempty_iff] at hM
    have hsubPos : Subsingleton Cₛ^∞⟮I; Fpos, Spos⟯ :=
      ⟨fun ψ₁ ψ₂ ↦ by ext x; exact (IsEmpty.false x).elim⟩
    have hsubNeg : Subsingleton Cₛ^∞⟮I; Fneg, Sneg⟯ :=
      ⟨fun φ₁ φ₂ ↦ by ext x; exact (IsEmpty.false x).elim⟩
    have hpos : Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapPos) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hneg : Module.finrank ℂ (LinearMap.ker hD.toComplexLinearMapNeg) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hpos, hneg, MeasureTheory.integral_of_isEmpty]
    simp

end IndexTheory
