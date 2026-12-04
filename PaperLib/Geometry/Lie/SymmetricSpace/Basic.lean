/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LocallySymmetric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace

import PaperLib.Geometry.Riemannian.VolumeGrowth
import Mathlib.Topology.Homotopy.Product
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Globally Symmetric Riemannian Spaces and Higher-Rank Factors

This module develops under standard Lean axioms the core Riemannian geometry of globally symmetric
spaces, Riemannian products, symmetric spaces of non-compact type, higher-rank non-compact factors,
concrete models (`ℝ^n`, `ℍ^{d+1}`, and `ℍ² × ℍ²`), and sharpness counterexamples.

## Main definitions

* `PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace`: Riemannian manifold `M` admitting a
  smooth Riemannian isometry `s` at every point `p` with `s p = p` and `ds_p = -id`.
* `PaperLib.SymmetricSpace.HasNonposSectionalCurvature`,
  `PaperLib.SymmetricSpace.HasNegRicciCurvature`,
  `PaperLib.SymmetricSpace.IsNonCompactTypeSymmetricSpace`: intrinsic curvature conditions
  characterizing symmetric spaces of non-compact type.
* `PaperLib.SymmetricSpace.HasNonCompactFactorRankAtLeastTwo`: splitting into a symmetric factor
  and a non-compact-type symmetric factor containing an isometrically embedded Euclidean plane `ℝ²`.

## Main results

* `PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace.hasParallelCurvature`: Cartan's theorem
  `∇R = 0`.
* `PaperLib.SymmetricSpace.IsRiemannianSymmetricSpace.prod`,
  `PaperLib.SymmetricSpace.HasNonposSectionalCurvature.prod`,
  `PaperLib.SymmetricSpace.HasNegRicciCurvature.prod`,
  `PaperLib.SymmetricSpace.IsNonCompactTypeSymmetricSpace.prod`: closure of symmetric spaces and
  non-compact type curvature conditions under Riemannian products.
* `PaperLib.SymmetricSpace.isRiemannianSymmetricSpace_euclideanSpace`,
  `PaperLib.SymmetricSpace.hasNonposSectionalCurvature_euclideanSpace`,
  `PaperLib.SymmetricSpace.not_hasNegRicciCurvature_euclideanSpace_succ`,
  `PaperLib.SymmetricSpace.isRiemannianSymmetricSpace_upperHalfSpace`,
  `PaperLib.SymmetricSpace.hasNonposSectionalCurvature_upperHalfSpace`,
  `PaperLib.SymmetricSpace.hasNegRicciCurvature_upperHalfSpace`,
  `PaperLib.SymmetricSpace.isNonCompactTypeSymmetricSpace_upperHalfSpace`,
  `PaperLib.SymmetricSpace.completeSpace_upperHalfSpace_prod`,
  `PaperLib.SymmetricSpace.hasNonCompactFactorRankAtLeastTwo_upperHalfSpace_prod`: models and
  sharpness counterexamples on `ℝ^n`, `ℍ^{d+1}`, and `ℍ² × ℍ²`.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics **34**, American Mathematical Society, 2001 (DOI: `10.1090/gsm/034`,
  ISBN: `978-0-8218-2848-9`).
* J. A. Wolf, *Spaces of Constant Curvature*, 6th ed., AMS Chelsea Publishing **372**,
  American Mathematical Society, 2010 (DOI: `10.1090/chel/372`).
* W. P. A. Klingenberg, *Riemannian Geometry*, 2nd ed., De Gruyter Studies in Mathematics **1**,
  Walter de Gruyter, 1995 (DOI: `10.1515/9783110905120`).
* T. Sakai, *Riemannian Geometry*, Translations of Mathematical Monographs **149**,
  American Mathematical Society, 1996 (DOI: `10.1090/mmono/149`).
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs **83**,
  American Mathematical Society, 2000 (DOI: `10.1090/surv/083`).
-/

public section
noncomputable section

open Bundle CovariantDerivative Function Manifold MeasureTheory Metric Set TopologicalSpace TauCeti
open PaperLib.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology

namespace PaperLib.SymmetricSpace

/-! ### Globally Symmetric Riemannian Spaces and Higher-Rank Factors -/

section SymmetricSpaces

/-- A metric Riemannian manifold `M` satisfies `IsRiemannianSymmetricSpace I M` if every point
`p : M` admits a smooth Riemannian isometry `s` with `s p = p` and `ds_p = -id`. -/
@[expose]
def IsRiemannianSymmetricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ s : RiemannianIsometry I I M M,
    s p = p ∧ mfderiv I I s p = -ContinuousLinearMap.id ℝ (TangentSpace I p)

/-- **Cartan's Parallel-Curvature Theorem.** Every globally symmetric Riemannian space has parallel
Riemann curvature tensor (`∇R = 0`). -/
theorem IsRiemannianSymmetricSpace.hasParallelCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hM : IsRiemannianSymmetricSpace I M) :
    (leviCivitaConnection I M).HasParallelCurvature := by
  rw [hasParallelCurvature_iff]
  intro p; obtain ⟨s, hsp, hds⟩ := hM p; ext v u w t
  have hnat := s.isLocalRiemannianIsometry.mfderiv_derivCurvatureTensor p v u w t
  rw [hds, hsp] at hnat
  simp only [neg_apply, ContinuousLinearMap.id_apply, map_neg, LinearMap.neg_apply, neg_neg] at hnat
  have h2 : (2 : ℝ) • ((leviCivitaConnection I M).derivCurvatureTensor
      (leviCivitaConnection I M) p v u w t) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hnat.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A smooth Riemannian manifold has **nonpositive sectional curvature** (`K ≤ 0`) if
`⟪R(u, v)v, u⟫ ≤ 0` for all tangent vectors `u, v` at every point `p`. -/
@[expose]
def HasNonposSectionalCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ (p : M) (u v : TangentSpace I p),
    inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) u ≤ 0

/-- A smooth Riemannian manifold has **strictly negative Ricci curvature** (`Ric < 0`) if
`Ric_p(v, v) < 0` for every nonzero tangent vector `v` at every point `p`. -/
@[expose]
def HasNegRicciCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ (p : M) (v : TangentSpace I p), v ≠ 0 →
    (leviCivitaConnection I M).ricciTensor p v v < 0

/-- A **symmetric space of non-compact type** is a simply connected globally symmetric Riemannian
space with nonpositive sectional curvature and strictly negative Ricci curvature. -/
@[expose]
def IsNonCompactTypeSymmetricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  IsRiemannianSymmetricSpace I M ∧ SimplyConnectedSpace M ∧
    HasNonposSectionalCurvature I M ∧ HasNegRicciCurvature I M

/-- Characterization of symmetric spaces of non-compact type in terms of global symmetry,
simple connectedness, nonpositive sectional curvature, and strictly negative Ricci curvature. -/
theorem isNonCompactTypeSymmetricSpace_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsNonCompactTypeSymmetricSpace I M ↔
      IsRiemannianSymmetricSpace I M ∧ SimplyConnectedSpace M ∧
        HasNonposSectionalCurvature I M ∧ HasNegRicciCurvature I M := Iff.rfl

/-- A simply connected globally symmetric Riemannian space `M` **has a non-compact factor of
rank at least `2`** if it is Riemannian isometric to a product `M₁ × N` where `M₁` is a
globally symmetric space and `N` is a symmetric space of non-compact type admitting a global
isometric embedding `ℝ² → N`. -/
@[expose]
def HasNonCompactFactorRankAtLeastTwo.{u}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  IsRiemannianSymmetricSpace I M ∧ SimplyConnectedSpace M ∧
    ∃ (d₁ d₂ : ℕ) (M₁ N : Type u)
      (_ : MetricSpace M₁) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) ∞ M₁)
      (_ : RiemannianBundle (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) ∞
        (EuclideanSpace ℝ (Fin d₁))
        (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x))
      (_ : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) M₁)
      (_ : CompleteSpace M₁) (_ : ConnectedSpace M₁)
      (_ : MetricSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d₂)) N)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) ∞
        (EuclideanSpace ℝ (Fin d₂))
        (fun y : N ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) N)
      (_ : CompleteSpace N) (_ : ConnectedSpace N),
      IsRiemannianSymmetricSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) M₁ ∧
      IsNonCompactTypeSymmetricSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) N ∧
      (∃ f : EuclideanSpace ℝ (Fin 2) → N, Isometry f) ∧
      Nonempty (RiemannianIsometry I
        (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂))) M (M₁ × N))

private theorem simplyConnectedSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨inferInstance, fun {x y} p₁ p₂ ↦ ?_⟩
  rw [← Path.Homotopic.Quotient.eq,
    ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk p₁),
    ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk p₂)]
  congr 1 <;> exact Subsingleton.elim _ _

/-- The Riemannian product of two globally symmetric Riemannian spaces is globally symmetric. -/
theorem IsRiemannianSymmetricSpace.prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [MetricSpace N] [ChartedSpace G N] [IsManifold J 1 N] [PreconnectedSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (hM : IsRiemannianSymmetricSpace I M) (hN : IsRiemannianSymmetricSpace J N) :
    @IsRiemannianSymmetricSpace (E × F) _ _ (ModelProd H G) _ (I.prod J) (M × N)
      (@MetricSpace.ofRiemannianMetric (E × F) _ _ (ModelProd H G) _ (I.prod J) (M × N) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
          N)) _ _)
      _ _ := by
  let _ : MetricSpace (M × N) :=
    @MetricSpace.ofRiemannianMetric (E × F) _ _ (ModelProd H G) _ (I.prod J) (M × N) _ _ _ _
      (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
        N)) _ _
  intro p; obtain ⟨s₁, hs₁p, hs₁d⟩ := hM p.1; obtain ⟨s₂, hs₂p, hs₂d⟩ := hN p.2
  refine ⟨s₁.prodCongr s₂, by rw [RiemannianIsometry.prodCongr_apply]; exact Prod.ext hs₁p hs₂p,
    by ext v
       change mfderiv (I.prod J) (I.prod J) ⇑(s₁.prodCongr s₂) p v = _
       rw [RiemannianIsometry.coe_prodCongr,
         mfderiv_prodMap (s₁.mdifferentiableAt p.1) (s₂.mdifferentiableAt p.2), hs₁d, hs₂d]
       apply Prod.ext <;> rfl⟩

/-- Nonpositive sectional curvature is preserved by Riemannian products. -/
theorem HasNonposSectionalCurvature.prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [PreconnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [PreconnectedSpace N]
    (hM : HasNonposSectionalCurvature I M) (hN : HasNonposSectionalCurvature J N) :
    @HasNonposSectionalCurvature (E × F) _ _ _ (ModelProd H G) _ (I.prod J) (M × N)
      (@MetricSpace.ofRiemannianMetric (E × F) _ _ (ModelProd H G) _ (I.prod J) (M × N) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
          N)) _ _)
      _ _ _ (TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
        N)) :=
  fun p u v ↦ by
    rw [TauCeti.Manifold.inner_tangentSpace_prod,
      TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]
    exact add_nonpos (hM p.1 _ _) (hN p.2 _ _)

/-- Strictly negative Ricci curvature is preserved by Riemannian products. -/
theorem HasNegRicciCurvature.prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [PreconnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [PreconnectedSpace N]
    (hM : HasNegRicciCurvature I M) (hN : HasNegRicciCurvature J N) :
    @HasNegRicciCurvature (E × F) _ _ _ (ModelProd H G) _ (I.prod J) (M × N)
      (@MetricSpace.ofRiemannianMetric (E × F) _ _ (ModelProd H G) _ (I.prod J) (M × N) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
          N)) _ _)
      _ _ _ (TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
        N)) := by
  intro p v hv; rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod]
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  have hne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
    by_contra h; push Not at h
    exact hv ((TauCeti.Manifold.tangentSpaceProdEquiv p).injective
      ((Prod.ext h.1 h.2).trans (map_zero _).symm))
  rcases hne with h1 | h2
  · exact add_neg_of_neg_of_nonpos (hM p.1 v₁ h1) (by
      by_cases h2 : v₂ = 0
      · rw [h2]; simp
      · exact (hN p.2 v₂ h2).le)
  · exact add_neg_of_nonpos_of_neg (by
      by_cases h1 : v₁ = 0
      · rw [h1]; simp
      · exact (hM p.1 v₁ h1).le) (hN p.2 v₂ h2)

/-- The Riemannian product of two symmetric spaces of non-compact type is of non-compact type. -/
theorem IsNonCompactTypeSymmetricSpace.prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [PreconnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [PreconnectedSpace N]
    (hM : IsNonCompactTypeSymmetricSpace I M) (hN : IsNonCompactTypeSymmetricSpace J N) :
    @IsNonCompactTypeSymmetricSpace (E × F) _ _ _ (ModelProd H G) _ (I.prod J) (M × N)
      (@MetricSpace.ofRiemannianMetric (E × F) _ _ (ModelProd H G) _ (I.prod J) (M × N) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
          N)) _ _)
      _ _ _ (TauCeti.Manifold.instIsContMDiffRiemannianBundleProd (I := I) (J := J) (M := M) (N :=
        N)) := by
  have _ := hM.2.1; have _ := hN.2.1
  exact ⟨IsRiemannianSymmetricSpace.prod hM.1 hN.1, simplyConnectedSpace_prod,
    hM.2.2.1.prod hN.2.2.1, hM.2.2.2.prod hN.2.2.2⟩

/-! ### Concrete Symmetric Space Models and Sharpness Witnesses (`ℝ^n`, `ℍ^{d+1}`, `ℍ² × ℍ²`) -/

section Witnesses

/-- Euclidean space `ℝ^n` is a globally symmetric Riemannian space with geodesic symmetries
`s_p(x) = 2p - x`. -/
@[simp]
theorem isRiemannianSymmetricSpace_euclideanSpace (n : ℕ) :
    IsRiemannianSymmetricSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  intro p
  let negL : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := (-·), invFun := (-·), map_add' := neg_add,
      map_smul' := fun r x ↦ (smul_neg r x).symm, left_inv := neg_neg, right_inv := neg_neg,
      norm_map' := norm_neg }
  let f : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    negL.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ ((2 : ℝ) • p))
  have hfp : f p = p := by change (2 : ℝ) • p + (-p) = p; rw [two_smul]; abel
  refine ⟨f.toRiemannianIsometry, by simp [hfp], ?_⟩
  ext v
  have hf : HasFDerivAt (⇑f) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ) • p) p).add ((hasFDerivAt_id (𝕜 := ℝ) p).neg)
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ext i; simp [f, negL])
  rw [AffineIsometryEquiv.coe_toRiemannianIsometry]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⇑f) p v = _
  rw [hf.hasMFDerivAt.mfderiv]; rfl

/-- Euclidean space `ℝ^n` has nonpositive sectional curvature (`K = 0`). -/
@[simp]
theorem hasNonposSectionalCurvature_euclideanSpace (n : ℕ) :
    HasNonposSectionalCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun _ _ _ ↦ by simp [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]

/-- **Sharpness counterexample:** for every `n ≥ 1`, Euclidean space `ℝ^n` fails strictly
negative Ricci curvature (since `Ric = 0`). -/
@[simp]
theorem not_hasNegRicciCurvature_euclideanSpace_succ (n : ℕ) :
    ¬ HasNegRicciCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))) := by
  intro h
  have hv : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) h0
    change (1 : ℝ) = 0 at this; norm_num at this
  have hlt := h 0 (EuclideanSpace.single 0 1) hv
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space] at hlt
  exact lt_irrefl 0 (show (0 : ℝ) < 0 from hlt)

private theorem upperHalfSpaceSymmAt (d : ℕ)
    (p : UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :
    ∃ s : RiemannianIsometry 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))),
      s p = p ∧ mfderiv 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) s p =
        -ContinuousLinearMap.id ℝ
          (TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) p) := by
  let a := (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).fst
  let R := UpperHalfSpace.height p
  have hR : R ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  let negE : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := (-·), invFun := (-·), map_add' := neg_add,
      map_smul' := fun r x ↦ (smul_neg r x).symm, left_inv := neg_neg, right_inv := neg_neg,
      norm_map' := norm_neg }
  let inv := UpperHalfSpace.inversion a R hR
  let refl := UpperHalfSpace.similarity 1 one_pos negE ((2 : ℝ) • a)
  have hrefl_p : refl p = p := UpperHalfSpace.ext_fst_height
    (by simp [refl, negE, a, two_smul]) (by simp [refl])
  have hsub : (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) - WithLp.toLp 2 (a, (0 : ℝ)) =
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), R) :=
    (WithLp.ext_iff 2).2 (Prod.ext (by simp [a]) (by simp [R]))
  have hdist : dist (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (WithLp.toLp 2 (a, (0 : ℝ))) = R := by
    rw [dist_eq_norm, hsub, norm_eq_sqrt_real_inner]
    simp [R, Real.sqrt_sq (UpperHalfSpace.height_pos p).le]
  have hinv_p : inv p = p := UpperHalfSpace.ext (by
    simp only [inv, UpperHalfSpace.coe_inversion_apply, EuclideanGeometry.inversion_def, hdist,
      div_self hR, one_pow, one_smul, vsub_eq_sub, vadd_eq_add]
    exact sub_add_cancel _ _)
  refine ⟨inv * refl, by rw [RiemannianIsometry.mul_apply, hrefl_p, hinv_p], ?_⟩
  ext v
  change mfderiv 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (⇑(inv * refl)) p v = -v
  rw [show ⇑(inv * refl) = ⇑inv ∘ ⇑refl from funext fun q ↦ RiemannianIsometry.mul_apply inv refl q,
    mfderiv_comp p (inv.mdifferentiableAt (refl p)) (refl.mdifferentiableAt p),
    ContinuousLinearMap.comp_apply]
  have hrefl_d : tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (refl p)
      (mfderiv 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) refl p v) =
      WithLp.toLp 2 (-(tangentSpaceCastModel _ p v).fst, (tangentSpaceCastModel _ p v).snd) := by
    let L := LinearIsometryEquiv.withLpProdCongr 2 negE (.refl ℝ ℝ)
    have hA : HasFDerivAt (fun q ↦ L.toContinuousLinearMap q + WithLp.toLp 2 ((2 : ℝ) • a, (0 : ℝ)))
        L.toContinuousLinearMap (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      L.toContinuousLinearMap.hasFDerivAt.add_const (WithLp.toLp 2 ((2 : ℝ) • a, (0 : ℝ)))
    have hcomp : UpperHalfSpace.coe ∘ (refl : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) → _) =
        (fun q ↦ L.toContinuousLinearMap q + WithLp.toLp 2 ((2 : ℝ) • a, (0 : ℝ))) ∘
          UpperHalfSpace.coe := by
      ext q : 1
      exact (WithLp.ext_iff 2).2 (Prod.ext
        (by simp [L, refl, UpperHalfSpace.coe_similarity_apply])
        (by simp [L, refl, UpperHalfSpace.coe_similarity_apply]))
    simpa [L, negE] using UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hA hcomp v
  have h1 := UpperHalfSpace.tangentSpaceCastModel_mfderiv_inversion a R hR (refl p)
    (mfderiv 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) refl p v)
  rw [hrefl_d, hrefl_p, hdist, div_self hR, one_pow, one_smul, hsub] at h1
  have href_eq : (ℝ ∙ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), R))ᗮ.reflection
      (WithLp.toLp 2 (-(tangentSpaceCastModel _ p v).fst, (tangentSpaceCastModel _ p v).snd)) =
      -(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) p v) := by
    let u := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) p v
    have hdecomp : WithLp.toLp 2 (-u.fst, u.snd) =
        WithLp.toLp 2 (-u.fst, (0 : ℝ)) + WithLp.toLp 2 (0, u.snd) :=
      (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
    have horth : WithLp.toLp 2 (-u.fst, (0 : ℝ)) ∈
        (ℝ ∙ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), R))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; simp
    have hspan : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), u.snd) ∈
        (ℝ ∙ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), R)) :=
      Submodule.mem_span_singleton.2 ⟨u.snd / R, (WithLp.ext_iff 2).2
        (Prod.ext (by simp) (by simp [div_mul_cancel₀ _ hR]))⟩
    change (ℝ ∙ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), R))ᗮ.reflection
      (WithLp.toLp 2 (-u.fst, u.snd)) = -u
    rw [hdecomp, map_add, Submodule.reflection_mem_subspace_eq_self horth,
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hspan]
    exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  rw [href_eq] at h1; rw [hrefl_p]
  exact (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (inv p)).injective h1

/-- The real hyperbolic upper half-space `ℍ^{d+1}` is a globally symmetric Riemannian space. -/
theorem isRiemannianSymmetricSpace_upperHalfSpace (d : ℕ) :
    @IsRiemannianSymmetricSpace (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _ _
      (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      (MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))))
      _ _ :=
  upperHalfSpaceSymmAt d

/-- The real hyperbolic upper half-space `ℍ^{d+1}` has nonpositive sectional curvature
(`K = -1 ≤ 0`). -/
theorem hasNonposSectionalCurvature_upperHalfSpace (d : ℕ) :
    @HasNonposSectionalCurvature (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _ _ _
      (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      (MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))))
      _ _ _ _ := by
  intro p u v
  rw [UpperHalfSpace.curvatureTensor_eq]
  simp only [neg_smul, one_smul, inner_neg_left, inner_sub_left, real_inner_smul_left]
  have hcs := abs_real_inner_le_norm u v
  have hsq : (inner ℝ u v) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    calc (inner ℝ u v) ^ 2 = |inner ℝ u v| ^ 2 := (sq_abs _).symm
      _ ≤ (‖u‖ * ‖v‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (inner ℝ u v), hcs]) hcs
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u] at *
  nlinarith

/-- For `d ≥ 1`, the real hyperbolic upper half-space `ℍ^{d+1}` has strictly negative Ricci
curvature (`Ric = -d · g < 0`). -/
theorem hasNegRicciCurvature_upperHalfSpace (d : ℕ) (hd : 1 ≤ d) :
    @HasNegRicciCurvature (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _ _ _
      (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      (MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))))
      _ _ _ _ := by
  intro p v hv; rw [UpperHalfSpace.ricciTensor_eq, finrank_euclideanSpace_fin]
  have hpos : (0 : ℝ) < inner ℝ v v := real_inner_self_pos.2 hv
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  nlinarith

/-- For `d ≥ 1`, the real hyperbolic upper half-space `ℍ^{d+1}` is a symmetric space of
non-compact type. -/
theorem isNonCompactTypeSymmetricSpace_upperHalfSpace (d : ℕ) (hd : 1 ≤ d) :
    @IsNonCompactTypeSymmetricSpace (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _ _ _
      (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) _
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      (MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))))
      _ _ _ _ :=
  ⟨isRiemannianSymmetricSpace_upperHalfSpace d, SimplyConnectedSpace.ofContractible _,
    hasNonposSectionalCurvature_upperHalfSpace d, hasNegRicciCurvature_upperHalfSpace d hd⟩

private abbrev H2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))

private noncomputable abbrev I2 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))

private noncomputable def uhsPt (a : EuclideanSpace ℝ (Fin 1)) (u : ℝ) : H2 :=
  UpperHalfSpace.mk (WithLp.toLp 2 (a, Real.exp u)) (by simpa using Real.exp_pos u)

private theorem uhsPt_coe (a : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    (uhsPt a u : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) = WithLp.toLp 2 (a, Real.exp u) :=
  UpperHalfSpace.coe_mk _ _

private theorem uhsPt_height (a : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    UpperHalfSpace.height (uhsPt a u) = Real.exp u :=
  UpperHalfSpace.height_mk _ _

private noncomputable def h2ProdMap (x : EuclideanSpace ℝ (Fin 4)) : H2 × H2 :=
  (uhsPt (EuclideanSpace.single (0 : Fin 1) (x 0)) (x 1),
   uhsPt (EuclideanSpace.single (0 : Fin 1) (x 2)) (x 3))

private noncomputable def h2ProdInv (p : H2 × H2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(p.1 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0,
    Real.log (UpperHalfSpace.height p.1),
    (p.2 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0,
    Real.log (UpperHalfSpace.height p.2)]

private theorem h2ProdInv_h2ProdMap (x : EuclideanSpace ℝ (Fin 4)) :
    h2ProdInv (h2ProdMap x) = x := by
  ext i; fin_cases i <;> simp [h2ProdInv, h2ProdMap, uhsPt_coe, uhsPt_height]

private theorem h2ProdMap_h2ProdInv (p : H2 × H2) : h2ProdMap (h2ProdInv p) = p := by
  refine Prod.ext ?_ ?_ <;>
    (apply UpperHalfSpace.ext_fst_height
     · ext i; fin_cases i; simp [h2ProdMap, h2ProdInv, uhsPt_coe]
     · dsimp only [h2ProdMap, h2ProdInv]; rw [uhsPt_height]
       exact Real.exp_log (UpperHalfSpace.height_pos _))

private theorem contMDiff_log_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) ∞
      (fun p : UpperHalfSpace E ↦ Real.log (UpperHalfSpace.height p)) := by
  rw [show (fun p : UpperHalfSpace E ↦ Real.log (UpperHalfSpace.height p)) =
      (fun q : WithLp 2 (E × ℝ) ↦ Real.log q.snd) ∘ UpperHalfSpace.coe from
    funext fun q ↦ by simp]
  intro p
  exact ((WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.log
    (by simpa using (UpperHalfSpace.height_pos p).ne')).contMDiffAt.comp p
    (UpperHalfSpace.contMDiff_coe.of_le le_top p)

private theorem contDiff_uhsVec {n : ℕ} (i j : Fin n) {k : ℕ∞ω} :
    ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (x i), Real.exp (x j)) := by
  have h0 : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x, Real.exp (x j))) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).contDiff.prodMk
      (Real.contDiff_exp.comp
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)
  convert (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm.contDiff.comp
    h0 using 1
  ext x : 1; apply (WithLp.ext_iff 2).2; exact Prod.ext (by ext m; fin_cases m; simp) rfl

private theorem contMDiff_h2ProdMap {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (I2.prod I2) k h2ProdMap := by
  refine (UpperHalfSpace.contMDiff_coe_comp_iff.1 ?_).prodMk
    (UpperHalfSpace.contMDiff_coe_comp_iff.1 ?_)
  · rw [show UpperHalfSpace.coe ∘ (fun x : EuclideanSpace ℝ (Fin 4) ↦
        uhsPt (EuclideanSpace.single (0 : Fin 1) (x 0)) (x 1)) =
        fun x : EuclideanSpace ℝ (Fin 4) ↦
          WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (x 0), Real.exp (x 1)) from
      funext fun x ↦ uhsPt_coe _ _]
    exact (contDiff_uhsVec 0 1).contMDiff
  · rw [show UpperHalfSpace.coe ∘ (fun x : EuclideanSpace ℝ (Fin 4) ↦
        uhsPt (EuclideanSpace.single (0 : Fin 1) (x 2)) (x 3)) =
        fun x : EuclideanSpace ℝ (Fin 4) ↦
          WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (x 2), Real.exp (x 3)) from
      funext fun x ↦ uhsPt_coe _ _]
    exact (contDiff_uhsVec 2 3).contMDiff

private theorem contMDiff_h2ProdInv :
    ContMDiff (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ h2ProdInv := by
  have hfst0 : ContMDiff I2 𝓘(ℝ) ∞
      (fun p : H2 ↦ (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).fst 0) :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)).contDiff.contMDiff.comp
      (UpperHalfSpace.contMDiff_coe.of_le le_top)
  have hc : ∀ i : Fin 4, ContMDiff (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun _ : H2 × H2 ↦ EuclideanSpace.single i (1 : ℝ)) := fun _ ↦ contMDiff_const
  convert (((hfst0.comp (contMDiff_fst (I := I2) (J := I2))).smul (hc 0)).add
      ((contMDiff_log_height.comp (contMDiff_fst (I := I2) (J := I2))).smul (hc 1))).add
    (((hfst0.comp (contMDiff_snd (I := I2) (J := I2))).smul (hc 2)).add
      ((contMDiff_log_height.comp (contMDiff_snd (I := I2) (J := I2))).smul (hc 3))) using 1
  ext p i; fin_cases i <;> simp [h2ProdInv]

private theorem hasMFDerivAt_log_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : UpperHalfSpace E) :
    HasMFDerivAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ)
      (fun q : UpperHalfSpace E ↦ Real.log (UpperHalfSpace.height q)) p
      (((UpperHalfSpace.height p)⁻¹ • WithLp.sndL 2 ℝ E ℝ).comp
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p).toContinuousLinearMap) := by
  refine ⟨(contMDiff_log_height (E := E)).continuous.continuousAt, ?_⟩
  have hf : HasFDerivAt (fun q : WithLp 2 (E × ℝ) ↦ Real.log q.snd)
      ((UpperHalfSpace.height p)⁻¹ • WithLp.sndL 2 ℝ E ℝ) (p : WithLp 2 (E × ℝ)) := by
    simpa [UpperHalfSpace.snd_coe] using (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt.log
      (x := (p : WithLp 2 (E × ℝ)))
      (by simpa [UpperHalfSpace.snd_coe] using (UpperHalfSpace.height_pos p).ne')
  have hmem : (chartAt (WithLp 2 (E × ℝ)) p).target ∈ 𝓝 (p : WithLp 2 (E × ℝ)) :=
    (chartAt (WithLp 2 (E × ℝ)) p).open_target.mem_nhds
      (by simpa [UpperHalfSpace.chartAt_apply] using mem_chart_target (WithLp 2 (E × ℝ)) p)
  have hev : writtenInExtChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) p
      (fun q : UpperHalfSpace E ↦ Real.log (UpperHalfSpace.height q)) =ᶠ[𝓝 (p : WithLp 2 (E × ℝ))]
      fun q : WithLp 2 (E × ℝ) ↦ Real.log q.snd := by
    filter_upwards [hmem] with q hq
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
      modelWithCornersSelf_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq]
    have hsym : ((extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) p).symm q : WithLp 2 (E × ℝ)) = q := by
      rw [extChartAt, OpenPartialHomeomorph.extend_coe_symm]
      simpa [UpperHalfSpace.chartAt_apply] using (chartAt (WithLp 2 (E × ℝ)) p).right_inv hq
    rw [← UpperHalfSpace.snd_coe, hsym]
  rw [show extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) p p = (p : WithLp 2 (E × ℝ)) from
    UpperHalfSpace.chartAt_apply p p]
  exact ((hf.congr_of_eventuallyEq hev).hasFDerivWithinAt
    (s := range 𝓘(ℝ, WithLp 2 (E × ℝ)))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private theorem isometry_flatInH2Prod :
    @Isometry (EuclideanSpace ℝ (Fin 2)) (H2 × H2) inferInstance
      (@MetricSpace.ofRiemannianMetric _ _ _ _ _ (I2.prod I2) (H2 × H2) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I2) (J := I2) (M := H2) (N :=
          H2))
        _ _).toPseudoEMetricSpace
      (fun z ↦ (uhsPt 0 (z 0), uhsPt 0 (z 1))) := by
  let _ : MetricSpace (H2 × H2) := MetricSpace.ofRiemannianMetric (I2.prod I2) (H2 × H2)
  have _ : IsRiemannianManifold (I2.prod I2) (H2 × H2) :=
    isRiemannianManifold_prod_ofRiemannianMetric (I := I2) (J := I2) (M := H2) (N := H2)
  let f₁ : ℝ → H2 := fun u ↦ uhsPt 0 u
  let f : EuclideanSpace ℝ (Fin 2) → H2 × H2 := fun z ↦ (f₁ (z 0), f₁ (z 1))
  let proj : H2 × H2 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 ![Real.log (UpperHalfSpace.height p.1), Real.log (UpperHalfSpace.height p.2)]
  have hcf₁ : ContMDiff 𝓘(ℝ) I2 1 f₁ := by
    refine (UpperHalfSpace.contMDiff_coe_comp_iff (n := 1) (I := 𝓘(ℝ))).1 ?_
    rw [show UpperHalfSpace.coe ∘ f₁ = fun s : ℝ ↦
        WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), Real.exp s) from
      funext fun s ↦ uhsPt_coe 0 s]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm.contDiff.comp
      (contDiff_const.prodMk Real.contDiff_exp)).contMDiff
  have hf₁_d : ∀ u : ℝ, HasMFDerivAt 𝓘(ℝ) I2 f₁ u
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((tangentSpaceCastModel I2 (f₁ u)).symm (WithLp.toLp 2 (0, Real.exp u)))) := fun u ↦ by
    have hL₀ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm.hasFDerivAt.comp
        u ((hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 1)) u).prodMk
          (Real.hasDerivAt_exp u).hasFDerivAt)
    have hL_eq : (↑(WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm ∘SL
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp u))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), Real.exp u)) :=
      ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
    rw [hL_eq] at hL₀
    refine ⟨hcf₁.continuous.continuousAt,
      hL₀.hasFDerivWithinAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) ?_⟩ <;>
      simp [writtenInExtChartAt, UpperHalfSpace.chartAt_apply, f₁, uhsPt_coe]
  have hf_m : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (I2.prod I2) 1 f :=
    (hcf₁.comp (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff).prodMk
    (hcf₁.comp (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff)
  have hpi : ContMDiff (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 proj := by
    rw [show proj = fun p : H2 × H2 ↦
        Real.log (UpperHalfSpace.height p.1) • EuclideanSpace.single 0 (1 : ℝ) +
          Real.log (UpperHalfSpace.height p.2) • EuclideanSpace.single 1 (1 : ℝ) from
      funext fun p ↦ by ext i; fin_cases i <;> simp [proj]]
    exact (((contMDiff_log_height.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
      contMDiff_fst).smul contMDiff_const).add
      (((contMDiff_log_height.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
        contMDiff_snd).smul contMDiff_const)
  have hpi_bound : ∀ (p : H2 × H2) (v : TangentSpace (I2.prod I2) p),
      ‖mvfderiv (I2.prod I2) proj p v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := fun p v ↦ by
    let L1 := (((UpperHalfSpace.height p.1)⁻¹ •
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (tangentSpaceCastModel I2 p.1).toContinuousLinearMap).comp
      (mfderiv (I2.prod I2) I2 Prod.fst p)
    let L2 := (((UpperHalfSpace.height p.2)⁻¹ •
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (tangentSpaceCastModel I2 p.2).toContinuousLinearMap).comp
      (mfderiv (I2.prod I2) I2 Prod.snd p)
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hsum : HasMFDerivAt (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) proj p
        (L1.smulRight e0 + L2.smulRight e1) := by
      have h1 : HasMFDerivAt (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun q : H2 × H2 ↦ Real.log (UpperHalfSpace.height q.1) • e0) p (L1.smulRight e0) := by
        convert HasMFDerivAt.comp p (I := I2.prod I2) (I' := 𝓘(ℝ))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e0).hasFDerivAt.hasMFDerivAt
          (HasMFDerivAt.comp p (hasMFDerivAt_log_height p.1)
            (hasMFDerivAt_fst (I := I2) (I' := I2) p)) using 1
        · ext q; simp
        · ext u; simp [L1, mfderiv_fst, ContinuousLinearMap.smulRight_apply]; rfl
      have h2 : HasMFDerivAt (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun q : H2 × H2 ↦ Real.log (UpperHalfSpace.height q.2) • e1) p (L2.smulRight e1) := by
        convert HasMFDerivAt.comp p (I := I2.prod I2) (I' := 𝓘(ℝ))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e1).hasFDerivAt.hasMFDerivAt
          (HasMFDerivAt.comp p (hasMFDerivAt_log_height p.2)
            (hasMFDerivAt_snd (I := I2) (I' := I2) p)) using 1
        · ext q; simp
        · ext u; simp [L2, mfderiv_snd, ContinuousLinearMap.smulRight_apply]; rfl
      rw [show proj = fun q : H2 × H2 ↦ Real.log (UpperHalfSpace.height q.1) • e0 +
          Real.log (UpperHalfSpace.height q.2) • e1 from
        funext fun q ↦ by ext i; fin_cases i <;> simp [proj, e0, e1]]
      exact h1.add h2
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hmv : mvfderiv (I2.prod I2) proj p v = L1 v • e0 + L2 v • e1 := by
      change mfderiv (I2.prod I2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) proj p v = _
      rw [hsum.mfderiv]; rfl
    have hsq_mv : ‖mvfderiv (I2.prod I2) proj p v‖ ^ 2 = (L1 v) ^ 2 + (L2 v) ^ 2 := by
      rw [hmv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0, e1]
    have hv1 : L1 v =
      (tangentSpaceCastModel I2 p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1).snd /
        UpperHalfSpace.height p.1 := by simp [L1, div_eq_inv_mul]; rfl
    have hv2 : L2 v =
      (tangentSpaceCastModel I2 p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2).snd /
        UpperHalfSpace.height p.2 := by simp [L2, div_eq_inv_mul]; rfl
    have hsnd_le : ∀ u : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ), u.snd ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      have h1 : 0 ≤ inner ℝ u.ofLp.1 u.ofLp.1 := real_inner_self_nonneg
      have h2 : inner ℝ u.ofLp.2 u.ofLp.2 = u.snd ^ 2 := by
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl
      linarith
    have h1_le : (L1 v) ^ 2 ≤ ‖(TauCeti.Manifold.tangentSpaceProdEquiv (I := I2) (J :=
      I2) p v).1‖ ^ 2 := by
      rw [hv1, div_pow, UpperHalfSpace.norm_def, div_pow]
      exact div_le_div_of_nonneg_right (hsnd_le _) (sq_nonneg _)
    have h2_le : (L2 v) ^ 2 ≤ ‖(TauCeti.Manifold.tangentSpaceProdEquiv (I := I2) (J :=
      I2) p v).2‖ ^ 2 := by
      rw [hv2, div_pow, UpperHalfSpace.norm_def, div_pow]
      exact div_le_div_of_nonneg_right (hsnd_le _) (sq_nonneg _)
    have hv_sq : ‖v‖ ^ 2 =
        ‖(TauCeti.Manifold.tangentSpaceProdEquiv (I := I2) (J := I2) p v).1‖ ^ 2 +
          ‖(TauCeti.Manifold.tangentSpaceProdEquiv (I := I2) (J := I2) p v).2‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq]; exact TauCeti.Manifold.inner_tangentSpace_prod p v v
    linarith
  intro x y; apply le_antisymm
  · have hle := IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I2.prod I2) (M := H2 × H2)
        (f := f) (a := x) (b := y) (C := ‖y - x‖) (fun z _ ↦ hf_m z) fun z _ ↦ ?_
    · simpa [edist_dist, dist_eq_norm, norm_sub_rev] using hle
    · let d0 := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((tangentSpaceCastModel I2 (f₁ (z 0))).symm (WithLp.toLp 2 (0, Real.exp (z 0))))).comp
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      let d1 := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((tangentSpaceCastModel I2 (f₁ (z 1))).symm (WithLp.toLp 2 (0, Real.exp (z 1))))).comp
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      have hfp : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (I2.prod I2) f z (d0.prod d1) :=
        ((hf₁_d (z 0)).comp z
          (EuclideanSpace.proj 0 :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).prodMk
        ((hf₁_d (z 1)).comp z
          (EuclideanSpace.proj 1 :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt)
      have hc_norm : ∀ (u c : ℝ),
          inner ℝ (c • (tangentSpaceCastModel I2 (f₁ u)).symm (WithLp.toLp 2 (0, Real.exp u)))
            (c • (tangentSpaceCastModel I2 (f₁ u)).symm (WithLp.toLp 2 (0, Real.exp u))) =
            c ^ 2 := fun u c ↦ by
        rw [real_inner_self_eq_norm_sq, norm_smul, UpperHalfSpace.norm_def]
        have hnr : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), Real.exp u)‖ = Real.exp u := by
          rw [norm_eq_sqrt_real_inner, WithLp.prod_inner_apply]
          simp [Real.sqrt_sq (Real.exp_pos u).le]
        rw [show (tangentSpaceCastModel I2 (f₁ u))
            ((tangentSpaceCastModel I2 (f₁ u)).symm (WithLp.toLp 2 (0, Real.exp u))) =
            WithLp.toLp 2 (0, Real.exp u) from (tangentSpaceCastModel I2 (f₁ u)).apply_symm_apply _,
          hnr, show UpperHalfSpace.height (f₁ u) = Real.exp u from uhsPt_height 0 u,
          div_self (Real.exp_pos u).ne', mul_one, Real.norm_eq_abs, sq_abs]
      rw [hfp.mfderiv, norm_eq_sqrt_real_inner, TauCeti.Manifold.inner_tangentSpace_prod,
        TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      change Real.sqrt (inner ℝ (d0 (y - x)) (d0 (y - x)) + inner ℝ (d1 (y - x)) (d1 (y - x))) ≤
        ‖y - x‖
      simp only [d0, d1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, PiLp.proj_apply]
      rw [hc_norm (z 0) ((y - x) 0), hc_norm (z 1) ((y - x) 1),
        show ((y - x) 0) ^ 2 + ((y - x) 1) ^ 2 = ‖y - x‖ ^ 2 by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp, Real.sqrt_sq (norm_nonneg _)]
  · have hcomp : ∀ z, proj (f z) = z := fun z ↦ by
      ext i; fin_cases i <;> simp [proj, f, f₁, uhsPt_height]
    have hlip := TauCeti.Manifold.edist_le_mul_riemannianEDist hpi one_ne_zero hpi_bound (f x) (f y)
    rwa [hcomp x, hcomp y, ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := I2.prod I2)]
      at hlip

/-- The Riemannian product of two real hyperbolic upper half-spaces `ℍ^{d₁+1} × ℍ^{d₂+1}` is
complete with respect to `MetricSpace.ofRiemannianMetric`. -/
theorem completeSpace_upperHalfSpace_prod (d₁ d₂ : ℕ) :
    @CompleteSpace
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d₁)) × UpperHalfSpace (EuclideanSpace ℝ (Fin d₂)))
      (@MetricSpace.ofRiemannianMetric _ _ _ _ _
        (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ)).prod
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d₂) × ℝ)))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d₁)) × UpperHalfSpace (EuclideanSpace ℝ (Fin d₂)))
        _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd
          (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ)))
          (J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d₂) × ℝ)))
          (M := UpperHalfSpace (EuclideanSpace ℝ (Fin d₁)))
          (N := UpperHalfSpace (EuclideanSpace ℝ (Fin d₂))))
        _ _).toPseudoMetricSpace.toUniformSpace :=
  @completeSpace_prod_ofRiemannianMetric _ _ _ _ _
    𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ))
    (UpperHalfSpace (EuclideanSpace ℝ (Fin d₁))) (MetricSpace.ofRiemannianMetric _ _)
    _ _ _ _ _ _ UpperHalfSpace.completeSpace_of_riemannianMetric _ _ _ _ _
    𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d₂) × ℝ))
    (UpperHalfSpace (EuclideanSpace ℝ (Fin d₂))) (MetricSpace.ofRiemannianMetric _ _)
    _ _ _ _ _ _ UpperHalfSpace.completeSpace_of_riemannianMetric

private noncomputable def h2PullField (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let e3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  Real.exp (-2 * p 1) • (e0.smulRight e0) + e1.smulRight e1 +
    Real.exp (-2 * p 3) • (e2.smulRight e2) + e3.smulRight e3

private theorem h2PullField_apply (p v w : EuclideanSpace ℝ (Fin 4)) :
    h2PullField p v w = Real.exp (-2 * p 1) * (v 0 * w 0) + v 1 * w 1 +
      Real.exp (-2 * p 3) * (v 2 * w 2) + v 3 * w 3 := by
  simp only [h2PullField, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]

private theorem contDiff_h2PullField : ContDiff ℝ ∞ h2PullField := by
  have hexp : ∀ i : Fin 4,
      ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * p i) :=
    fun i ↦ Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff)
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞
      (fun _ : EuclideanSpace ℝ (Fin 4) ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) := fun _ ↦ contDiff_const
  unfold h2PullField
  exact ((((hexp 1).smul (hc 0)).add (hc 1)).add ((hexp 3).smul (hc 2))).add (hc 3)

private noncomputable def h2PullMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : EuclideanSpace ℝ (Fin 4) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  coerciveRiemannianMetric h2PullField contDiff_h2PullField
    (fun p v w ↦ by simp only [h2PullField_apply]; ring)
    fun p ↦ ⟨min (Real.exp (-2 * p 1)) (min (Real.exp (-2 * p 3)) 1), by positivity, fun v ↦ by
      rw [mul_assoc, ← sq, h2PullField_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have ha : min (Real.exp (-2 * p 1)) (min (Real.exp (-2 * p 3)) 1) ≤ Real.exp (-2 * p 1) :=
        min_le_left _ _
      have hb : min (Real.exp (-2 * p 1)) (min (Real.exp (-2 * p 3)) 1) ≤ Real.exp (-2 * p 3) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hc : min (Real.exp (-2 * p 1)) (min (Real.exp (-2 * p 3)) 1) ≤ 1 :=
        (min_le_right _ _).trans (min_le_right _ _)
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]⟩

private theorem tangentSpaceCastModel_mfderiv_uhsPt (i j : Fin 4) (p : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p) :
    tangentSpaceCastModel I2 (uhsPt (EuclideanSpace.single 0 (p i)) (p j))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2
          (fun x : EuclideanSpace ℝ (Fin 4) ↦ uhsPt (EuclideanSpace.single 0 (x i)) (x j)) p v) =
      WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1)
          ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v) i),
        Real.exp (p j) * (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v) j) := by
  let f : EuclideanSpace ℝ (Fin 4) → H2 := fun x ↦ uhsPt (EuclideanSpace.single 0 (x i)) (x j)
  let e1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let e2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    Real.exp (p j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm.toContinuousLinearMap
      |>.comp (e1.prod e2)
  have hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f p :=
    (UpperHalfSpace.contMDiff_coe_comp_iff.1 (by
      convert (contDiff_uhsVec (n := 4) i j (k := ∞)).contMDiff using 1
      ext x : 1; exact uhsPt_coe _ _)).mdifferentiableAt (by simp)
  have hcast := hf.tangentSpaceCastModel_mfderiv_apply v
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (x j)) e2 p := by
    have h2' := (Real.hasDerivAt_exp (p j)).comp_hasFDerivAt p
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    convert h2' using 1; ext w; simp
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦
      WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (x i), Real.exp (x j))) L p :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 1)) ℝ).symm.hasFDerivAt.comp p
        (e1.hasFDerivAt.prodMk h2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦
        (WithLp.ext_iff 2).2 (Prod.ext (by ext k; fin_cases k; simp [e1]) rfl))
  have hev : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 p f =
      fun x : EuclideanSpace ℝ (Fin 4) ↦
        WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (x i), Real.exp (x j)) := by
    ext x : 1
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
      modelWithCornersSelf_coe, id_eq, UpperHalfSpace.chartAt_apply]
    exact uhsPt_coe (EuclideanSpace.single (0 : Fin 1) (x i)) (x j)
  have hfd : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 p f)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p p) = L := by
    rw [hev]; exact hg.fderiv
  rw [hcast, hfd]
  apply (WithLp.ext_iff 2).2
  refine Prod.ext (by ext k; fin_cases k; simp [L, e1]) ?_
  simp [L]; rfl

private theorem h2PullMetric_inner (p : EuclideanSpace ℝ (Fin 4))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p) :
    h2PullMetric.inner p v w =
      h2PullField p
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v)
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p w) :=
  coerciveRiemannianMetric_inner h2PullField contDiff_h2PullField _ _ p v w

private theorem h2Prod_coord_inner (i j : Fin 4) (p : EuclideanSpace ℝ (Fin 4))
    (v₀ w₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p) :
    ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ uhsPt (EuclideanSpace.single 0 (y i)) (y j)) p v₀,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ uhsPt (EuclideanSpace.single 0 (y i)) (y j)) p w₀⟫_ℝ =
      Real.exp (-2 * p j) * ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v₀) i *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p w₀) i) +
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v₀) j *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p w₀) j := by
  rw [UpperHalfSpace.inner_def, tangentSpaceCastModel_mfderiv_uhsPt i j p v₀,
    tangentSpaceCastModel_mfderiv_uhsPt i j p w₀, WithLp.prod_inner_apply]
  simp only [uhsPt_height, RCLike.inner_apply, conj_trivial]
  have hsingle : ⟪EuclideanSpace.single (0 : Fin 1)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v₀) i),
      EuclideanSpace.single (0 : Fin 1)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p w₀) i)⟫_ℝ =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p v₀) i *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p w₀) i := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  rw [hsingle, show Real.exp (-2 * p j) = (Real.exp (p j) ^ 2)⁻¹ by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf]
  field_simp [(Real.exp_pos (p j)).ne']

private noncomputable def h2PullIso :
    RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (I2.prod I2)
      (WithMetric h2PullMetric) (H2 × H2) where
  toFun := h2ProdMap ∘ WithMetric.ofWithMetric
  invFun := WithMetric.toWithMetric h2PullMetric ∘ h2ProdInv
  left_inv x := by simp [h2ProdInv_h2ProdMap]
  right_inv p := by simp [h2ProdMap_h2ProdInv]
  contMDiff_toFun := (contMDiff_h2ProdMap (k := (∞ : ℕ∞ω))).comp WithMetric.contMDiff_ofWithMetric
  contMDiff_invFun := WithMetric.contMDiff_toWithMetric.comp contMDiff_h2ProdInv
  inner_mfderiv' x v w := by
    let p := x.ofWithMetric
    let v₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        WithMetric.ofWithMetric x v
    let w₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        WithMetric.ofWithMetric x w
    let f1 : EuclideanSpace ℝ (Fin 4) → H2 := fun y ↦ uhsPt (EuclideanSpace.single 0 (y 0)) (y 1)
    let f2 : EuclideanSpace ℝ (Fin 4) → H2 := fun y ↦ uhsPt (EuclideanSpace.single 0 (y 2)) (y 3)
    have hf1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 ∞ f1 :=
      (UpperHalfSpace.contMDiff_coe_comp_iff (n := ∞)
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))).1
        (by convert (contDiff_uhsVec (n := 4) 0 1 (k := ∞)).contMDiff using 1
            ext y : 1; exact uhsPt_coe _ _)
    have hf2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 ∞ f2 :=
      (UpperHalfSpace.contMDiff_coe_comp_iff (n := ∞)
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))).1
        (by convert (contDiff_uhsVec (n := 4) 2 3 (k := ∞)).contMDiff using 1
            ext y : 1; exact uhsPt_coe _ _)
    have hm := mfderiv_prodMk (hf1.mdifferentiable (by simp) p)
      (hf2.mdifferentiable (by simp) p)
    have hcomp1 : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (I2.prod I2)
          (h2ProdMap ∘ WithMetric.ofWithMetric) x u =
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := I2) (J := I2) (h2ProdMap p)).symm
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f1 p
             (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
               WithMetric.ofWithMetric x u),
           mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f2 p
             (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
               WithMetric.ofWithMetric x u)) := fun u ↦ by
      rw [mfderiv_comp x ((contMDiff_h2ProdMap (k := (∞ : ℕ∞ω))).mdifferentiable (by simp) p)
        ((WithMetric.contMDiff_ofWithMetric (k := (∞ : ℕ∞ω))).mdifferentiable (by simp) x),
        ContinuousLinearMap.comp_apply]
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (I2.prod I2) (fun y ↦ (f1 y, f2 y)) p _ = _
      rw [hm]; exact (TauCeti.Manifold.tangentSpaceProdEquiv (I := I2) (J :=
        I2) (f1 p, f2 p)).injective
        (by simp; rfl)
    change ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (I2.prod I2)
        (h2ProdMap ∘ WithMetric.ofWithMetric) x v,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (I2.prod I2)
        (h2ProdMap ∘ WithMetric.ofWithMetric) x w⟫_ℝ = inner ℝ v w
    rw [hcomp1 v, hcomp1 w, TauCeti.Manifold.inner_tangentSpace_prod]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    change ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f1 p v₀,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f1 p w₀⟫_ℝ +
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f2 p v₀,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I2 f2 p w₀⟫_ℝ = inner ℝ v w
    rw [h2Prod_coord_inner 0 1 p v₀ w₀, h2Prod_coord_inner 2 3 p v₀ w₀,
      (WithMetric.inner_def x v w).trans (h2PullMetric_inner p v₀ w₀), h2PullField_apply]
    ring

private instance : T3Space (WithMetric h2PullMetric) :=
  (WithMetric.homeomorph h2PullMetric).isEmbedding.t3Space

private instance : ConnectedSpace (WithMetric h2PullMetric) :=
  (WithMetric.homeomorph h2PullMetric).symm.surjective.connectedSpace
    (WithMetric.homeomorph h2PullMetric).symm.continuous

private theorem h2Pull_dist_eq (x y : WithMetric h2PullMetric) :
    @dist (WithMetric h2PullMetric)
        (MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (WithMetric h2PullMetric)).toDist x y =
      @dist (H2 × H2) (@MetricSpace.ofRiemannianMetric _ _ _ _ _ (I2.prod I2) (H2 × H2) _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I2) (J := I2) (M := H2) (N :=
          H2))
        _ _).toDist (h2PullIso x) (h2PullIso y) := by
  let _ : MetricSpace (H2 × H2) :=
    @MetricSpace.ofRiemannianMetric _ _ _ _ _ (I2.prod I2) (H2 × H2) _ _ _ _
      (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I2) (J := I2) (M := H2) (N :=
        H2)) _ _
  have _ : IsRiemannianManifold (I2.prod I2) (H2 × H2) :=
    isRiemannianManifold_prod_ofRiemannianMetric (I := I2) (J := I2) (M := H2) (N := H2)
  let _ : MetricSpace (WithMetric h2PullMetric) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (WithMetric h2PullMetric)
  rw [dist_edist, dist_edist]
  exact congrArg ENNReal.toReal (h2PullIso.riemannianEDist_eq x y).symm

private theorem h2Pull_completeSpace :
    @CompleteSpace (WithMetric h2PullMetric)
      (MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (WithMetric h2PullMetric)).toPseudoMetricSpace.toUniformSpace := by
  let mN : MetricSpace (WithMetric h2PullMetric) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (WithMetric h2PullMetric)
  let mProd : MetricSpace (H2 × H2) :=
    @MetricSpace.ofRiemannianMetric _ _ _ _ _ (I2.prod I2) (H2 × H2) _ _ _ _
      (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I2) (J := I2) (M := H2) (N :=
        H2)) _ _
  refine @Metric.complete_of_cauchySeq_tendsto (WithMetric h2PullMetric) mN.toPseudoMetricSpace
    fun u hu ↦ ?_
  have hu' : @CauchySeq (H2 × H2) ℕ mProd.toPseudoMetricSpace.toUniformSpace _
      (fun n ↦ h2PullIso (u n)) :=
    (@Metric.cauchySeq_iff (H2 × H2) ℕ mProd.toPseudoMetricSpace _ _ _).2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := (@Metric.cauchySeq_iff _ ℕ mN.toPseudoMetricSpace _ _ u).1 hu ε hε
      exact ⟨N₀, fun m hm n hn ↦ by rw [← h2Pull_dist_eq]; exact hN₀ m hm n hn⟩
  obtain ⟨p, hp⟩ := @CompleteSpace.complete (H2 × H2) mProd.toPseudoMetricSpace.toUniformSpace
    (completeSpace_upperHalfSpace_prod 1 1) _ hu'
  refine ⟨h2PullIso.symm p, (@Metric.tendsto_atTop _ ℕ mN.toPseudoMetricSpace _ _ u
    (h2PullIso.symm p)).2 fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := (@Metric.tendsto_atTop (H2 × H2) ℕ mProd.toPseudoMetricSpace _ _ _ p).1
    hp ε hε
  exact ⟨N₀, fun n hn ↦ by rw [h2Pull_dist_eq, h2PullIso.apply_symm_apply]; exact hN₀ n hn⟩

private theorem mfderiv_conj_neg_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (s : RiemannianIsometry J J N N) (x : M)
    (hsp : s (Φ x) = Φ x)
    (hds : mfderiv J J s (Φ x) = -ContinuousLinearMap.id ℝ (TangentSpace J (Φ x))) :
    mfderiv I I (Φ.trans (s.trans Φ.symm)) x =
      -ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v
  change (mfderiv I I (⇑(Φ.trans (s.trans Φ.symm))) x v : E) =
    ((-ContinuousLinearMap.id ℝ (TangentSpace I x)) v : E)
  rw [show ⇑(Φ.trans (s.trans Φ.symm)) = ⇑(s.trans Φ.symm) ∘ ⇑Φ from
      funext fun y ↦ RiemannianIsometry.trans_apply _ _ y,
    mfderiv_comp x ((s.trans Φ.symm).mdifferentiableAt (Φ x)) (Φ.mdifferentiableAt x),
    ContinuousLinearMap.comp_apply,
    show ⇑(s.trans Φ.symm) = ⇑Φ.symm ∘ ⇑s from
      funext fun y ↦ RiemannianIsometry.trans_apply _ _ y,
    mfderiv_comp (Φ x) (Φ.symm.mdifferentiableAt (s (Φ x))) (s.mdifferentiableAt (Φ x)),
    ContinuousLinearMap.comp_apply, hds, hsp,
    neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hc := mfderiv_comp x (Φ.symm.mdifferentiableAt (Φ x)) (Φ.mdifferentiableAt x)
  rw [show ⇑Φ.symm ∘ ⇑Φ = id from funext fun y ↦ Φ.symm_apply_apply y, mfderiv_id] at hc
  change -((mfderiv J I (⇑Φ.symm) (Φ x) ∘SL mfderiv I J (⇑Φ) x) v : E) = _
  rw [← hc]; rfl

private theorem h2PullSymmAt (x : WithMetric h2PullMetric) :
    ∃ s : RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (WithMetric h2PullMetric) (WithMetric h2PullMetric),
      s x = x ∧ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) s x =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) := by
  obtain ⟨s₁, hs₁p, hs₁d⟩ := upperHalfSpaceSymmAt 1 (h2PullIso x).1
  obtain ⟨s₂, hs₂p, hs₂d⟩ := upperHalfSpaceSymmAt 1 (h2PullIso x).2
  let s := s₁.prodCongr s₂
  have hsp : s (h2PullIso x) = h2PullIso x := by
    rw [RiemannianIsometry.prodCongr_apply]; exact Prod.ext hs₁p hs₂p
  have hds : mfderiv (I2.prod I2) (I2.prod I2) s (h2PullIso x) =
      -ContinuousLinearMap.id ℝ (TangentSpace (I2.prod I2) (h2PullIso x)) := by
    ext v
    change mfderiv (I2.prod I2) (I2.prod I2) ⇑(s₁.prodCongr s₂) (h2PullIso x) v = _
    rw [RiemannianIsometry.coe_prodCongr,
      mfderiv_prodMap (s₁.mdifferentiableAt _) (s₂.mdifferentiableAt _), hs₁d, hs₂d]
    apply Prod.ext <;> rfl
  refine ⟨h2PullIso.trans (s.trans h2PullIso.symm), ?_, mfderiv_conj_neg_id h2PullIso s x hsp hds⟩
  rw [RiemannianIsometry.trans_apply, RiemannianIsometry.trans_apply, hsp,
    h2PullIso.symm_apply_apply]

private theorem h2Pull_nonCompact :
    @IsNonCompactTypeSymmetricSpace (EuclideanSpace ℝ (Fin 4)) _ _ _ (EuclideanSpace ℝ (Fin 4)) _
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (WithMetric h2PullMetric)
      (MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (WithMetric h2PullMetric))
      _ _ _ _ := by
  let _ : MetricSpace H2 := MetricSpace.ofRiemannianMetric I2 H2
  let _ : MetricSpace (H2 × H2) := MetricSpace.ofRiemannianMetric (I2.prod I2) (H2 × H2)
  have hSecProd := (hasNonposSectionalCurvature_upperHalfSpace 1).prod
    (hasNonposSectionalCurvature_upperHalfSpace 1)
  have hRicProd := (hasNegRicciCurvature_upperHalfSpace 1 le_rfl).prod
    (hasNegRicciCurvature_upperHalfSpace 1 le_rfl)
  refine ⟨h2PullSymmAt, @SimplyConnectedSpace.ofContractible _ _
    (WithMetric.homeomorph h2PullMetric).contractibleSpace, fun x u v ↦ ?_, fun x v hv ↦ ?_⟩
  · rw [← h2PullIso.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv]
    exact hSecProd (h2PullIso x) _ _
  · rw [← h2PullIso.isLocalRiemannianIsometry.ricciTensor_mfderiv]
    refine hRicProd (h2PullIso x) _ fun h0 ↦ hv ?_
    have hc := mfderiv_comp x (h2PullIso.symm.mdifferentiableAt (h2PullIso x))
      (h2PullIso.mdifferentiableAt x)
    rw [show ⇑h2PullIso.symm ∘ ⇑h2PullIso = id from funext fun y ↦ h2PullIso.symm_apply_apply y,
      mfderiv_id] at hc
    have hv' := DFunLike.congr_fun hc.symm v
    change mfderiv _ _ (⇑h2PullIso.symm) (h2PullIso x) (mfderiv _ _ (⇑h2PullIso) x v) = v at hv'
    rw [h0, map_zero] at hv'; exact hv'.symm

private noncomputable def h2ProdZeroIso :
    RiemannianIsometry (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
      (H2 × H2) (EuclideanSpace ℝ (Fin 0) × (H2 × H2)) where
  toFun p := (0, p)
  invFun q := q.2
  left_inv _ := rfl
  right_inv q := Prod.ext (Subsingleton.elim _ _) rfl
  contMDiff_toFun := contMDiff_const.prodMk contMDiff_id
  contMDiff_invFun := contMDiff_snd
  inner_mfderiv' p v w := by
    change ⟪mfderiv (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
        (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) p v,
      mfderiv (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
        (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) p w⟫_ℝ = ⟪v, w⟫_ℝ
    have hprod := TauCeti.Manifold.inner_tangentSpace_prod (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      (J := I2.prod I2) (M := EuclideanSpace ℝ (Fin 0)) (N := H2 × H2) (0, p)
      (mfderiv (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
        (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) p v)
      (mfderiv (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
        (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) p w)
    have h1 : ∀ u : TangentSpace (I2.prod I2) p,
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (J :=
          I2.prod I2)
          (0, p) (mfderiv (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
            (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) p u)).1 = 0 := fun _ ↦
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))) _ _
    have h2 : ∀ u : TangentSpace (I2.prod I2) p,
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (J :=
          I2.prod I2)
          (0, p) (mfderiv (I2.prod I2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2))
            (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) p u)).2 = u := fun u ↦ by
      have hc := mfderiv_comp p (I := I2.prod I2)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (I2.prod I2)) (I'' := I2.prod I2)
        (mdifferentiableAt_snd (x := ((0 : EuclideanSpace ℝ (Fin 0)), p)))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      rw [show Prod.snd ∘ (fun q : H2 × H2 ↦ ((0 : EuclideanSpace ℝ (Fin 0)), q)) = id from rfl,
        mfderiv_id] at hc
      have hc' := DFunLike.congr_fun hc.symm u
      rw [ContinuousLinearMap.comp_apply, mfderiv_snd] at hc'
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; exact hc'
    rw [hprod, h1 v, h1 w, inner_zero_left, zero_add, h2 v, h2 w]

/-- The product `ℍ² × ℍ²` of two hyperbolic planes has a non-compact factor of rank at least `2`. -/
theorem hasNonCompactFactorRankAtLeastTwo_upperHalfSpace_prod :
    @HasNonCompactFactorRankAtLeastTwo
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) × WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
      _ _ (ModelProd (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
      _
      (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).prod
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) × UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
      (@MetricSpace.ofRiemannianMetric _ _ _ _ _
        (𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).prod
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) × UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
        _ _ _ _
        (TauCeti.Manifold.instIsContinuousRiemannianBundleProd
          (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
          (J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
          (M := UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
          (N := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))))
        _ _)
      _ _ := by
  let _ : MetricSpace H2 := MetricSpace.ofRiemannianMetric I2 H2
  let mProd : MetricSpace (H2 × H2) :=
    @MetricSpace.ofRiemannianMetric _ _ _ _ _ (I2.prod I2) (H2 × H2) _ _ _ _
      (TauCeti.Manifold.instIsContinuousRiemannianBundleProd (I := I2) (J := I2) (M := H2) (N :=
        H2)) _ _
  refine ⟨(isRiemannianSymmetricSpace_upperHalfSpace 1).prod
      (isRiemannianSymmetricSpace_upperHalfSpace 1),
    @simplyConnectedSpace_prod H2 H2 _ _ (SimplyConnectedSpace.ofContractible _)
      (SimplyConnectedSpace.ofContractible _),
    0, 4, EuclideanSpace ℝ (Fin 0), WithMetric h2PullMetric,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (WithMetric h2PullMetric),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    h2Pull_completeSpace, inferInstance, isRiemannianSymmetricSpace_euclideanSpace 0,
    h2Pull_nonCompact, ?_,
    ⟨h2ProdZeroIso.trans ((RiemannianIsometry.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0))).prodCongr h2PullIso.symm)⟩⟩
  refine ⟨h2PullIso.symm ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ (uhsPt 0 (z 0), uhsPt 0 (z 1)), ?_⟩
  let mN : MetricSpace (WithMetric h2PullMetric) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (WithMetric h2PullMetric)
  have hΨsymm : @Isometry (H2 × H2) (WithMetric h2PullMetric)
      mProd.toPseudoEMetricSpace mN.toPseudoEMetricSpace h2PullIso.symm :=
    @Isometry.of_dist_eq _ _ mProd.toPseudoMetricSpace mN.toPseudoMetricSpace h2PullIso.symm
      fun x y ↦ by rw [h2Pull_dist_eq, h2PullIso.apply_symm_apply, h2PullIso.apply_symm_apply]
  exact @Isometry.comp (EuclideanSpace ℝ (Fin 2)) (H2 × H2) (WithMetric h2PullMetric)
    inferInstance mProd.toPseudoEMetricSpace mN.toPseudoEMetricSpace h2PullIso.symm _ hΨsymm
    isometry_flatInH2Prod

end Witnesses

end SymmetricSpaces

end PaperLib.SymmetricSpace
