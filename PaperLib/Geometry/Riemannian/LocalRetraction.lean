/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Local and Global Retractions on Smooth and Riemannian Manifolds

This module develops the general theory of smooth local and global retractions on manifolds and
proves uniform normal-ball and retraction-distance estimates on Riemannian manifolds.

Given a manifold `N` modelled on `(E, H, I)`, a `C^r` **local retraction**
(`Manifold.IsLocalRetraction`) on an open subset `dom ⊆ TN` containing the zero section is a `C^r`
map `retr : TN → N` on `dom` such that `retr ⟨y, 0⟩ = y` and `d(u ↦ retr ⟨y, u⟩)_0 = id` on
`T_y N` for every `y : N`. A global `C^r` **retraction** (`Manifold.IsRetraction`) is a local
retraction with `dom = Set.univ`.

## Main declarations

* `Manifold.IsLocalRetraction`, `Manifold.IsRetraction`: smooth (`C^r`) local and global
  retractions on `TN`, with `Manifold.isLocalRetraction_iff`, `Manifold.isRetraction_def`,
  `Manifold.isRetraction_iff`, `Manifold.IsLocalRetraction.of_le`,
  `Manifold.IsLocalRetraction.mono_dom`, `Manifold.IsLocalRetraction.congr_of_eqOn`,
  `Manifold.IsLocalRetraction.mdifferentiableAt_zero`, `Manifold.IsLocalRetraction.mfderiv_zero`,
  `Manifold.IsLocalRetraction.mfderiv_apply_zero`,
  `Manifold.IsLocalRetraction.curveVelocity_smul_zero`, and
  `Manifold.IsLocalRetraction.isLocalDiffeomorphAt_zero`.
* `Manifold.IsLocalRetraction.mfderiv_zeroSection_apply`,
  `Manifold.sectionLinearization_eq_covariantDerivative_of_eq_zero`,
  `Manifold.sectionLinearization_eq_leviCivitaConnection_of_eq_zero`,
  `Manifold.IsLocalRetraction.hasMFDerivAt_perturbation_sectionLinearization`,
  `Manifold.IsLocalRetraction.hasMFDerivAt_perturbation_of_eq_zero`,
  `Manifold.mfderiv_riemannianLog_apply_self`, `Manifold.hasMFDerivAt_riemannianLog_self`,
  `Manifold.IsLocalRetraction.hasMFDerivAt_riemannianLog_comp_perturbation_zero`,
  `Manifold.IsLocalRetraction.mfderiv_riemannianLog_comp_perturbation_apply_zero`: zero-section
  total differential and Boumal's perturbation chain rule (Lemma 4.21) on `N` and in normal
  coordinates via `TauCeti.Manifold.riemannianExp` and `TauCeti.Manifold.riemannianLog`.
* `Manifold.euclideanRetraction`, `Manifold.isRetraction_euclideanRetraction`,
  `Manifold.isLocalRetraction_riemannianExp`, `Manifold.isRetraction_riemannianExp`,
  `Manifold.isRetraction_riemannianExp_of_compactSpace`: Euclidean addition and `riemannianExp`
  as local and global retractions.
* `Manifold.exists_normalBall_and_retraction_dist_le`,
  `Manifold.exists_normalBall_and_dist_riemannianExp_eq`,
  `Manifold.exists_normalBall_and_retraction_riemannianEDist_le`,
  `Manifold.exists_normalBall_and_riemannianEDist_riemannianExp_eq`: uniform normal-ball and
  retraction distance bounds around any base point `y : N`.
* `Manifold.quadraticRetractionReal`, `Manifold.isRetraction_quadraticRetractionReal`,
  `Manifold.not_dist_quadraticRetractionReal_le_one_mul`,
  `Manifold.isRetraction_riemannianExp_sphere`,
  `Manifold.exists_normalBall_and_riemannianEDist_sphere_eq`,
  `Manifold.not_isNormalDomain_ball_sphere_of_two_pi_lt`,
  `Manifold.scaledEuclideanMap`, `Manifold.isRetraction_scaledEuclideanMap_iff`,
  `Manifold.not_isLocalRetraction_proj`: positive witnesses and sharpness counterexamples on `ℝ`,
  inner-product spaces, and round spheres `Metric.sphere`.
-/

public section

open Bundle CovariantDerivative Function Filter Manifold Metric Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

/-! ### 1. Smooth local and global retractions -/

section RetractionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A `C^r` **local retraction** on `N` over `dom ⊆ TN` is a `C^r` map `retr : TN → N` on an open
neighborhood `dom` of the zero section with `retr ⟨y, 0⟩ = y` and `d(u ↦ retr ⟨y, u⟩)_0 = id`. -/
structure IsLocalRetraction (I : ModelWithCorners ℝ E H)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (r : ℕ∞ω) (dom : Set (TangentBundle I N)) (retr : TangentBundle I N → N) : Prop where
  /-- The domain `dom` is an open subset of `TN`. -/
  isOpen_dom : IsOpen dom
  /-- Every zero vector `(y, 0)` belongs to `dom`. -/
  zero_mem_dom : ∀ y : N, (⟨y, 0⟩ : TangentBundle I N) ∈ dom
  /-- The retraction map is `C^r` on `dom`. -/
  contMDiffOn : ContMDiffOn I.tangent I r retr dom
  /-- Restricting `retr` to `(y, 0)` recovers `y`. -/
  apply_zero : ∀ y : N, retr ⟨y, 0⟩ = y
  /-- Along each fiber `T_y N`, `u ↦ retr ⟨y, u⟩` has differential `id` at `0`. -/
  hasMFDerivAt_zero : ∀ y : N,
    HasMFDerivAt 𝓘(ℝ, TangentSpace I y) I
      (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) 0 (ContinuousLinearMap.id ℝ (TangentSpace I y))

/-- A global `C^r` **retraction** on `N` is a local retraction defined on `Set.univ ⊆ TN`. -/
def IsRetraction (I : ModelWithCorners ℝ E H)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (r : ℕ∞ω) (retr : TangentBundle I N → N) : Prop :=
  IsLocalRetraction I N r Set.univ retr

end RetractionDefs

section RetractionAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  {r s : ℕ∞ω} {dom dom' : Set (TangentBundle I N)} {retr retr' : TangentBundle I N → N}

/-- Unfolding characterization of `Manifold.IsLocalRetraction`. -/
@[grind =]
theorem isLocalRetraction_iff :
    IsLocalRetraction I N r dom retr ↔
      IsOpen dom ∧ (∀ y : N, (⟨y, 0⟩ : TangentBundle I N) ∈ dom) ∧
      ContMDiffOn I.tangent I r retr dom ∧ (∀ y : N, retr ⟨y, 0⟩ = y) ∧
      (∀ y : N, HasMFDerivAt 𝓘(ℝ, TangentSpace I y) I
        (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) 0 (ContinuousLinearMap.id ℝ (TangentSpace I y))) :=
  ⟨fun h ↦ ⟨h.isOpen_dom, h.zero_mem_dom, h.contMDiffOn, h.apply_zero, h.hasMFDerivAt_zero⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

variable (I N r retr) in
/-- Definitional equality `IsRetraction I N r retr = IsLocalRetraction I N r Set.univ retr`. -/
theorem isRetraction_def :
    IsRetraction I N r retr = IsLocalRetraction I N r Set.univ retr := by rfl

/-- Characterization of a global `C^r` retraction in terms of global `ContMDiff` regularity. -/
@[simp, grind =]
theorem isRetraction_iff :
    IsRetraction I N r retr ↔
      ContMDiff I.tangent I r retr ∧ (∀ y : N, retr ⟨y, 0⟩ = y) ∧
      (∀ y : N, HasMFDerivAt 𝓘(ℝ, TangentSpace I y) I
        (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) 0
        (ContinuousLinearMap.id ℝ (TangentSpace I y))) := by
  rw [isRetraction_def, isLocalRetraction_iff, contMDiffOn_univ]
  simp [isOpen_univ]

/-- A global `C^r` retraction is globally `C^r` on `TN`. -/
theorem IsRetraction.contMDiff (hR : IsRetraction I N r retr) :
    ContMDiff I.tangent I r retr := contMDiffOn_univ.1 hR.contMDiffOn

/-- Lowering regularity from `C^r` to `C^s` (`s ≤ r`) preserves `IsRetraction`. -/
theorem IsRetraction.of_le (hR : IsRetraction I N r retr) (hs : s ≤ r) :
    IsRetraction I N s retr :=
  ⟨hR.isOpen_dom, hR.zero_mem_dom, hR.contMDiffOn.of_le hs, hR.apply_zero, hR.hasMFDerivAt_zero⟩

namespace IsLocalRetraction

/-- Composing a local retraction with `Bundle.zeroSection` yields the identity on `N`. -/
theorem comp_zeroSection (hR : IsLocalRetraction I N r dom retr) :
    retr ∘ zeroSection E (TangentSpace I) = id := funext hR.apply_zero

/-- Lowering regularity from `C^r` to `C^s` (`s ≤ r`) preserves `IsLocalRetraction`. -/
theorem of_le (hR : IsLocalRetraction I N r dom retr) (hs : s ≤ r) :
    IsLocalRetraction I N s dom retr :=
  ⟨hR.isOpen_dom, hR.zero_mem_dom, hR.contMDiffOn.of_le hs, hR.apply_zero, hR.hasMFDerivAt_zero⟩

/-- Restricting to a smaller open neighborhood of the zero section preserves `IsLocalRetraction`. -/
theorem mono_dom (hR : IsLocalRetraction I N r dom retr) (hsub : dom' ⊆ dom)
    (hopen : IsOpen dom') (hzero : ∀ y : N, (⟨y, 0⟩ : TangentBundle I N) ∈ dom') :
    IsLocalRetraction I N r dom' retr :=
  ⟨hopen, hzero, hR.contMDiffOn.mono hsub, hR.apply_zero, hR.hasMFDerivAt_zero⟩

/-- Two maps agreeing on `dom` define local retractions simultaneously. -/
theorem congr_of_eqOn (hR : IsLocalRetraction I N r dom retr) (heq : EqOn retr retr' dom) :
    IsLocalRetraction I N r dom retr' where
  isOpen_dom := hR.isOpen_dom
  zero_mem_dom := hR.zero_mem_dom
  contMDiffOn := hR.contMDiffOn.congr heq.symm
  apply_zero y := (heq (hR.zero_mem_dom y)).symm.trans (hR.apply_zero y)
  hasMFDerivAt_zero y := by
    have hcont : Continuous (fun u : TangentSpace I y ↦ (⟨y, u⟩ : TangentBundle I N)) :=
      FiberBundle.continuous_totalSpaceMk E (TangentSpace I) y
    have hmem : (fun u : TangentSpace I y ↦ (⟨y, u⟩ : TangentBundle I N)) ⁻¹' dom ∈ 𝓝 0 :=
      (hR.isOpen_dom.preimage hcont).mem_nhds (hR.zero_mem_dom y)
    exact (hR.hasMFDerivAt_zero y).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun _ hu ↦ (heq hu).symm)

/-- A `C^r` local retraction is `C^r` at every point of `dom`. -/
theorem contMDiffAt (hR : IsLocalRetraction I N r dom retr) {z : TangentBundle I N}
    (hz : z ∈ dom) : ContMDiffAt I.tangent I r retr z :=
  hR.contMDiffOn.contMDiffAt (hR.isOpen_dom.mem_nhds hz)

/-- A `C^r` local retraction is `C^r` at every zero vector `(y, 0)`. -/
theorem contMDiffAt_zero (hR : IsLocalRetraction I N r dom retr) (y : N) :
    ContMDiffAt I.tangent I r retr ⟨y, 0⟩ := hR.contMDiffAt (hR.zero_mem_dom y)

/-- A local retraction is continuous on `dom`. -/
theorem continuousOn (hR : IsLocalRetraction I N r dom retr) :
    ContinuousOn retr dom := hR.contMDiffOn.continuousOn

/-- Each fiber map `u ↦ retr ⟨y, u⟩` of a local retraction is differentiable at `0`. -/
theorem mdifferentiableAt_zero (hR : IsLocalRetraction I N r dom retr) (y : N) :
    MDifferentiableAt 𝓘(ℝ, TangentSpace I y) I (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) 0 :=
  (hR.hasMFDerivAt_zero y).mdifferentiableAt

/-- Along each fiber `T_y N`, the differential of `u ↦ retr ⟨y, u⟩` at `0` is `id`. -/
theorem mfderiv_zero (hR : IsLocalRetraction I N r dom retr) (y : N) :
    mfderiv 𝓘(ℝ, TangentSpace I y) I (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace I y) :=
  (hR.hasMFDerivAt_zero y).mfderiv

/-- Evaluating the fiber differential of `u ↦ retr ⟨y, u⟩` at `0` on `u : T_y N` returns `u`. -/
theorem mfderiv_apply_zero (hR : IsLocalRetraction I N r dom retr) (y : N)
    (u : TangentSpace I y) :
    mfderiv 𝓘(ℝ, TangentSpace I y) I (fun u' : TangentSpace I y ↦ retr ⟨y, u'⟩) 0 u = u :=
  DFunLike.congr_fun (hR.mfderiv_zero y) u

/-- Radial retraction curves `t ↦ retr ⟨y, t • u⟩` leave `y` at `t = 0` with velocity `u`. -/
theorem curveVelocity_smul_zero (hR : IsLocalRetraction I N r dom retr) (y : N)
    (u : TangentSpace I y) :
    curveVelocity I (fun t : ℝ ↦ retr ⟨y, t • u⟩) 0 = u := by
  have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, TangentSpace I y) (fun t : ℝ ↦ t • u) 0
      (ContinuousLinearMap.toSpanSingleton ℝ u) :=
    (ContinuousLinearMap.toSpanSingleton ℝ u).hasMFDerivAt
  have hfib : HasMFDerivAt 𝓘(ℝ, TangentSpace I y) I
      (fun u' : TangentSpace I y ↦ retr ⟨y, u'⟩) ((0 : ℝ) • u)
      (ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
    rw [zero_smul]; exact hR.hasMFDerivAt_zero y
  have hcomp := (hfib.comp (0 : ℝ) hlin).mfderiv
  rw [curveVelocity_apply]
  exact (DFunLike.congr_fun hcomp (1 : ℝ)).trans
    (ContinuousLinearMap.toSpanSingleton_apply_one ℝ u)

/-- By the manifold inverse function theorem, each fiber map `u ↦ retr ⟨y, u⟩` of a `C^r` local
retraction (`1 ≤ r`) on a boundaryless manifold is a `C^r` local diffeomorphism at `0 : T_y N`. -/
theorem isLocalDiffeomorphAt_zero [CompleteSpace E] [IsManifold I r N]
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r) (y : N) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I y) I r
      (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) 0 := by
  let U : Set (TangentSpace I y) :=
    (fun u : TangentSpace I y ↦ (⟨y, u⟩ : TangentBundle I N)) ⁻¹' dom
  have hUopen : IsOpen U :=
    hR.isOpen_dom.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) y)
  have hfibSmooth : ContMDiffOn 𝓘(ℝ, TangentSpace I y) I r
      (fun u : TangentSpace I y ↦ retr ⟨y, u⟩) U :=
    hR.contMDiffOn.comp (TauCeti.Manifold.contMDiff_totalSpaceMk (IB := I) y).contMDiffOn
      fun _ hu ↦ hu
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hfibSmooth hUopen (hR.zero_mem_dom y)
    BoundarylessManifold.isInteriorPoint hr
    (e := ContinuousLinearEquiv.refl ℝ (TangentSpace I y)) (hR.mfderiv_zero y).symm

end IsLocalRetraction

end RetractionAPI

/-! ### 2. Zero-section differential and Boumal's perturbation chain rule (Lemma 4.21) -/

section SectionZeroLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- Splitting the differential of a differentiable section `v` of `TN` under
`TauCeti.Bundle.zeroSectionTangentEquiv`. -/
private theorem zeroSectionTangentEquiv_mfderiv_section
    {v : Π x : N, TangentSpace I x} {y : N} (hv : MDiffAt (T% v) y) (u : TangentSpace I y) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) y (mfderiv I I.tangent (T% v) y u) =
      (u, TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y u) := by
  let w : TangentSpace I.tangent (zeroSection E (TangentSpace I) y) :=
    mfderiv I I.tangent (T% v) y u
  change TauCeti.Bundle.zeroSectionTangentEquiv (I := I) y w = _
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_apply]
  apply Prod.ext
  · have hproj := DFunLike.congr_fun
      (Bundle.mfderiv_proj_comp_mfderiv_of_proj_comp_eq_id hv rfl) u
    rw [Bundle.mfderiv_proj] at hproj
    exact hproj
  · let e := trivializationAt E (TangentSpace I) y
    let φ : TangentBundle I N → E := fun z ↦ (e z).2
    have hφ_chart : writtenInExtChartAt I.tangent 𝓘(ℝ, E) ((T% v) y) φ
        =ᶠ[𝓝[range I.tangent] extChartAt I.tangent ((T% v) y) ((T% v) y)] Prod.snd := by
      filter_upwards [extChartAt_target_mem_nhdsWithin ((T% v) y)] with q hq
      have hright := (extChartAt I.tangent ((T% v) y)).right_inv hq
      have hsnd := TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := I)
        ((T% v) y) ((extChartAt I.tangent ((T% v) y)).symm q)
      simp only [writtenInExtChartAt, Function.comp_apply, PartialEquiv.refl_coe,
        extChartAt_model_space_eq_id, id_eq, φ]
      change (trivializationAt E (TangentSpace I) ((T% v) y).proj
        ((extChartAt I.tangent ((T% v) y)).symm q)).2 = q.2
      rw [← hsnd, hright]
    have hφ_cont : ContinuousAt φ ((T% v) y) :=
      (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) (IB := I)
        ((T% v) y)).continuousAt
    have hφ_val : writtenInExtChartAt I.tangent 𝓘(ℝ, E) ((T% v) y) φ
        (extChartAt I.tangent ((T% v) y) ((T% v) y)) =
        (extChartAt I.tangent ((T% v) y) ((T% v) y)).2 := by
      simp only [writtenInExtChartAt, Function.comp_apply, PartialEquiv.refl_coe,
        extChartAt_model_space_eq_id, id_eq, φ]
      rw [extChartAt_to_inv]
      exact (TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := I)
        ((T% v) y) ((T% v) y)).symm
    have hφ_deriv : HasMFDerivAt I.tangent 𝓘(ℝ, E) φ ((T% v) y) (ContinuousLinearMap.snd ℝ E E) :=
      ⟨hφ_cont, (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).hasFDerivWithinAt.congr_of_eventuallyEq
        hφ_chart hφ_val⟩
    have hcomp := mfderiv_comp_apply y hφ_deriv.mdifferentiableAt hv u
    rw [hφ_deriv.mfderiv] at hcomp
    have hw2 : w.2 = mvfderiv I (φ ∘ T% v) y u := hcomp.symm
    rw [hw2, TauCeti.sectionLinearization_def]
    rfl

/-- Scalar linearity of `TauCeti.sectionLinearization` on a differentiable section. -/
private theorem sectionLinearization_const_smul
    {v : Π x : N, TangentSpace I x} {y : N} (hv : MDiffAt (T% v) y) (η : ℝ) :
    TauCeti.sectionLinearization (F := E) I (fun x ↦ x) (fun x ↦ η • v x) y =
      η • TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y := by
  let e := trivializationAt E (TangentSpace I) y
  have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) y
  have hg : MDifferentiableAt I 𝓘(ℝ, E) (fun x ↦ (e ⟨x, v x⟩).2) y :=
    (mdifferentiableAt_section I v).1 hv
  let L : E →L[ℝ] E := η • ContinuousLinearMap.id ℝ E
  have hcoord : (fun x ↦ (e ⟨x, η • v x⟩).2) =ᶠ[𝓝 y] fun x ↦ L ((e ⟨x, v x⟩).2) := by
    filter_upwards [e.open_baseSet.mem_nhds hy] with x hx
    exact (e.linear ℝ hx).map_smul η (v x)
  have hderiv : HasMFDerivAt I 𝓘(ℝ, E) (fun x ↦ (e ⟨x, η • v x⟩).2) y
      (L.comp (mfderiv I 𝓘(ℝ, E) (fun x ↦ (e ⟨x, v x⟩).2) y)) :=
    (L.hasMFDerivAt.comp y hg.hasMFDerivAt).congr_of_eventuallyEq hcoord
  ext u
  rw [TauCeti.sectionLinearization_def, smul_apply, TauCeti.sectionLinearization_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hderiv.mfderiv]
  exact (e.symmL ℝ y).map_smul η _

end SectionZeroLinearization

section PerturbationChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]

/-- **Total differential of a local retraction at the zero section.** Under
`TauCeti.Bundle.zeroSectionTangentEquiv`, `mfderiv retr (zeroSection y)` sends `(u, w)` to `u + w`.
-/
theorem IsLocalRetraction.mfderiv_zeroSection_apply
    {r : ℕ∞ω} {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r) (y : N) (u w : TangentSpace I y) :
    mfderiv I.tangent I retr (zeroSection E (TangentSpace I) y)
      ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) y).symm (u, w)) = u + w := by
  have hRd : MDifferentiableAt I.tangent I retr (zeroSection E (TangentSpace I) y) :=
    ((hR.of_le hr).contMDiffAt (hR.zero_mem_dom y)).mdifferentiableAt one_ne_zero
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add]
  congr 1
  · have h1 := mfderiv_comp_apply y hRd (mdifferentiableAt_zeroSection ℝ _) u
    rw [hR.comp_zeroSection, mfderiv_id] at h1
    exact h1.symm
  · rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr]
    let line : ℝ → TangentBundle I N := fun t ↦ ⟨y, t • w⟩
    have hl : ContMDiff 𝓘(ℝ) I.tangent 1 line :=
      contMDiff_id.smul_totalSpace (contMDiff_const (c := (⟨y, w⟩ : TangentBundle I N)))
    have h2 := mfderiv_comp_apply_of_eq (0 : ℝ) hRd (hl.mdifferentiableAt one_ne_zero)
      (by simp [line, zeroSection]) (1 : ℝ)
    have hfun : retr ∘ line =
        (fun u' : TangentSpace I y ↦ retr ⟨y, u'⟩) ∘ (fun t : ℝ ↦ t • w) := rfl
    have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, TangentSpace I y) (fun t : ℝ ↦ t • w) 0
        (ContinuousLinearMap.toSpanSingleton ℝ w) :=
      (ContinuousLinearMap.toSpanSingleton ℝ w).hasMFDerivAt
    have hfib : HasMFDerivAt 𝓘(ℝ, TangentSpace I y) I
        (fun u' : TangentSpace I y ↦ retr ⟨y, u'⟩) ((0 : ℝ) • w)
        (ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
      rw [zero_smul]; exact hR.hasMFDerivAt_zero y
    rw [hfun, (hfib.comp (0 : ℝ) hlin).mfderiv] at h2
    exact h2.symm.trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ w)

/-- **Boumal Lemma 4.21 on `N` (intrinsic linearization form).** At a zero `v y = 0` of a
differentiable vector field `v`, `x ↦ retr ⟨x, η • v x⟩` has differential
`id + η • sectionLinearization I (fun x ↦ x) v y` at `y`. -/
theorem IsLocalRetraction.hasMFDerivAt_perturbation_sectionLinearization
    {r : ℕ∞ω} {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r)
    {v : Π x : N, TangentSpace I x} {y : N} (hv : MDiffAt (T% v) y) (hv0 : v y = 0) (η : ℝ) :
    HasMFDerivAt I I (fun x : N ↦ retr ⟨x, η • v x⟩) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y) +
        η • TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y) := by
  let vη : Π x : N, TangentSpace I x := fun x ↦ η • v x
  have hvη : MDiffAt (T% vη) y := hv.const_smul_section η
  have hpt : (T% vη) y = zeroSection E (TangentSpace I) y := by simp [vη, hv0, zeroSection]
  have hRd : MDifferentiableAt I.tangent I retr ((T% vη) y) :=
    ((hR.of_le hr).contMDiffAt (hpt ▸ hR.zero_mem_dom y)).mdifferentiableAt one_ne_zero
  have hcomp := hRd.hasMFDerivAt.comp y hvη.hasMFDerivAt
  refine ⟨hcomp.1, hcomp.2.congr_fderiv ?_⟩
  ext u
  let u' : TangentSpace I y := (tangentSpaceCastModel I y).symm u
  have hcongr : mfderiv I.tangent I retr ((T% vη) y) (mfderiv I I.tangent (T% vη) y u') =
      mfderiv I.tangent I retr (zeroSection E (TangentSpace I) y)
        (mfderiv I I.tangent (T% vη) y u') :=
    DFunLike.congr_fun (mfderiv_congr_point (I := I.tangent) (I' := I) (f := retr) hpt) _
  let eZ := TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E) (V := TangentSpace I) y
  let w : TangentSpace I.tangent (zeroSection E (TangentSpace I) y) :=
    mfderiv I I.tangent (T% vη) y u'
  have hw_split : eZ w =
      (u', η • TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y u') := by
    have h1 := zeroSectionTangentEquiv_mfderiv_section hvη u'
    rwa [sectionLinearization_const_smul hv η, smul_apply] at h1
  have hw_symm : w = eZ.symm
      (u', η • TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y u') := by
    rw [← hw_split, eZ.symm_apply_apply]
  have hcalc : mfderiv I.tangent I retr ((T% vη) y) (mfderiv I I.tangent (T% vη) y u') =
      u' + η • TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y u' := by
    rw [hcongr]
    change mfderiv I.tangent I retr (zeroSection E (TangentSpace I) y) w = _
    rw [hw_symm]
    exact hR.mfderiv_zeroSection_apply hr y u' _
  exact hcalc

end PerturbationChainRule

section RiemannianPerturbationChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- **Covariant derivative agrees with intrinsic linearization at a zero.** At `v y = 0`, every
covariant derivative on `TN` over a trivialization neighborhood of `y` equals
`TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y`. -/
theorem sectionLinearization_eq_covariantDerivative_of_eq_zero [IsManifold I 2 N]
    {cov : (Π x : N, TangentSpace I x) → (Π x : N, TangentSpace I x →L[ℝ] TangentSpace I x)}
    {y : N} (hcov : IsCovariantDerivativeOn E cov (trivializationAt E (TangentSpace I) y).baseSet)
    {v : Π x : N, TangentSpace I x} (hv : MDiffAt (T% v) y) (hv0 : v y = 0) :
    TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y = cov v y := by
  have : IsManifold I 1 N := IsManifold.of_le (n := 2) one_le_two
  let : IsManifold I (1 + 1) N := inferInstanceAs (IsManifold I 2 N)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : N → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) y
  let b := Module.finBasis ℝ E
  have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) y
  have hdecomp := TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm b hcov hy hv
  rw [hv0, map_zero, add_zero] at hdecomp
  have hg : MDifferentiableAt I 𝓘(ℝ, E) (fun z ↦ (e ⟨z, v z⟩).2) y :=
    (mdifferentiableAt_section I v).1 hv
  have hcoeff (i : Fin (Module.finrank ℝ E)) :
      (fun z ↦ e.localFrameCoeff I b i z (v z)) =ᶠ[𝓝 y]
        fun z ↦ b.coord i ((e ⟨z, v z⟩).2) := by
    filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
    rw [e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := v) hz, Module.Basis.coord_apply]
  have hflat := TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp b hg.hasMFDerivAt hcoeff hy
  rw [hdecomp, hflat, TauCeti.sectionLinearization_def]
  ext u
  exact rfl

/-- At a zero `v y = 0` of a differentiable vector field `v` on a `C²` Riemannian manifold, its
intrinsic section linearization equals `(leviCivitaConnection I N) v y`. -/
theorem sectionLinearization_eq_leviCivitaConnection_of_eq_zero [IsManifold I 2 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : N ↦ TangentSpace I x)]
    {v : Π x : N, TangentSpace I x} {y : N} (hv : MDiffAt (T% v) y) (hv0 : v y = 0) :
    TauCeti.sectionLinearization (F := E) I (fun x ↦ x) v y = (leviCivitaConnection I N) v y := by
  let : IsManifold I (1 + 1) N := inferInstanceAs (IsManifold I 2 N)
  exact sectionLinearization_eq_covariantDerivative_of_eq_zero
    (leviCivitaConnection I N).isCovariantDerivativeOn hv hv0

/-- **Boumal Lemma 4.21 on a Riemannian manifold.** At `v y = 0`, `x ↦ retr ⟨x, η • v x⟩` has
differential `id + η • (leviCivitaConnection I N) v y` at `y`. -/
theorem IsLocalRetraction.hasMFDerivAt_perturbation_of_eq_zero [IsManifold I 2 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : N ↦ TangentSpace I x)]
    {r : ℕ∞ω} {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r)
    {v : Π x : N, TangentSpace I x} {y : N} (hv : MDiffAt (T% v) y) (hv0 : v y = 0) (η : ℝ) :
    HasMFDerivAt I I (fun x : N ↦ retr ⟨x, η • v x⟩) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y) + η • (leviCivitaConnection I N) v y) := by
  have : IsManifold I 1 N := IsManifold.of_le (n := 2) one_le_two
  let : IsManifold I (1 + 1) N := inferInstanceAs (IsManifold I 2 N)
  rw [← sectionLinearization_eq_leviCivitaConnection_of_eq_zero hv hv0]
  exact hR.hasMFDerivAt_perturbation_sectionLinearization hr hv hv0 η

section NormalCoordinates

variable [I.Boundaryless] [T2Space N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]

/-- On any normal domain `U` at `y`, the differential of `riemannianLog I N y U` at `y` is `id`. -/
theorem mfderiv_riemannianLog_apply_self
    {y : N} {U : Set (TangentSpace I y)} (hU : IsNormalDomain I N y U) (w : TangentSpace I y) :
    mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U) y w = w := by
  have hcomp : mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U) (riemannianExp I N y 0)
      (mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I N y) 0 w) = w :=
    DFunLike.congr_fun (hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hU.zero_mem) w
  rw [mfderiv_riemannianExp_apply_zero] at hcomp
  have hpt : mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U) (riemannianExp I N y 0) w =
      mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U) y w :=
    DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, TangentSpace I y))
      (f := riemannianLog I N y U) (riemannianExp_zero y)) w
  exact hpt.symm.trans hcomp

/-- On any normal domain `U` at `y`, `riemannianLog I N y U` has derivative `id` at `y`. -/
theorem hasMFDerivAt_riemannianLog_self
    {y : N} {U : Set (TangentSpace I y)} (hU : IsNormalDomain I N y U) :
    HasMFDerivAt I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
  have hd := (hU.mdifferentiableAt_riemannianLog hU.self_mem_image).hasMFDerivAt
  have heq : mfderiv I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U) y =
      ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    ext w; exact mfderiv_riemannianLog_apply_self hU w
  rwa [heq] at hd

/-- **Boumal Lemma 4.21 in normal coordinates.** For `hR : IsLocalRetraction I N r dom retr`
(`1 ≤ r`), normal domain `U` at `y`, and `v` differentiable at `y` with `v y = 0`, the map
`u ↦ riemannianLog I N y U (retr ⟨riemannianExp I N y u, η • v (riemannianExp I N y u)⟩)` has
manifold derivative `id + η • (leviCivitaConnection I N) v y` at `0`. -/
theorem IsLocalRetraction.hasMFDerivAt_riemannianLog_comp_perturbation_zero
    {r : ℕ∞ω} {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r)
    {y : N} {U : Set (TangentSpace I y)} (hU : IsNormalDomain I N y U)
    {v : Π x : N, TangentSpace I x} (hv : MDiffAt (T% v) y) (hv0 : v y = 0) (η : ℝ) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I y) 𝓘(ℝ, TangentSpace I y)
      (fun u : TangentSpace I y ↦
        riemannianLog I N y U (retr ⟨riemannianExp I N y u, η • v (riemannianExp I N y u)⟩))
      0 (ContinuousLinearMap.id ℝ (TangentSpace I y) + η • (leviCivitaConnection I N) v y) := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : N ↦ TangentSpace I x) := by
    obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := I) (n := ∞) (F := E) (E := fun x : N ↦ TangentSpace I x)
    exact ⟨g, hg.of_le (by simp), hinner⟩
  let P : N → N := fun x ↦ retr ⟨x, η • v x⟩
  have hexp := hasMFDerivAt_riemannianExp_zero (I := I) y
  have hP0 : riemannianExp I N y 0 = y := riemannianExp_zero y
  have hPy : P y = y := by simp [P, hv0, hR.apply_zero y]
  have hP : HasMFDerivAt I I P (riemannianExp I N y 0)
      (ContinuousLinearMap.id ℝ (TangentSpace I y) + η • (leviCivitaConnection I N) v y) := by
    rw [hP0]; exact hR.hasMFDerivAt_perturbation_of_eq_zero hr hv hv0 η
  have hlog : HasMFDerivAt I 𝓘(ℝ, TangentSpace I y) (riemannianLog I N y U)
      (P (riemannianExp I N y 0)) (ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
    rw [hP0, hPy]; exact hasMFDerivAt_riemannianLog_self hU
  have hcomp := hlog.comp 0 (hP.comp 0 hexp)
  refine ⟨hcomp.1, hcomp.2.congr_fderiv ?_⟩
  ext u
  exact rfl

/-- Pointwise evaluation of Boumal's normal-coordinate perturbation differential at `u = 0` for a
`C¹` vector field `v` vanishing at `y`. -/
theorem IsLocalRetraction.mfderiv_riemannianLog_comp_perturbation_apply_zero
    {r : ℕ∞ω} {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r)
    {y : N} {U : Set (TangentSpace I y)} (hU : IsNormalDomain I N y U)
    {v : Π x : N, TangentSpace I x} (hv : ContMDiff I I.tangent 1 (T% v)) (hv0 : v y = 0)
    (η : ℝ) (u : TangentSpace I y) :
    mfderiv 𝓘(ℝ, TangentSpace I y) 𝓘(ℝ, TangentSpace I y)
      (fun w : TangentSpace I y ↦
        riemannianLog I N y U (retr ⟨riemannianExp I N y w, η • v (riemannianExp I N y w)⟩))
      0 u = u + η • (leviCivitaConnection I N) v y u :=
  DFunLike.congr_fun ((hR.hasMFDerivAt_riemannianLog_comp_perturbation_zero hr hU
    ((hv y).mdifferentiableAt one_ne_zero) hv0 η).mfderiv) u

end NormalCoordinates

end RiemannianPerturbationChainRule

/-! ### 3. Canonical retractions: Euclidean addition and the Riemannian exponential map -/

section CanonicalRetractions

/-- The canonical **Euclidean addition retraction** `(y, u) ↦ y + u` on a real inner-product space
`F`, reading `u ∈ T_y F` in `F` via `NormedSpace.fromTangentSpace`. -/
def euclideanRetraction (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (z : TangentBundle 𝓘(ℝ, F) F) : F :=
  z.proj + NormedSpace.fromTangentSpace z.proj z.2

/-- Evaluating `Manifold.euclideanRetraction` at `(y, u)` gives `y + fromTangentSpace y u`. -/
@[simp]
theorem euclideanRetraction_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y : F) (u : TangentSpace 𝓘(ℝ, F) y) :
    euclideanRetraction F ⟨y, u⟩ = y + NormedSpace.fromTangentSpace y u := by rfl

/-- In finite dimension, `euclideanRetraction` coincides with `riemannianExp`. -/
theorem euclideanRetraction_eq_riemannianExp (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (z : TangentBundle 𝓘(ℝ, F) F) :
    euclideanRetraction F z = riemannianExp 𝓘(ℝ, F) F z.proj z.2 :=
  (riemannianExp_model_space z.proj z.2).symm

/-- **Euclidean addition is a global `C^r` retraction** of every smoothness order `r : ℕ∞ω`. -/
theorem isRetraction_euclideanRetraction (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (r : ℕ∞ω) :
    IsRetraction 𝓘(ℝ, F) F r (euclideanRetraction F) := by
  rw [isRetraction_iff]
  refine ⟨(Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, F))).add
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)),
    fun y ↦ by simp [euclideanRetraction], fun y ↦ ?_⟩
  let L : TangentSpace 𝓘(ℝ, F) y →L[ℝ] F := (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  change HasMFDerivAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, F) y) 𝓘(ℝ, F) (fun u ↦ y + L u) 0 _
  exact hasMFDerivAt_iff_hasFDerivAt.2 (L.hasFDerivAt.const_add y)

section ExponentialRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **The Riemannian exponential map is a smooth (`C^∞`) local retraction** on
`{p : TangentBundle I N | p.snd ∈ expDomain I N p.proj}`. -/
theorem isLocalRetraction_riemannianExp
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] :
    IsLocalRetraction I N ∞ {p : TangentBundle I N | p.snd ∈ expDomain I N p.proj}
      (fun p : TangentBundle I N ↦ riemannianExp I N p.proj p.snd) :=
  ⟨isOpen_setOfPred_mem_expDomain, fun y ↦ zero_mem_expDomain y,
    contMDiffOn_riemannianExp_tangentBundle, fun y ↦ riemannianExp_zero y,
    fun y ↦ hasMFDerivAt_riemannianExp_zero y⟩

/-- When `N` is geodesically complete at every point, `riemannianExp` is a global `C^∞` retraction.
-/
theorem isRetraction_riemannianExp_of_forall_isGeodesicallyCompleteAt
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    (hcomp : ∀ y : N, IsGeodesicallyCompleteAt I N y) :
    IsRetraction I N ∞ (fun p : TangentBundle I N ↦ riemannianExp I N p.proj p.snd) := by
  have hdom : {p : TangentBundle I N | p.snd ∈ expDomain I N p.proj} = Set.univ := by
    ext p
    rw [Set.mem_ofPred_eq, (expDomain_eq_univ_iff (I := I) (M := N)).2 (hcomp p.proj)]
    simp
  rw [isRetraction_def, ← hdom]
  exact isLocalRetraction_riemannianExp N

/-- **Hopf–Rinow global retraction theorem:** on any complete Riemannian manifold `N`,
`riemannianExp` is a global smooth (`C^∞`) retraction on `TN`. -/
theorem isRetraction_riemannianExp
    (N : Type*) [EMetricSpace N] [ChartedSpace H N] [CompleteSpace N] [IsManifold I ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N] :
    IsRetraction I N ∞ (fun p : TangentBundle I N ↦ riemannianExp I N p.proj p.snd) :=
  isRetraction_riemannianExp_of_forall_isGeodesicallyCompleteAt N
    fun y ↦ isGeodesicallyCompleteAt_of_completeSpace y

/-- Topology-preserving Riemannian `EMetricSpace` on a Hausdorff finite-dimensional manifold. -/
@[reducible]
private def riemannianEMetric
    (I : ModelWithCorners ℝ E H) (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
    [IsManifold I ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] : EMetricSpace N :=
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : N ↦ TangentSpace I x)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  .ofRiemannianMetric I N

/-- On any compact Hausdorff smooth boundaryless finite-dimensional Riemannian manifold `N`,
`riemannianExp` is a global smooth (`C^∞`) retraction on `TN`. -/
theorem isRetraction_riemannianExp_of_compactSpace
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [CompactSpace N]
    [IsManifold I ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] :
    IsRetraction I N ∞ (fun p : TangentBundle I N ↦ riemannianExp I N p.proj p.snd) := by
  let : EMetricSpace N := riemannianEMetric I N
  have : IsRiemannianManifold I N := ⟨fun _ _ ↦ rfl⟩
  exact isRetraction_riemannianExp N

end ExponentialRetraction

end CanonicalRetractions

/-! ### 4. Uniform normal-ball and retraction-distance theorems -/

section NormalBallAndRetractionDist

section EMetricCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N]

private theorem exists_normalBall_and_retraction_edist_le
    {r : ℕ∞ω} {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N r dom retr) (hr : 1 ≤ r) (y : N) :
    ∃ c₁ > 0, ∃ r₁ > 0,
      IsNormalDomain I N y (Metric.ball (0 : TangentSpace I y) r₁) ∧
      Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y ∧
      (∀ u ∈ Metric.closedBall (0 : TangentSpace I y) r₁,
        edist y (riemannianExp I N y u) = ‖u‖ₑ) ∧
      (∀ y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁,
        ∀ u' : TangentSpace I y', ‖u'‖ ≤ r₁ →
          (⟨y', u'⟩ : TangentBundle I N) ∈ dom ∧
          edist y' (retr ⟨y', u'⟩) ≤ ENNReal.ofReal (c₁ * ‖u'‖)) := by
  have : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let e := trivializationAt E (TangentSpace I) y
  let φ := extChartAt I y
  let a₀ : E := φ y
  have hy_base : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) y
  have hφ_symm : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm a₀ :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  have hye_tgt : (y, (0 : E)) ∈ e.target := by rw [e.target_eq]; exact ⟨hy_base, mem_univ 0⟩
  have he_symm : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent ∞
      e.toOpenPartialHomeomorph.symm (y, 0) :=
    e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hye_tgt)
  let Ψ : E × E → TangentBundle I N := fun p ↦ e.toOpenPartialHomeomorph.symm (φ.symm p.1, p.2)
  have hpair : ContMDiffAt 𝓘(ℝ, E × E) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : E × E ↦ (φ.symm p.1, p.2)) (a₀, 0) :=
    (hφ_symm.comp (a₀, (0 : E)) contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt
  have hpair0 : (φ.symm a₀, (0 : E)) = (y, 0) := Prod.ext (extChartAt_to_inv y) rfl
  have hΨ : ContMDiffAt 𝓘(ℝ, E × E) I.tangent ∞ Ψ (a₀, 0) :=
    (hpair0 ▸ he_symm).comp (a₀, (0 : E)) hpair
  have hΨ0 : Ψ (a₀, 0) = ⟨y, 0⟩ := by
    change e.toOpenPartialHomeomorph.symm (φ.symm a₀, 0) = zeroSection E (TangentSpace I) y
    rw [extChartAt_to_inv y, ← e.zeroSection ℝ hy_base]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hy_base)
  have hf : ContMDiffAt 𝓘(ℝ, E × E) I 1 (retr ∘ Ψ) (a₀, 0) := by
    have hR0 : ContMDiffAt I.tangent I 1 retr (Ψ (a₀, 0)) := by
      rw [hΨ0]; exact (hR.of_le hr).contMDiffAt_zero y
    exact hR0.comp (a₀, 0) (hΨ.of_le (by simp))
  have hdom_nhds : Ψ ⁻¹' dom ∈ 𝓝 (a₀, (0 : E)) :=
    hΨ.continuousAt.preimage_mem_nhds (hR.isOpen_dom.mem_nhds (hΨ0 ▸ hR.zero_mem_dom y))
  obtain ⟨δ_dom, hδ_dom, hball_dom⟩ := Metric.mem_nhds_iff.1 hdom_nhds
  obtain ⟨δ_lip, hδ_lip, C, hLip⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt (I := I) hf
  let δ := min δ_dom δ_lip
  have hδ : 0 < δ := lt_min hδ_dom hδ_lip
  obtain ⟨M₀, hM₀, htriv_lt⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) y
  have hW_nhds : {y' : N | y' ∈ φ.source ∧ y' ∈ e.baseSet ∧
      dist (φ y') a₀ < δ ∧ ‖e.continuousLinearMapAt ℝ y'‖ < M₀} ∈ 𝓝 y :=
    Filter.inter_mem (extChartAt_source_mem_nhds y)
      (Filter.inter_mem (e.open_baseSet.mem_nhds hy_base)
        (Filter.inter_mem ((continuousAt_extChartAt y).eventually (Metric.ball_mem_nhds a₀ hδ))
          htriv_lt))
  have hexp_nhds : (riemannianExp I N y) ⁻¹'
      {y' : N | y' ∈ φ.source ∧ y' ∈ e.baseSet ∧
        dist (φ y') a₀ < δ ∧ ‖e.continuousLinearMapAt ℝ y'‖ < M₀} ∈ 𝓝 (0 : TangentSpace I y) :=
    (continuousAt_riemannianExp (zero_mem_expDomain (I := I) y)).preimage_mem_nhds
      (by simpa only [riemannianExp_zero] using hW_nhds)
  obtain ⟨R_W, hR_W, hball_W⟩ := Metric.mem_nhds_iff.1 hexp_nhds
  obtain ⟨R₀, hR₀, hR₀_norm⟩ := exists_isNormalDomain_ball (I := I) (M := N) y
  let r₁ := min (min (R₀ / 2) (R_W / 2)) (δ / (2 * M₀))
  have hr₁ : 0 < r₁ :=
    lt_min (lt_min (half_pos hR₀) (half_pos hR_W)) (div_pos hδ (mul_pos two_pos hM₀))
  let c₁ : ℝ := (C : ℝ) * M₀ + 1
  have hc₁ : 0 < c₁ := by positivity
  have hr₁_lt_R₀ : r₁ < R₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR₀))
  have hcl_sub_R₀ : Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ Metric.ball 0 R₀ :=
    Metric.closedBall_subset_ball hr₁_lt_R₀
  refine ⟨c₁, hc₁, r₁, hr₁, hR₀_norm.ball (Metric.ball_subset_ball hr₁_lt_R₀.le) hr₁,
    hcl_sub_R₀.trans hR₀_norm.subset_expDomain,
    fun u hu ↦ hR₀_norm.edist_riemannianExp_eq hcl_sub_R₀ hu, ?_⟩
  rintro y' ⟨u, hu, hy'⟩ u' hu'
  have hr₁_lt_RW : r₁ < R_W :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR_W))
  have hy'_W : y' ∈ {y' : N | y' ∈ φ.source ∧ y' ∈ e.baseSet ∧
      dist (φ y') a₀ < δ ∧ ‖e.continuousLinearMapAt ℝ y'‖ < M₀} :=
    hy' ▸ hball_W (Metric.closedBall_subset_ball hr₁_lt_RW hu)
  obtain ⟨hy'_src, hy'_base, hy'_dist, hy'_op⟩ := hy'_W
  let a' : E := φ y'
  let ξ' : E := e.continuousLinearMapAt ℝ y' u'
  have hξ'_le : ‖ξ'‖ ≤ M₀ * ‖u'‖ :=
    ((e.continuousLinearMapAt ℝ y').le_opNorm u').trans
      (mul_le_mul_of_nonneg_right hy'_op.le (norm_nonneg u'))
  have hξ'_lt : ‖ξ'‖ < δ := by
    calc ‖ξ'‖ ≤ M₀ * ‖u'‖ := hξ'_le
      _ ≤ M₀ * (δ / (2 * M₀)) :=
          mul_le_mul_of_nonneg_left (hu'.trans (min_le_right _ _)) hM₀.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hp0_ball : (a', (0 : E)) ∈ Metric.ball (a₀, (0 : E)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy'_dist (by simpa using hδ)
  have hp1_ball : (a', ξ') ∈ Metric.ball (a₀, (0 : E)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hy'_dist (by simpa [dist_zero_right] using hξ'_lt)
  have hΨ_zero : Ψ (a', 0) = ⟨y', 0⟩ := by
    change e.toOpenPartialHomeomorph.symm (φ.symm (φ y'), 0) = zeroSection E (TangentSpace I) y'
    rw [φ.left_inv hy'_src, ← e.zeroSection ℝ hy'_base]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hy'_base)
  have hΨ_u' : Ψ (a', ξ') = ⟨y', u'⟩ := by
    change e.toOpenPartialHomeomorph.symm (φ.symm (φ y'), ξ') = ⟨y', u'⟩
    have he_app : e ⟨y', u'⟩ = (y', ξ') :=
      Prod.ext (e.coe_fst' hy'_base) (e.continuousLinearMapAt_apply_of_mem ℝ hy'_base u').symm
    rw [φ.left_inv hy'_src, ← he_app]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hy'_base)
  refine ⟨hΨ_u' ▸ hball_dom (Metric.ball_subset_ball (min_le_left _ _) hp1_ball), ?_⟩
  have hlip_ineq := hLip (Metric.ball_subset_ball (min_le_right _ _) hp0_ball)
    (Metric.ball_subset_ball (min_le_right _ _) hp1_ball)
  have hf0 : (retr ∘ Ψ) (a', 0) = y' := by rw [Function.comp_apply, hΨ_zero, hR.apply_zero y']
  have hf1 : (retr ∘ Ψ) (a', ξ') = retr ⟨y', u'⟩ := by rw [Function.comp_apply, hΨ_u']
  rw [hf0, hf1] at hlip_ineq
  have hedist_pair : edist (a', (0 : E)) (a', ξ') = ENNReal.ofReal ‖ξ'‖ := by
    rw [edist_dist, Prod.dist_eq, dist_self, dist_zero_left, max_eq_right (norm_nonneg ξ')]
  calc edist y' (retr ⟨y', u'⟩)
      ≤ C * edist (a', (0 : E)) (a', ξ') := hlip_ineq
    _ = ENNReal.ofReal ((C : ℝ) * ‖ξ'‖) := by
        rw [hedist_pair, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    _ ≤ ENNReal.ofReal (c₁ * ‖u'‖) := by
        apply ENNReal.ofReal_le_ofReal
        calc (C : ℝ) * ‖ξ'‖ ≤ (C : ℝ) * (M₀ * ‖u'‖) :=
              mul_le_mul_of_nonneg_left hξ'_le (NNReal.coe_nonneg C)
          _ ≤ ((C : ℝ) * M₀ + 1) * ‖u'‖ := by nlinarith [norm_nonneg u']

private theorem exists_normalBall_and_edist_riemannianExp_eq (y : N) :
    ∃ r₁ > 0,
      IsNormalDomain I N y (Metric.ball (0 : TangentSpace I y) r₁) ∧
      Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y ∧
      (∀ y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁,
        ∀ u' : TangentSpace I y', ‖u'‖ ≤ r₁ →
          u' ∈ expDomain I N y' ∧ edist y' (riemannianExp I N y' u') = ‖u'‖ₑ) := by
  obtain ⟨r₀, R₀, hr₀, hr₀R₀, hR₀_norm, -, hK₀⟩ :=
    exists_isNormalDomain_ball_with_isCompact_riemannianExp_image_closedBall (I := I) (M := N) y
  obtain ⟨R₁, hR₁, _, -, hKU, hR₁_unif⟩ :=
    hK₀.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  let r₁ := min r₀ (R₁ / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hR₁)
  have hr₁_lt_R₀ : r₁ < R₀ := (min_le_left _ _).trans_lt hr₀R₀
  have hcl_R₀ : Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ Metric.ball 0 R₀ :=
    Metric.closedBall_subset_ball hr₁_lt_R₀
  refine ⟨r₁, hr₁, hR₀_norm.ball (Metric.ball_subset_ball hr₁_lt_R₀.le) hr₁,
    hcl_R₀.trans hR₀_norm.subset_expDomain, ?_⟩
  rintro y' ⟨u, hu, rfl⟩ u' hu'
  have hnorm_y' : IsNormalDomain I N (riemannianExp I N y u) (Metric.ball 0 R₁) :=
    hR₁_unif _ (hKU ⟨u, Metric.closedBall_subset_closedBall (min_le_left _ _) hu, rfl⟩)
  have hcl_R₁ : Metric.closedBall (0 : TangentSpace I (riemannianExp I N y u)) r₁ ⊆
      Metric.ball 0 R₁ :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR₁))
  have hu'_cl : u' ∈ Metric.closedBall (0 : TangentSpace I (riemannianExp I N y u)) r₁ :=
    mem_closedBall_zero_iff.2 hu'
  exact ⟨hnorm_y'.subset_expDomain (hcl_R₁ hu'_cl), hnorm_y'.edist_riemannianExp_eq hcl_R₁ hu'_cl⟩

end EMetricCore

section MetricDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N]

/-- **Uniform Normal-Ball and Retraction Distance Theorem.** Let `(N, I)` be a smooth
finite-dimensional boundaryless Riemannian manifold carrying its Riemannian metric distance, let
`retr` be a smooth (`C^∞`) local retraction on `dom ⊆ TN`, and let `y : N`. There exist constants
`c₁ > 0` and `r₁ > 0` such that:
1. `Metric.ball (0 : TangentSpace I y) r₁` is a normal domain at `y`,
   `Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y`, and for all
   `u ∈ Metric.closedBall (0 : TangentSpace I y) r₁`, `dist y (riemannianExp I N y u) = ‖u‖`;
2. for all `y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁` and all
   `u' : TangentSpace I y'` with `‖u'‖ ≤ r₁`, `(⟨y', u'⟩ : TangentBundle I N) ∈ dom` and
   `dist y' (retr ⟨y', u'⟩) ≤ c₁ * ‖u'‖`. -/
theorem exists_normalBall_and_retraction_dist_le
    {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N ∞ dom retr) (y : N) :
    ∃ c₁ > 0, ∃ r₁ > 0,
      IsNormalDomain I N y (Metric.ball (0 : TangentSpace I y) r₁) ∧
      Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y ∧
      (∀ u ∈ Metric.closedBall (0 : TangentSpace I y) r₁,
        dist y (riemannianExp I N y u) = ‖u‖) ∧
      (∀ y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁,
        ∀ u' : TangentSpace I y', ‖u'‖ ≤ r₁ →
          (⟨y', u'⟩ : TangentBundle I N) ∈ dom ∧
          dist y' (retr ⟨y', u'⟩) ≤ c₁ * ‖u'‖) := by
  obtain ⟨c₁, hc₁, r₁, hr₁, hnorm, hsub, hrad, hretr⟩ :=
    exists_normalBall_and_retraction_edist_le hR (by simp) y
  refine ⟨c₁, hc₁, r₁, hr₁, hnorm, hsub, fun u hu ↦ ?_, fun y' hy' u' hu' ↦ ?_⟩
  · rw [dist_edist, hrad u hu, toReal_eNorm]
  · obtain ⟨hdom, hedist⟩ := hretr y' hy' u' hu'
    refine ⟨hdom, ?_⟩
    rw [dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc₁.le (norm_nonneg u')) hedist

/-- **Exact `c₁ = 1` Normal-Ball and Exponential Distance Theorem.** Around any `y : N`, there
exists `r₁ > 0` such that `Metric.ball (0 : TangentSpace I y) r₁` is a normal domain at `y`,
`Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y`, and for all
`y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁` and `‖u'‖ ≤ r₁`,
`u' ∈ expDomain I N y'` and `dist y' (riemannianExp I N y' u') = ‖u'‖`. -/
theorem exists_normalBall_and_dist_riemannianExp_eq (y : N) :
    ∃ r₁ > 0,
      IsNormalDomain I N y (Metric.ball (0 : TangentSpace I y) r₁) ∧
      Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y ∧
      (∀ y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁,
        ∀ u' : TangentSpace I y', ‖u'‖ ≤ r₁ →
          u' ∈ expDomain I N y' ∧ dist y' (riemannianExp I N y' u') = ‖u'‖) := by
  obtain ⟨r₁, hr₁, hnorm, hsub, hexp⟩ :=
    exists_normalBall_and_edist_riemannianExp_eq (I := I) (N := N) y
  refine ⟨r₁, hr₁, hnorm, hsub, fun y' hy' u' hu' ↦ ?_⟩
  obtain ⟨hmem, hedist⟩ := hexp y' hy' u' hu'
  exact ⟨hmem, by rw [dist_edist, hedist, toReal_eNorm]⟩

end MetricDist

section IntrinsicRiemannianEDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]

/-- Intrinsic `riemannianEDist` formulation of `exists_normalBall_and_retraction_dist_le` on any
Hausdorff smooth finite-dimensional boundaryless Riemannian manifold. -/
theorem exists_normalBall_and_retraction_riemannianEDist_le
    {dom : Set (TangentBundle I N)} {retr : TangentBundle I N → N}
    (hR : IsLocalRetraction I N ∞ dom retr) (y : N) :
    ∃ c₁ > 0, ∃ r₁ > 0,
      IsNormalDomain I N y (Metric.ball (0 : TangentSpace I y) r₁) ∧
      Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y ∧
      (∀ u ∈ Metric.closedBall (0 : TangentSpace I y) r₁,
        riemannianEDist I y (riemannianExp I N y u) = ‖u‖ₑ) ∧
      (∀ y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁,
        ∀ u' : TangentSpace I y', ‖u'‖ ≤ r₁ →
          (⟨y', u'⟩ : TangentBundle I N) ∈ dom ∧
          riemannianEDist I y' (retr ⟨y', u'⟩) ≤ ENNReal.ofReal (c₁ * ‖u'‖)) := by
  let : EMetricSpace N := riemannianEMetric I N
  have : IsRiemannianManifold I N := ⟨fun _ _ ↦ rfl⟩
  exact exists_normalBall_and_retraction_edist_le hR (by simp) y

/-- Intrinsic `riemannianEDist` formulation of `exists_normalBall_and_dist_riemannianExp_eq` on any
Hausdorff smooth finite-dimensional boundaryless Riemannian manifold. -/
theorem exists_normalBall_and_riemannianEDist_riemannianExp_eq (y : N) :
    ∃ r₁ > 0,
      IsNormalDomain I N y (Metric.ball (0 : TangentSpace I y) r₁) ∧
      Metric.closedBall (0 : TangentSpace I y) r₁ ⊆ expDomain I N y ∧
      (∀ y' ∈ riemannianExp I N y '' Metric.closedBall (0 : TangentSpace I y) r₁,
        ∀ u' : TangentSpace I y', ‖u'‖ ≤ r₁ →
          u' ∈ expDomain I N y' ∧ riemannianEDist I y' (riemannianExp I N y' u') = ‖u'‖ₑ) := by
  let : EMetricSpace N := riemannianEMetric I N
  have : IsRiemannianManifold I N := ⟨fun _ _ ↦ rfl⟩
  exact exists_normalBall_and_edist_riemannianExp_eq (I := I) (N := N) y

end IntrinsicRiemannianEDist

end NormalBallAndRetractionDist

/-! ### 5. Positive witnesses, curved-sphere instantiations, and sharpness counterexamples -/

section Witnesses

/-- **Nonlinear global retraction on `ℝ`:** `(y, u) ↦ y + u + u²` (reading `u ∈ T_y ℝ` via
`NormedSpace.fromTangentSpace`). -/
def quadraticRetractionReal (z : TangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ :=
  let u : ℝ := NormedSpace.fromTangentSpace z.proj z.2
  z.proj + u + u ^ 2

/-- Evaluating `Manifold.quadraticRetractionReal` on `(y, u)`. -/
@[simp]
theorem quadraticRetractionReal_apply (y : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) y) :
    quadraticRetractionReal ⟨y, u⟩ =
      y + NormedSpace.fromTangentSpace y u + (NormedSpace.fromTangentSpace y u) ^ 2 := by rfl

/-- `Manifold.quadraticRetractionReal` is a smooth (`C^∞`) global retraction on `ℝ`. -/
theorem isRetraction_quadraticRetractionReal :
    IsRetraction 𝓘(ℝ, ℝ) ℝ ∞ quadraticRetractionReal := by
  rw [isRetraction_iff]
  refine ⟨?_, fun y ↦ by simp [quadraticRetractionReal], fun y ↦ ?_⟩
  · have hproj : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ z.proj) :=
      Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, ℝ))
    have hsnd : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ NormedSpace.fromTangentSpace z.proj z.2) :=
      contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)
    exact (hproj.add hsnd).add ((contDiff_id.pow 2).contMDiff.comp hsnd)
  · let L : TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ :=
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap
    have h1 : HasFDerivAt (fun u : TangentSpace 𝓘(ℝ, ℝ) y ↦ y + L u) L 0 :=
      L.hasFDerivAt.const_add y
    have h2 : HasFDerivAt (fun u : TangentSpace 𝓘(ℝ, ℝ) y ↦ (L u) ^ 2)
        (0 : TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ) 0 := by simpa using (L.hasFDerivAt (x := 0)).pow 2
    have hsum : HasFDerivAt
        (fun u : TangentSpace 𝓘(ℝ, ℝ) y ↦ quadraticRetractionReal ⟨y, u⟩) (L + 0) 0 := h1.add h2
    rw [add_zero] at hsum
    have hmf : HasMFDerivAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℝ) y) 𝓘(ℝ, ℝ)
        (fun u : TangentSpace 𝓘(ℝ, ℝ) y ↦ quadraticRetractionReal ⟨y, u⟩) 0 L :=
      hasMFDerivAt_iff_hasFDerivAt.2 hsum
    exact hmf

/-- **Sharpness of `c₁ > 1` for general retractions:** on *every* ball of radius `r₁ > 0` around
`0 : ℝ`, `quadraticRetractionReal` violates the `c₁ = 1` bound `dist 0 (R_0 u) ≤ 1 * ‖u‖`. -/
theorem not_dist_quadraticRetractionReal_le_one_mul {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ¬ (∀ u : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ), ‖u‖ ≤ r₁ →
        dist (0 : ℝ) (quadraticRetractionReal ⟨0, u⟩) ≤ 1 * ‖u‖) := by
  intro h
  let u : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm r₁
  have hu_norm : ‖u‖ = r₁ := by
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      Real.norm_eq_abs, abs_of_pos hr₁]
  have hbad := h u hu_norm.le
  rw [quadraticRetractionReal_apply, ContinuousLinearEquiv.apply_symm_apply, zero_add,
    hu_norm, one_mul, dist_zero_left, Real.norm_eq_abs, abs_of_pos (by positivity)] at hbad
  nlinarith [sq_pos_of_pos hr₁]

/-- **Positive witness on `ℝ`:** `quadraticRetractionReal` satisfies the normal-ball and linear
retraction-distance bound of `exists_normalBall_and_retraction_dist_le` with `c₁ > 1`. -/
theorem witness_real_quadraticRetraction_dist_le (y : ℝ) :
    ∃ c₁ > 1, ∃ r₁ > 0,
      IsNormalDomain 𝓘(ℝ, ℝ) ℝ y (Metric.ball (0 : TangentSpace 𝓘(ℝ, ℝ) y) r₁) ∧
      (∀ y' ∈ riemannianExp 𝓘(ℝ, ℝ) ℝ y '' Metric.closedBall (0 : TangentSpace 𝓘(ℝ, ℝ) y) r₁,
        ∀ u' : TangentSpace 𝓘(ℝ, ℝ) y', ‖u'‖ ≤ r₁ →
          dist y' (quadraticRetractionReal ⟨y', u'⟩) ≤ c₁ * ‖u'‖) := by
  obtain ⟨c₁, -, r₁, hr₁, hnorm, -, -, hretr⟩ :=
    exists_normalBall_and_retraction_dist_le isRetraction_quadraticRetractionReal y
  refine ⟨max c₁ 2, lt_of_lt_of_le one_lt_two (le_max_right c₁ 2), r₁, hr₁, hnorm,
    fun y' hy' u' hu' ↦ (hretr y' hy' u' hu').2.trans
      (mul_le_mul_of_nonneg_right (le_max_left c₁ 2) (norm_nonneg u'))⟩

section SphereWitnesses

variable {n : ℕ}

/-- **Curved-manifold positive witness:** on the round unit `n`-sphere `Metric.sphere (0 : F) 1` in
an `(n + 1)`-dimensional inner-product space `F`, `riemannianExp` is a `C^∞` global retraction. -/
theorem isRetraction_riemannianExp_sphere (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fact (Module.finrank ℝ F = n + 1)] :
    IsRetraction (𝓡 n) (Metric.sphere (0 : F) 1) ∞
      (fun p ↦ riemannianExp (𝓡 n) (Metric.sphere (0 : F) 1) p.proj p.snd) := by
  have : FiniteDimensional ℝ F :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := Module.finrank ℝ F = n + 1)]; omega)
  have : CompactSpace (Metric.sphere (0 : F) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : F) 1 ↦ TangentSpace (𝓡 n) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := F) (n := n)).of_le le_top
  exact isRetraction_riemannianExp_of_compactSpace _

/-- **Curved-manifold normal-ball and exact radial distance witness on `S^n`:** around every point
`y` of the round unit `n`-sphere `Metric.sphere (0 : F) 1`, there exists `r₁ > 0` such that
`Metric.ball (0 : TangentSpace (𝓡 n) y) r₁` is a normal domain and the round Riemannian distance
realizes `‖u'‖` uniformly on `riemannianExp '' Metric.closedBall 0 r₁`. -/
theorem exists_normalBall_and_riemannianEDist_sphere_eq (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fact (Module.finrank ℝ F = n + 1)]
    (y : Metric.sphere (0 : F) 1) :
    ∃ r₁ > 0,
      IsNormalDomain (𝓡 n) (Metric.sphere (0 : F) 1) y
        (Metric.ball (0 : TangentSpace (𝓡 n) y) r₁) ∧
      (∀ y' ∈ riemannianExp (𝓡 n) (Metric.sphere (0 : F) 1) y ''
          Metric.closedBall (0 : TangentSpace (𝓡 n) y) r₁,
        ∀ u' : TangentSpace (𝓡 n) y', ‖u'‖ ≤ r₁ →
          (riemannianEDist (𝓡 n) y'
            (riemannianExp (𝓡 n) (Metric.sphere (0 : F) 1) y' u')).toReal = ‖u'‖) := by
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : F) 1 ↦ TangentSpace (𝓡 n) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := F) (n := n)).of_le le_top
  obtain ⟨r₁, hr₁, hnorm, -, hexp⟩ := exists_normalBall_and_riemannianEDist_riemannianExp_eq
    (I := 𝓡 n) (N := Metric.sphere (0 : F) 1) y
  exact ⟨r₁, hr₁, hnorm, fun y' hy' u' hu' ↦ by rw [(hexp y' hy' u' hu').2, toReal_eNorm]⟩

/-- Concrete connected compact curved instantiation on the unit circle
`S¹ = Metric.sphere (0 : ℂ) 1` at `(1 : Metric.sphere (0 : ℂ) 1)`. -/
theorem witness_unitCircle_retraction_and_normalBall :
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    ConnectedSpace (Metric.sphere (0 : ℂ) 1) ∧
    IsRetraction (𝓡 1) (Metric.sphere (0 : ℂ) 1) ∞
      (fun p ↦ riemannianExp (𝓡 1) (Metric.sphere (0 : ℂ) 1) p.proj p.snd) ∧
    ∃ r₁ > 0, IsNormalDomain (𝓡 1) (Metric.sphere (0 : ℂ) 1) ⟨1, by simp⟩
        (Metric.ball (0 : TangentSpace (𝓡 1) (⟨1, by simp⟩ : Metric.sphere (0 : ℂ) 1)) r₁) ∧
      ∀ y' ∈ riemannianExp (𝓡 1) (Metric.sphere (0 : ℂ) 1) ⟨1, by simp⟩ ''
          Metric.closedBall (0 : TangentSpace (𝓡 1) (⟨1, by simp⟩ : Metric.sphere (0 : ℂ) 1)) r₁,
        ∀ u' : TangentSpace (𝓡 1) y', ‖u'‖ ≤ r₁ →
          (riemannianEDist (𝓡 1) y'
            (riemannianExp (𝓡 1) (Metric.sphere (0 : ℂ) 1) y' u')).toReal = ‖u'‖ := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  exact ⟨isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one),
    isRetraction_riemannianExp_sphere ℂ (n := 1),
    exists_normalBall_and_riemannianEDist_sphere_eq ℂ (n := 1) ⟨1, by simp⟩⟩

/-- **Curved-manifold radius sharpness on `S^{n+1}`:** although `riemannianExp` is defined on all of
`T_y S^{n+1}`, no tangent ball of radius `r > 2π` is a normal domain, because great-circle
geodesics return to `y` at length `2π` and violate injectivity. -/
theorem not_isNormalDomain_ball_sphere_of_two_pi_lt (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fact (Module.finrank ℝ F = (n + 1) + 1)]
    (y : Metric.sphere (0 : F) 1) {r : ℝ} (hr : 2 * Real.pi < r) :
    ¬ IsNormalDomain (𝓡 (n + 1)) (Metric.sphere (0 : F) 1) y
        (Metric.ball (0 : TangentSpace (𝓡 (n + 1)) y) r) := by
  have : IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : Metric.sphere (0 : F) 1 ↦ TangentSpace (𝓡 (n + 1)) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := F) (n := n + 1)).of_le le_top
  intro hnorm
  have hfin : 0 < Module.finrank ℝ (TangentSpace (𝓡 (n + 1)) y) := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial (TangentSpace (𝓡 (n + 1)) y) := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨w, hw0⟩ := exists_ne (0 : TangentSpace (𝓡 (n + 1)) y)
  let v : TangentSpace (𝓡 (n + 1)) y := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  let q : Metric.sphere (0 : F) 1 :=
    ⟨mvfderiv (𝓡 (n + 1)) ((↑) : Metric.sphere (0 : F) 1 → F) y v,
      mem_sphere_zero_iff_norm.2 (by rw [← TauCeti.norm_tangentSpace_sphere, hv_norm])⟩
  have hyq : inner ℝ (y : F) (q : F) = 0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere y v
  let u : TangentSpace (𝓡 (n + 1)) y := (2 * Real.pi) • v
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hu_norm : ‖u‖ = 2 * Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi_pos, hv_norm, mul_one]
  have hu_ball : u ∈ Metric.ball (0 : TangentSpace (𝓡 (n + 1)) y) r :=
    mem_ball_zero_iff.2 (hu_norm.trans_lt hr)
  have h0_ball : (0 : TangentSpace (𝓡 (n + 1)) y) ∈
      Metric.ball (0 : TangentSpace (𝓡 (n + 1)) y) r := Metric.mem_ball_self (hpi_pos.trans hr)
  have hexp_u : riemannianExp (𝓡 (n + 1)) (Metric.sphere (0 : F) 1) y u = y := by
    rw [TauCeti.riemannianExp_smul_eq_sphereGreatCircle y q hyq v rfl (2 * Real.pi)]
    have hper := (TauCeti.antiperiodic_sphereGreatCircle y q hyq).periodic_two_mul
    simpa using (hper 0).trans (TauCeti.sphereGreatCircle_zero y q hyq)
  have hu_eq_0 : u = 0 :=
    hnorm.injOn hu_ball h0_ball (hexp_u.trans (riemannianExp_zero y).symm)
  rw [hu_eq_0, norm_zero] at hu_norm
  linarith

end SphereWitnesses

/-- **Scaled Euclidean map `(y, u) ↦ y + c • u`:** smooth and centered at zero (`R_y(0) = y`) for
every `c : ℝ`, testing sharpness of `hasMFDerivAt_zero`. -/
def scaledEuclideanMap (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : ℝ)
    (z : TangentBundle 𝓘(ℝ, F) F) : F :=
  z.proj + c • NormedSpace.fromTangentSpace z.proj z.2

/-- Evaluating `Manifold.scaledEuclideanMap` on `(y, u)`. -/
@[simp]
theorem scaledEuclideanMap_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : ℝ) (y : F) (u : TangentSpace 𝓘(ℝ, F) y) :
    scaledEuclideanMap F c ⟨y, u⟩ = y + c • NormedSpace.fromTangentSpace y u := by rfl

/-- **Sharpness counterexample for `hasMFDerivAt_zero`:** on any nontrivial real inner-product
space `F`, `(y, u) ↦ y + c • u` is a retraction if and only if `c = 1`. -/
theorem isRetraction_scaledEuclideanMap_iff (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nontrivial F] (r : ℕ∞ω) (c : ℝ) :
    IsRetraction 𝓘(ℝ, F) F r (scaledEuclideanMap F c) ↔ c = 1 := by
  refine ⟨fun hR ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨w, hw0⟩ := exists_ne (0 : F)
    let u : TangentSpace 𝓘(ℝ, F) (0 : F) := (NormedSpace.fromTangentSpace (0 : F)).symm w
    let L : TangentSpace 𝓘(ℝ, F) (0 : F) →L[ℝ] F :=
      (NormedSpace.fromTangentSpace (0 : F)).toContinuousLinearMap
    have hactual : HasMFDerivAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, F) (0 : F)) 𝓘(ℝ, F)
        (fun u' : TangentSpace 𝓘(ℝ, F) (0 : F) ↦ scaledEuclideanMap F c ⟨0, u'⟩) 0 (c • L) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((L.hasFDerivAt.const_smul c).const_add (0 : F))
    have heq := DFunLike.congr_fun
      (hasMFDerivAt_unique hactual (hR.hasMFDerivAt_zero (0 : F))) u
    have hLu : L u = w := (NormedSpace.fromTangentSpace (0 : F)).apply_symm_apply w
    have hidu : (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) u : F) = w := hLu
    change c • L u = (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) u : F) at heq
    rw [hLu, hidu] at heq
    exact smul_left_injective ℝ hw0 (heq.trans (one_smul ℝ w).symm)
  · subst hc
    have heq : scaledEuclideanMap F 1 = euclideanRetraction F := by
      funext z; simp [scaledEuclideanMap, euclideanRetraction]
    rw [heq]; exact isRetraction_euclideanRetraction F r

/-- **Negative witness on general manifolds:** the bundle projection `p ↦ p.proj` is smooth on `TN`
and satisfies `(y, 0) ↦ y` everywhere, yet is never a local retraction on a nonempty manifold of
positive dimension (`Nontrivial E`). -/
theorem not_isLocalRetraction_proj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Nonempty N] [IsManifold I 1 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (r : ℕ∞ω) (dom : Set (TangentBundle I N)) :
    ¬ IsLocalRetraction I N r dom (fun p : TangentBundle I N ↦ p.proj) := by
  intro hR
  obtain ⟨y⟩ := ‹Nonempty N›
  have : Nontrivial (TangentSpace I y) := inferInstanceAs (Nontrivial E)
  obtain ⟨u, hu0⟩ := exists_ne (0 : TangentSpace I y)
  have hconst : mfderiv 𝓘(ℝ, TangentSpace I y) I
      (fun _ : TangentSpace I y ↦ y) (0 : TangentSpace I y) u = 0 := by rw [mfderiv_const]; rfl
  exact hu0 ((hR.mfderiv_apply_zero y u).symm.trans hconst)

end Witnesses

end Manifold

end
