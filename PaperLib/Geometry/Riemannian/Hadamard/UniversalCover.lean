/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Geometry.Riemannian.Hadamard.HingeAngle
public import PaperLib.Topology.GeometricManifolds.MetricCompleteness
public import Mathlib.Topology.Covering.Deck
public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.IsLocalHomeomorph
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Universal Riemannian Coverings, Normal Balls, and Deck Isometries

Global injectivity radius of compact Riemannian manifolds, canonical smooth Riemannian universal
cover (`Riemannian.RiemannianUniversalCover`), centered ball diffeomorphisms and distance
preservation along Hadamard coverings, smooth deck isometries (`Riemannian.deckRiemannianIsometry`),
and circle witnesses, under standard Lean axioms.

## Main declarations

* `Riemannian.injectivityRadius`, `Riemannian.injectivityRadius_pos`,
  `Riemannian.isNormalDomain_ball_injectivityRadius`: global injectivity radius and normal balls.
* `Riemannian.RiemannianUniversalCover`, `Riemannian.RiemannianUniversalCover.proj`,
  `Riemannian.RiemannianUniversalCover.isCoveringMap_proj`,
  `Riemannian.RiemannianUniversalCover.isLocalRiemannianIsometry_proj`,
  `Riemannian.RiemannianUniversalCover.hasNonposSectionalCurvature`: canonical universal cover.
* `Riemannian.image_proj_ball_eq`, `Riemannian.injOn_proj_ball`,
  `Riemannian.dist_proj_eq_of_dist_lt`, `Riemannian.hasUniformLocalIsometryRadius_half`,
  `Riemannian.deckRiemannianIsometry`, `Riemannian.proj_eq_iff_exists_deck_smul`:
  Hadamard covering balls and deck isometries.
* `Riemannian.circle_universalCover_witness`,
  `Riemannian.not_hasUniformLocalIsometryRadius_addCircleMk_half`: circle witnesses and sharpness.

## Source correspondence

* TeX outline `UniversalCover.tex` (`\label{sec:uc-universal-cover}`):
  `\label{def:uc-injectivity-radius}`, `\label{thm:uc-riemannian-cover}`,
  `\label{ex:uc-circle-witness}`.
-/
public noncomputable section
open Bundle Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology
namespace Riemannian
/-! ### 1. Injectivity Radius on Compact Riemannian Manifolds -/
section InjectivityRadius
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
section Defs
variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
/-- Global **injectivity radius** of `(M, g)`: supremum of `r ≥ 0` with `Metric.ball 0 r` normal at
every `q : M`. -/
def injectivityRadius : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r)}

/-- Definitional formula for `injectivityRadius`. -/
theorem injectivityRadius_def : injectivityRadius I M =
      sSup {r : ℝ | 0 ≤ r ∧ ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r)} := by rfl

/-- The injectivity radius is always nonnegative. -/
theorem injectivityRadius_nonneg : 0 ≤ injectivityRadius I M := Real.sSup_nonneg fun _ hr ↦ hr.1
end Defs
section CompactInjectivityRadius
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
private theorem bddAbove_normalRadiusSet [IsRiemannianManifold I M] [Nonempty M]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r)} := by
  obtain ⟨q₀⟩ : Nonempty M := inferInstance
  have hfin : Module.finrank ℝ (TangentSpace I q₀) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace q₀
  have _ : Nontrivial (TangentSpace I q₀) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw0⟩ := exists_ne (0 : TangentSpace I q₀); let u : TangentSpace I q₀ := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw0
  set D := Metric.diam (Set.univ : Set M); have hD : 0 ≤ D := Metric.diam_nonneg
  refine ⟨D + 1, fun r hr ↦ ?_⟩; by_contra hgt; push Not at hgt
  let v : TangentSpace I q₀ := (D + 1 / 2) • u
  have hv_norm : ‖v‖ = D + 1 / 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
  have hv_ball : v ∈ Metric.ball (0 : TangentSpace I q₀) r := by
    rw [mem_ball_zero_iff, hv_norm]; linarith
  have hdist : dist q₀ (riemannianExp I M q₀ v) = D + 1 / 2 := by
    rw [(hr.2 q₀).dist_riemannianExp_eq_of_mem_ball Subset.rfl hv_ball, hv_norm]
  have := Metric.dist_le_diam_of_mem isBounded_of_compactSpace
    (mem_univ q₀) (mem_univ (riemannianExp I M q₀ v)); linarith

/-- On a compact nonempty boundaryless Riemannian manifold of positive dimension,
`0 < injectivityRadius I M`. -/
theorem injectivityRadius_pos [IsRiemannianManifold I M] [Nonempty M]
    (hdim : 1 ≤ Module.finrank ℝ E) : 0 < injectivityRadius I M := by
  obtain ⟨r₀, hr₀, U, -, hU, hnorm⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)
    ).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  exact lt_of_lt_of_le hr₀ (le_csSup (bddAbove_normalRadiusSet hdim)
    ⟨hr₀.le, fun q ↦ hnorm q (hU (mem_univ q))⟩)

/-- Every `0 < r < injectivityRadius I M` yields a normal tangent ball at every `q : M`. -/
theorem isNormalDomain_ball_of_lt_injectivityRadius (q : M) {r : ℝ}
    (hr₀ : 0 < r) (hr : r < injectivityRadius I M) : IsNormalDomain I M q (Metric.ball 0 r) := by
  obtain ⟨r₀, hr₀', U, -, hU, hnorm⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)
    ).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  have hne : {s : ℝ | 0 ≤ s ∧ ∀ x : M, IsNormalDomain I M x (Metric.ball 0 s)}.Nonempty :=
    ⟨r₀, hr₀'.le, fun x ↦ hnorm x (hU (mem_univ x))⟩
  obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hne hr
  exact (hs.2 q).ball (Metric.ball_subset_ball hrs.le) hr₀

/-- **Global normal ball at the injectivity radius**: `Metric.ball 0 (injectivityRadius I M)` is a
normal domain at every `q : M`. -/
theorem isNormalDomain_ball_injectivityRadius [IsRiemannianManifold I M]
    (hdim : 1 ≤ Module.finrank ℝ E) (q : M) :
    IsNormalDomain I M q (Metric.ball 0 (injectivityRadius I M)) := by
  let _ : Nonempty M := ⟨q⟩; set R := injectivityRadius I M
  have hR : 0 < R := injectivityRadius_pos hdim
  have hsub (s : ℝ) (hs₀ : 0 < s) (hsR : s < R) :=
    isNormalDomain_ball_of_lt_injectivityRadius q hs₀ hsR
  refine
    { isOpen := Metric.isOpen_ball
      zero_mem := Metric.mem_ball_self hR
      starConvex := (convex_ball 0 R).starConvex (Metric.mem_ball_self hR)
      subset_expDomain := fun v hv ↦ by
        rw [mem_ball_zero_iff] at hv; set s := (‖v‖ + R) / 2
        exact (hsub s (by positivity) (by dsimp only [s]; linarith)).subset_expDomain
          (by rw [mem_ball_zero_iff]; dsimp only [s]; linarith)
      injOn := fun u hu v hv huv ↦ by
        rw [mem_ball_zero_iff] at hu hv; set s := (max ‖u‖ ‖v‖ + R) / 2
        have hs₀ : 0 < s := by dsimp only [s]; linarith [norm_nonneg u, le_max_left ‖u‖ ‖v‖]
        exact (hsub s hs₀ (by dsimp only [s]; linarith [max_lt hu hv])).injOn
          (by rw [mem_ball_zero_iff]; dsimp only [s]; linarith [le_max_left ‖u‖ ‖v‖])
          (by rw [mem_ball_zero_iff]; dsimp only [s]; linarith [le_max_right ‖u‖ ‖v‖]) huv
      isLocalDiffeomorphOn := fun v ↦ by
        have hv : ‖v.1‖ < R := mem_ball_zero_iff.mp v.2; set s := (‖v.1‖ + R) / 2
        exact (hsub s (by positivity) (by dsimp only [s]; linarith)).isLocalDiffeomorphOn
          ⟨v.1, by rw [mem_ball_zero_iff]; dsimp only [s]; linarith⟩ }

/-- Every `0 < r ≤ injectivityRadius I M` yields a normal domain `Metric.ball 0 r` at `q : M`. -/
theorem isNormalDomain_ball_of_le_injectivityRadius [IsRiemannianManifold I M]
    (hdim : 1 ≤ Module.finrank ℝ E) (q : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ injectivityRadius I M) : IsNormalDomain I M q (Metric.ball 0 r) :=
  (isNormalDomain_ball_injectivityRadius hdim q).ball (Metric.ball_subset_ball hr) hr₀
end CompactInjectivityRadius
end InjectivityRadius
/-! ### 2. Canonical `RiemannianUniversalCover` and Hadamard Covering Properties -/
/-- Canonical **Riemannian universal cover** of `(M, g)` at `p : M`, wrapping
`TauCeti.UniversalCover p` so smooth charts and the pullback metric live on a dedicated carrier. -/
@[ext]
structure RiemannianUniversalCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] (p : M) where
  /-- Construct a point of `RiemannianUniversalCover I p` from `TauCeti.UniversalCover p`. -/
  ofUniversalCover ::
  /-- Underlying point in `TauCeti.UniversalCover p`. -/
  toUniversalCover : TauCeti.UniversalCover p

/-- Curvature pullback along any smooth local Riemannian isometry. -/
theorem hasNonposSectionalCurvature_of_isLocalRiemannianIsometry
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H₁ X] [IsManifold I₁ ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : X ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H₂ M] [IsManifold I₂ ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M ↦ TangentSpace I₂ y)]
    {f : X → M} (hf : IsLocalRiemannianIsometry I₁ I₂ f)
    (hKM : HasNonposSectionalCurvature I₂ M) : HasNonposSectionalCurvature I₁ X := by
  rw [hasNonposSectionalCurvature_iff] at hKM ⊢; intro x u v huv
  rw [← hf.sectionalCurvature_mfderiv]; refine hKM (f x) _ _ ?_
  obtain ⟨L, hL⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have hcomp : L.toLinearEquiv ∘ ![u, v] = ![mfderiv I₁ I₂ f x u, mfderiv I₁ I₂ f x v] := by
    ext i; fin_cases i <;> simp [hL]
  rw [← hcomp]
  exact (L.toLinearEquiv.toLinearMap.linearIndependent_iff (LinearEquiv.ker L.toLinearEquiv)).2 huv
namespace RiemannianUniversalCover
section Topological
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] (p : M)
/-- Induced topology on `RiemannianUniversalCover I p` from `TauCeti.UniversalCover p`. -/
@[reducible]
instance instTopologicalSpace : TopologicalSpace (RiemannianUniversalCover I p) :=
  TopologicalSpace.induced toUniversalCover inferInstance

/-- Canonical homeomorphism `RiemannianUniversalCover I p ≃ₜ TauCeti.UniversalCover p`. -/
def homeomorph : RiemannianUniversalCover I p ≃ₜ TauCeti.UniversalCover p where
  toFun := toUniversalCover; invFun := ofUniversalCover; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Covering projection `RiemannianUniversalCover I p → M`. -/
def proj (x : RiemannianUniversalCover I p) : M := TauCeti.UniversalCover.proj x.toUniversalCover

/-- Definitional formula for `RiemannianUniversalCover.proj`. -/
theorem proj_def (x : RiemannianUniversalCover I p) :
    proj I p x = TauCeti.UniversalCover.proj x.toUniversalCover := by rfl

/-- Distinguished basepoint lift in `RiemannianUniversalCover I p` over `p : M`. -/
def basepoint : RiemannianUniversalCover I p :=
  ⟨(TauCeti.UniversalCover.basepointLift p : TauCeti.UniversalCover p)⟩

/-- Definitional formula for `RiemannianUniversalCover.basepoint`. -/
theorem basepoint_def :
    basepoint I p = ⟨(TauCeti.UniversalCover.basepointLift p : TauCeti.UniversalCover p)⟩ := by
  rfl

@[simp]
theorem proj_basepoint : proj I p (basepoint I p) = p := TauCeti.UniversalCover.proj_basepointLift p

/-- Nonemptiness of `RiemannianUniversalCover I p`. -/
instance instNonempty : Nonempty (RiemannianUniversalCover I p) := ⟨basepoint I p⟩

/-- Path-connectedness of `RiemannianUniversalCover I p`. -/
instance instPathConnectedSpace : PathConnectedSpace (RiemannianUniversalCover I p) :=
  (homeomorph I p).symm.surjective.pathConnectedSpace (homeomorph I p).symm.continuous

/-- Connectedness of `RiemannianUniversalCover I p`. -/
instance instConnectedSpace : ConnectedSpace (RiemannianUniversalCover I p) :=
  PathConnectedSpace.connectedSpace
end Topological
section SmoothAndRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (p : M)
/-- The projection `RiemannianUniversalCover.proj I p` is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj I p) := by
  let _ : LocallyPathConnectedSpace M :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I M
  let _ : TauCeti.SemilocallySimplyConnectedSpace M :=
    ModelWithCorners.semilocallySimplyConnectedSpace I M
  exact (TauCeti.UniversalCover.isCoveringMap p).comp_homeomorph (homeomorph I p)

/-- When `M` is preconnected, `RiemannianUniversalCover.proj I p` is surjective. -/
theorem surjective_proj [PreconnectedSpace M] : Function.Surjective (proj I p) :=
  IsCoveringMap.surjective (isCoveringMap_proj I p)

/-- Simple connectivity of `RiemannianUniversalCover I p`. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace (RiemannianUniversalCover I p) := by
  let _ : LocallyPathConnectedSpace M :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I M
  let _ : TauCeti.SemilocallySimplyConnectedSpace M :=
    ModelWithCorners.semilocallySimplyConnectedSpace I M
  exact (homeomorph I p).toHomotopyEquiv.simplyConnectedSpace

/-- Pulled-back `ChartedSpace H` structure on `RiemannianUniversalCover I p`. -/
@[reducible]
instance instChartedSpace : ChartedSpace H (RiemannianUniversalCover I p) :=
  IsLocalHomeomorph.chartedSpaceComap (isCoveringMap_proj I p).isLocalHomeomorph

/-- Hausdorff separation on `RiemannianUniversalCover I p` when `M` is Hausdorff. -/
instance instT2Space [T2Space M] : T2Space (RiemannianUniversalCover I p) :=
  (isCoveringMap_proj I p).t2Space

/-- Smooth manifold structure on `RiemannianUniversalCover I p`. -/
instance instIsManifold [IsManifold I ∞ M] : IsManifold I ∞ (RiemannianUniversalCover I p) :=
  IsLocalHomeomorph.isManifold_chartedSpaceComap (isCoveringMap_proj I p).isLocalHomeomorph

/-- Local compactness of `RiemannianUniversalCover I p` in finite dimension. -/
instance instLocallyCompactSpace [FiniteDimensional ℝ E] :
    LocallyCompactSpace (RiemannianUniversalCover I p) :=
  Manifold.locallyCompact_of_finiteDimensional I
section PullbackRiemannian
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
/-- Pulled-back smooth Riemannian metric on `RiemannianUniversalCover I p`. -/
def pullbackMetric :
    ContMDiffRiemannianMetric I ∞ E (fun x : RiemannianUniversalCover I p ↦ TangentSpace I x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).pullback (proj I p)
    (IsLocalHomeomorph.contMDiff_chartedSpaceComap (I := I) (n := (⊤ : ℕ∞) + 1)
      (isCoveringMap_proj I p).isLocalHomeomorph)
    fun x ↦ ((IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap (I := I) (n := ∞)
      (isCoveringMap_proj I p).isLocalHomeomorph).isInvertible_mfderiv (by simp) x).injective

/-- Pullback `RiemannianBundle` instance on `RiemannianUniversalCover I p`. -/
@[reducible]
instance instRiemannianBundle :
    RiemannianBundle (fun x : RiemannianUniversalCover I p ↦ TangentSpace I x) :=
  ⟨(pullbackMetric I p).toRiemannianMetric⟩

/-- Smoothness of the pullback Riemannian metric on `RiemannianUniversalCover I p`. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle I ∞ E (fun x : RiemannianUniversalCover I p ↦ TangentSpace I x) :=
  Bundle.instIsContMDiffRiemannianBundle (pullbackMetric I p)

/-- Continuity of the pullback Riemannian metric on `RiemannianUniversalCover I p`. -/
instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : RiemannianUniversalCover I p ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The universal covering projection `proj I p` is a smooth local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_proj : IsLocalRiemannianIsometry I I (proj I p) := by
  have hld : IsLocalDiffeomorph I I ∞ (proj I p) :=
    IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap
      (isCoveringMap_proj I p).isLocalHomeomorph
  refine ⟨IsLocalHomeomorph.contMDiff_chartedSpaceComap (isCoveringMap_proj I p).isLocalHomeomorph,
    fun x ↦ hld.isInvertible_mfderiv (by simp) x, fun x v w ↦ ?_⟩
  change inner ℝ (mfderiv I I (proj I p) x v) (mfderiv I I (proj I p) x w) =
    (pullbackMetric I p).inner x v w; dsimp only [pullbackMetric]
  rw [ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

/-- Intrinsic Riemannian `MetricSpace` structure on `RiemannianUniversalCover I p`, inducing the
underlying manifold topology definitionally. -/
@[reducible]
instance instMetricSpace [T2Space M] :
    MetricSpace (RiemannianUniversalCover I p) :=
  TauCeti.MetricSpace.ofRiemannianMetric I (RiemannianUniversalCover I p)

/-- `IsRiemannianManifold` instance for `RiemannianUniversalCover I p`. -/
instance instIsRiemannianManifold [T2Space M] :
    IsRiemannianManifold I (RiemannianUniversalCover I p) := inferInstance

/-- Nonpositive sectional curvature pulls back from `M` to `RiemannianUniversalCover I p`. -/
theorem hasNonposSectionalCurvature [T2Space M] (hKM : HasNonposSectionalCurvature I M) :
    HasNonposSectionalCurvature I (RiemannianUniversalCover I p) :=
  hasNonposSectionalCurvature_of_isLocalRiemannianIsometry (isLocalRiemannianIsometry_proj I p) hKM
end PullbackRiemannian
end SmoothAndRiemannian
section Complete
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] (p : M)
/-- Completeness of `RiemannianUniversalCover I p` whenever `M` is complete. -/
instance instCompleteSpace : CompleteSpace (RiemannianUniversalCover I p) := by
  let x₀ : RiemannianUniversalCover I p := basepoint I p
  have hx₀ : proj I p x₀ = p := proj_basepoint I p
  have hloc : IsLocalRiemannianIsometry I I (proj I p) := isLocalRiemannianIsometry_proj I p
  have hcov : IsCoveringMap (proj I p) := isCoveringMap_proj I p
  rw [completeSpace_iff_isGeodesicallyCompleteAt (I := I) x₀,
    isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]; intro v
  let w : TangentSpace I p := tangentSpaceCast I (proj I p x₀) p (mfderiv I I (proj I p) x₀ v)
  have hγM : IsGeodesicCurveOnFrom I (maximalGeodesic I M p w) Set.univ p w :=
    geodesicInterval_eq_univ_of_completeSpace p w ▸
      isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p w
  have hγM_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (maximalGeodesic I M p w) :=
    contMDiffOn_univ.mp hγM.isGeodesicCurveOn.contMDiffOn_infty
  let γ_map : C(ℝ, M) := ⟨maximalGeodesic I M p w, hγM_smooth.continuous⟩
  have hγ_coe : (γ_map : ℝ → M) = maximalGeodesic I M p w := rfl
  obtain ⟨γU, ⟨hγU0, hγU_proj⟩, -⟩ := hcov.existsUnique_continuousMap_lifts γ_map (0 : ℝ) x₀
    (by rw [hx₀, hγ_coe, maximalGeodesic_zero])
  have hγU_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γU :=
    (IsLocalHomeomorph.contMDiff_chartedSpaceComap_iff hcov.isLocalHomeomorph).mpr
      ⟨γU.continuous, by rwa [hγU_proj, hγ_coe]⟩
  have hγU_geo : IsGeodesicCurveOn I γU (Ioo (-1) 2) := by
    apply (hloc.isGeodesicCurveOn_comp_iff (hγU_smooth.contMDiffOn.of_le (by simp))).mp
    rw [hγU_proj, hγ_coe]; exact hγM.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have hγU_from : IsGeodesicCurveOnFrom I γU (Ioo (-1) 2) x₀ v := by
    refine ⟨hγU_geo, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
    have htm := tangentMap_curveVelocityLiftWithin (I := I) (J := I) (u := Set.univ)
      (hloc.mdifferentiableAt (γU 0))
      (hγU_smooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
    rw [hγU_proj, hγ_coe, curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_univ, hγM.initial_eq] at htm
    have htm_v : tangentMap I I (proj I p) (TotalSpace.mk' E x₀ v) = TotalSpace.mk' E p w :=
      TotalSpace.ext hx₀ (TauCeti.heq_tangentSpaceCast hx₀ (mfderiv I I (proj I p) x₀ v)).symm
    have hgen : ∀ (y : RiemannianUniversalCover I p) (hy : y = x₀) (u : TangentSpace I y),
        tangentMap I I (proj I p) (TotalSpace.mk' E y u) =
          tangentMap I I (proj I p) (TotalSpace.mk' E x₀ v) →
        TotalSpace.mk' E y u = TotalSpace.mk' E x₀ v := fun y hy u hu ↦ by
      subst hy
      have hz' : mfderiv I I (proj I p) x₀ u = mfderiv I I (proj I p) x₀ v := by
        simpa [tangentMap] using hu
      rw [hloc.mfderiv_injective x₀ hz']
    exact hgen (γU 0) hγU0 (curveVelocity I γU 0) (htm.trans htm_v.symm)
  exact hγU_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩
end Complete
end RiemannianUniversalCover
/-- Every smooth local Riemannian isometry is globally `1`-Lipschitz for the Riemannian distance. -/
theorem dist_proj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (x y : X) :
    dist (pr x) (pr y) ≤ dist x y := hloc.dist_apply_le x y
section HadamardCovering
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
private theorem image_riemannianExp_ball_eq_metricBall
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    [IsRiemannianManifold I N] {q : N} {r : ℝ} (hr : 0 < r)
    (hN : IsNormalDomain I N q (Metric.ball 0 r)) :
    riemannianExp I N q '' Metric.ball 0 r = Metric.ball q r := by
  rw [hN.image_riemannianExp_ball Subset.rfl]; ext z
  simp only [Metric.mem_eball', Metric.mem_ball', edist_dist]; exact ENNReal.ofReal_lt_ofReal_iff hr

/-- **Centered ball surjection on a Hadamard covering.** Whenever `Metric.ball 0 r` (`r > 0`) is a
normal domain at `pr x`, `pr` maps `Metric.ball x r` onto `Metric.ball (pr x) r`. -/
theorem image_proj_ball_eq [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) {x : X} {r : ℝ} (hr : 0 < r)
    (hN : IsNormalDomain I M (pr x) (Metric.ball 0 r)) :
    pr '' Metric.ball x r = Metric.ball (pr x) r := by
  have hX : IsNormalDomain I X x (Metric.ball 0 r) :=
    isNormalDomain_ball_of_hasNonposSectionalCurvature hKX x hr
  obtain ⟨L, hL⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x
  have hLball : L '' Metric.ball (0 : TangentSpace I x) r = Metric.ball 0 r := by
    ext w; exact ⟨by rintro ⟨v, hv, rfl⟩; simpa [mem_ball_zero_iff] using hv,
      fun hw ↦ ⟨L.symm w, by simpa [mem_ball_zero_iff] using hw, L.apply_symm_apply w⟩⟩
  rw [← image_riemannianExp_ball_eq_metricBall hr hX,
    ← image_riemannianExp_ball_eq_metricBall hr hN, ← hLball, image_image, image_image]
  exact image_congr fun v hv ↦ by rw [hloc.riemannianExp_mfderiv_of_mem_normalBall hX hN hv, hL]

omit [IsRiemannianManifold I M] in
/-- **Centered ball injectivity on a Hadamard covering.** Whenever `Metric.ball 0 r` (`r > 0`) is a
normal domain at `pr x`, `pr` is injective on `Metric.ball x r`. -/
theorem injOn_proj_ball [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) {x : X} {r : ℝ} (hr : 0 < r)
    (hN : IsNormalDomain I M (pr x) (Metric.ball 0 r)) : InjOn pr (Metric.ball x r) := by
  have hX : IsNormalDomain I X x (Metric.ball 0 r) :=
    isNormalDomain_ball_of_hasNonposSectionalCurvature hKX x hr
  obtain ⟨L, hL⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x; intro y₁ hy₁ y₂ hy₂ hpr
  have hv₁ : hadamardLog hKX x y₁ ∈ Metric.ball (0 : TangentSpace I x) r := by
    rw [mem_ball_zero_iff, norm_hadamardLog]; simpa [Metric.mem_ball, dist_comm] using hy₁
  have hv₂ : hadamardLog hKX x y₂ ∈ Metric.ball (0 : TangentSpace I x) r := by
    rw [mem_ball_zero_iff, norm_hadamardLog]; simpa [Metric.mem_ball, dist_comm] using hy₂
  have hexp : riemannianExp I M (pr x) (L (hadamardLog hKX x y₁)) =
      riemannianExp I M (pr x) (L (hadamardLog hKX x y₂)) := by
    rw [hL, hL, ← hloc.riemannianExp_mfderiv_of_mem_normalBall hX hN hv₁,
      ← hloc.riemannianExp_mfderiv_of_mem_normalBall hX hN hv₂,
      riemannianExp_hadamardLog, riemannianExp_hadamardLog, hpr]
  have hv_eq := L.injective (hN.injOn (by simpa [mem_ball_zero_iff] using hv₁)
    (by simpa [mem_ball_zero_iff] using hv₂) hexp)
  rw [← riemannianExp_hadamardLog hKX x y₁, ← riemannianExp_hadamardLog hKX x y₂, hv_eq]

/-- **Centered distance preservation on a Hadamard covering.** Whenever `Metric.ball 0 r` (`r > 0`)
is a normal domain at `pr x` and `dist x y < r`, `dist (pr x) (pr y) = dist x y`. -/
theorem dist_proj_eq_of_dist_lt [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) {x y : X} {r : ℝ} (hr : 0 < r)
    (hN : IsNormalDomain I M (pr x) (Metric.ball 0 r)) (hxy : dist x y < r) :
    dist (pr x) (pr y) = dist x y := by
  have hX : IsNormalDomain I X x (Metric.ball 0 r) :=
    isNormalDomain_ball_of_hasNonposSectionalCurvature hKX x hr
  obtain ⟨L, hL⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x; set v := hadamardLog hKX x y
  have hv : v ∈ Metric.ball (0 : TangentSpace I x) r := by
    rw [mem_ball_zero_iff, norm_hadamardLog]; exact hxy
  calc dist (pr x) (pr y)
      = dist (pr x) (pr (riemannianExp I X x v)) := by rw [riemannianExp_hadamardLog]
    _ = dist (pr x) (riemannianExp I M (pr x) (L v)) := by
        rw [hloc.riemannianExp_mfderiv_of_mem_normalBall hX hN hv, hL]
    _ = ‖L v‖ :=
        hN.dist_riemannianExp_eq_of_mem_ball Subset.rfl (by simpa [mem_ball_zero_iff] using hv)
    _ = dist x y := by rw [L.norm_map, norm_hadamardLog]

/-- **Half-radius uniform local metric isometry.** If `Metric.ball 0 r` (`r > 0`) is a normal
domain at every point of `M`, then any smooth local Riemannian isometry `pr : X → M` from a
Hadamard manifold `X` satisfies `HasUniformLocalIsometryRadius pr (r / 2)`. -/
theorem hasUniformLocalIsometryRadius_half [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) {r : ℝ} (hr : 0 < r)
    (hN : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r)) :
    HasUniformLocalIsometryRadius pr (r / 2) := by
  rw [Metric.hasUniformLocalIsometryRadius_iff]
  refine ⟨half_pos hr, fun x ↦ ⟨image_proj_ball_eq hloc hKX (half_pos hr)
    ((hN (pr x)).ball (Metric.ball_subset_ball (by linarith)) (half_pos hr)), fun a ha b hb ↦ ?_⟩⟩
  rw [Metric.mem_ball] at ha hb
  exact dist_proj_eq_of_dist_lt hloc hKX hr (hN (pr a)) (by linarith [dist_triangle_right a b x])

/-- On a compact smooth boundaryless Riemannian manifold `M` of positive dimension, any smooth local
Riemannian isometry `pr : X → M` from a Hadamard manifold `X` has uniform local metric isometry
radius `injectivityRadius I M / 2`. -/
theorem hasUniformLocalIsometryRadius_half_injectivityRadius
    [SimplyConnectedSpace X] [CompleteSpace X] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) :
    HasUniformLocalIsometryRadius pr (injectivityRadius I M / 2) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance; let _ : Nonempty M := ⟨pr x₀⟩
  exact hasUniformLocalIsometryRadius_half hloc hKX (injectivityRadius_pos hdim)
    (isNormalDomain_ball_injectivityRadius hdim)
end HadamardCovering
section DeckIsometries
section ManifoldDeck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
private theorem isLocalDiffeomorph_of_isLocalRiemannianIsometry
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) : IsLocalDiffeomorph I I ∞ pr :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq hloc.contMDiff (by simp) fun y ↦
    ⟨(hloc.exists_linearIsometryEquiv_eq_mfderiv y).choose.toContinuousLinearEquiv, by
      ext v; exact (hloc.exists_linearIsometryEquiv_eq_mfderiv y).choose_spec v⟩

private theorem contMDiff_deck_coe {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) : ContMDiff I I ∞ (γ.1 : X → X) :=
  ContMDiff.of_comp_isLocalDiffeomorph (isLocalDiffeomorph_of_isLocalRiemannianIsometry hloc)
    γ.1.continuous (by rw [deck.comp_eq γ]; exact hloc.contMDiff)

/-- Every deck transformation `γ : deck pr` of a smooth local Riemannian isometry `pr : X → M` is a
global `C^∞` `RiemannianIsometry I I X X`. -/
def deckRiemannianIsometry {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) :
    RiemannianIsometry I I X X where
  toEquiv := γ.1.toEquiv; contMDiff_toFun := contMDiff_deck_coe hloc γ
  contMDiff_invFun := contMDiff_deck_coe hloc γ⁻¹; inner_mfderiv' x v w := by
    have hcont := contMDiff_deck_coe hloc γ; have htm (u : TangentSpace I x) :
        TotalSpace.mk' E (pr (γ.1 x)) (mfderiv I I pr (γ.1 x) (mfderiv I I γ.1 x u)) =
          TotalSpace.mk' E (pr x) (mfderiv I I pr x u) := by
      have hc := congrArg (fun f ↦ f (TotalSpace.mk' E x u))
        (tangentMap_comp (I := I) (I' := I) (I'' := I)
          (hloc.contMDiff.mdifferentiable (by simp)) (hcont.mdifferentiable (by simp)))
      rw [deck.comp_eq γ] at hc; exact hc.symm
    have hgen : ∀ (q : M) (a₁ b₁ : TangentSpace I q), q = pr x →
        TotalSpace.mk' E q a₁ = TotalSpace.mk' E (pr x) (mfderiv I I pr x v) →
        TotalSpace.mk' E q b₁ = TotalSpace.mk' E (pr x) (mfderiv I I pr x w) →
        inner ℝ a₁ b₁ = inner ℝ (mfderiv I I pr x v) (mfderiv I I pr x w) := by
      rintro q a₁ b₁ rfl ha hb; rw [TotalSpace.mk_inj.mp ha, TotalSpace.mk_inj.mp hb]
    change inner ℝ (mfderiv I I γ.1 x v) (mfderiv I I γ.1 x w) = inner ℝ v w
    rw [← hloc.inner_mfderiv (γ.1 x),
      hgen (pr (γ.1 x)) _ _ (deck.proj_smul γ x) (htm v) (htm w), hloc.inner_mfderiv x]

@[simp]
theorem deckRiemannianIsometry_apply {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (x : X) : deckRiemannianIsometry hloc γ x = γ • x := by rfl

/-- Coercion formula for `deckRiemannianIsometry`. -/
theorem coe_deckRiemannianIsometry {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) : (deckRiemannianIsometry hloc γ : X → X) = (γ • ·) := by rfl
end ManifoldDeck
/-- Deck transformations preserve Riemannian distances on `X`. -/
theorem dist_deck_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (x y : X) :
    dist (γ • x) (γ • y) = dist x y := IsometryClass.dist_eq (deckRiemannianIsometry hloc γ) x y

/-- **Free action of the deck group.** On any preconnected covering `pr : X → M`, `γ • x = x` holds
if and only if `γ = 1`. -/
theorem deck_smul_eq_self_iff {X M : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace M] {pr : X → M} (hcov : IsCoveringMap pr) {γ : deck pr} {x : X} :
    γ • x = x ↔ γ = 1 :=
  ⟨fun h ↦ TauCeti.Deck.eq_of_smul_eq_smul hcov γ 1 (h.trans (one_smul (deck pr) x).symm),
    fun h ↦ by rw [h, one_smul]⟩

/-- **Fiber transitivity of the deck group on a simply connected manifold cover.** Two points
`x, y : X` have the same projection `pr x = pr y` if and only if some deck transformation sends `x`
to `y`. -/
theorem proj_eq_iff_exists_deck_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [SimplyConnectedSpace X]
    {M : Type*} [TopologicalSpace M] {pr : X → M} (hcov : IsCoveringMap pr) {x y : X} :
    pr x = pr y ↔ ∃ γ : deck pr, γ • x = y := by
  let _ : LocallyPathConnectedSpace X :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I X
  refine ⟨fun hxy ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ (deck.proj_smul γ x).symm⟩; obtain ⟨h, hhx, hcomp⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace hcov hcov hxy rfl
  exact ⟨⟨h, hcomp⟩, hhx⟩
end DeckIsometries
/-! ### 3. Concrete Circle Witnesses and Half-Radius Sharpness -/
section Witnesses
/-- **Concrete witness on the unit circle `S¹`**: `Metric.sphere (0 : ℂ) 1` has positive
injectivity radius and a Hadamard `RiemannianUniversalCover` admitting a nontrivial deck
transformation `γ ≠ 1` acting as a global `RiemannianIsometry`. -/
theorem circle_universalCover_witness :
    let S1 := Metric.sphere (0 : ℂ) 1
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ConnectedSpace S1 := connectedSpace_sphere 1
    let _ : MetricSpace S1 := MetricSpace.ofRiemannianMetric (𝓡 1) S1
    let p₀ : S1 := ⟨1, by rw [mem_sphere_zero_iff_norm]; simp⟩
    let X := RiemannianUniversalCover (𝓡 1) p₀
    0 < injectivityRadius (𝓡 1) S1 ∧
      HasNonposSectionalCurvature (𝓡 1) X ∧
      HasUniformLocalIsometryRadius (RiemannianUniversalCover.proj (𝓡 1) p₀)
        (injectivityRadius (𝓡 1) S1 / 2) ∧
      ∃ γ : deck (RiemannianUniversalCover.proj (𝓡 1) p₀), γ ≠ 1 := by
  intro S1 instFact instConn instMS p₀ X
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by rw [finrank_euclideanSpace_fin]
  have hKS1 : HasNonposSectionalCurvature (𝓡 1) S1 := by
    rw [hasNonposSectionalCurvature_iff]; intro x u v huv
    have hle := huv.fintype_card_le_finrank
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin] at hle; omega
  have hKX := RiemannianUniversalCover.hasNonposSectionalCurvature (𝓡 1) p₀ hKS1
  have hcov := RiemannianUniversalCover.isCoveringMap_proj (𝓡 1) p₀
  have hloc := RiemannianUniversalCover.isLocalRiemannianIsometry_proj (𝓡 1) p₀
  have hnotSC : ¬ SimplyConnectedSpace S1 := fun _ ↦ by
    let e : Circle ≃ₜ S1 :=
      { toFun := fun z ↦ ⟨z.1, mem_sphere_zero_iff_norm.mpr z.norm_coe⟩,
        invFun := fun z ↦ ⟨z.1, by simp [Submonoid.unitSphere]⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        continuous_toFun := continuous_subtype_val.subtype_mk _,
        continuous_invFun := continuous_subtype_val.subtype_mk
          (fun z ↦ by simp [Submonoid.unitSphere]) }
    exact Circle.not_simplyConnectedSpace (e.toHomotopyEquiv.simplyConnectedSpace (Y := S1))
  have hex_γ : ∃ γ : deck (RiemannianUniversalCover.proj (𝓡 1) p₀), γ ≠ 1 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (RiemannianUniversalCover.proj (𝓡 1) p₀) := fun x y hxy ↦ by
      obtain ⟨γ, rfl⟩ := (proj_eq_iff_exists_deck_smul (𝓡 1) hcov).mp hxy; rw [hall γ, one_smul]
    have hbij : Function.Bijective (RiemannianUniversalCover.proj (𝓡 1) p₀) :=
      ⟨hinj, hcov.surjective⟩
    let eProj : X ≃ₜ S1 :=
      { toEquiv := Equiv.ofBijective _ hbij, continuous_toFun := hcov.continuous,
        continuous_invFun := continuous_def.mpr fun U hU ↦ by
          have hpre : (Equiv.ofBijective _ hbij).symm ⁻¹' U =
              RiemannianUniversalCover.proj (𝓡 1) p₀ '' U := Set.ext fun y ↦
            ⟨fun hy ↦ ⟨_, hy, (Equiv.ofBijective _ hbij).apply_symm_apply y⟩,
              by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
          change IsOpen ((Equiv.ofBijective _ hbij).symm ⁻¹' U)
          rw [hpre]; exact hcov.isLocalHomeomorph.isOpenMap U hU }
    exact hnotSC (eProj.symm.toHomotopyEquiv.simplyConnectedSpace (Y := X))
  exact ⟨injectivityRadius_pos hdim, hKX,
    hasUniformLocalIsometryRadius_half_injectivityRadius hdim hloc hKX, hex_γ⟩

/-- **Sharpness of the half-injectivity local metric isometry radius** on
`QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)` (injectivity radius `1 / 2`). -/
theorem not_hasUniformLocalIsometryRadius_addCircleMk_half :
    ¬ HasUniformLocalIsometryRadius (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) (1 / 2 : ℝ) := by
  rw [Metric.hasUniformLocalIsometryRadius_iff]; rintro ⟨_, hball⟩
  obtain ⟨_, hdist⟩ := hball (0 : ℝ)
  have heq := hdist (-3 / 8 : ℝ) (by rw [Metric.mem_ball, Real.dist_eq]; norm_num)
    (3 / 8 : ℝ) (by rw [Metric.mem_ball, Real.dist_eq]; norm_num)
  have hR : dist (-3 / 8 : ℝ) (3 / 8 : ℝ) = 3 / 4 := by rw [Real.dist_eq]; norm_num
  have hb_period : ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((-5 / 8 : ℝ) : AddCircle (1 : ℝ)) := by
    have h := congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) (by norm_num : (-5 / 8 : ℝ) + 1 = 3 / 8)
    rw [AddCircle.coe_add_period] at h; exact h.symm
  have huni := (Metric.hasUniformLocalIsometryRadius_iff.mp
    Metric.hasUniformLocalIsometryRadius_addCircleMk).2 (-1 / 2 : ℝ)
  have hAC : dist ((-3 / 8 : ℝ) : AddCircle (1 : ℝ)) ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) = 1 / 4 := by
    rw [hb_period, huni.2 (-3 / 8 : ℝ) (by rw [Metric.mem_ball, Real.dist_eq]; norm_num)
      (-5 / 8 : ℝ) (by rw [Metric.mem_ball, Real.dist_eq]; norm_num), Real.dist_eq]; norm_num
  linarith
end Witnesses
end Riemannian
end
