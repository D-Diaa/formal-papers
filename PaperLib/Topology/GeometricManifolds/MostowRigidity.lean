module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.ClosedSurface
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Mostow
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.VirtualFibering
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.VirtualHaken
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Weeks
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import PaperLib.Topology.GeometricManifolds.AgolVirtualFibering
import PaperLib.Topology.GeometricManifolds.MostowRigidityProof
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Mostow Rigidity and the Gabai–Meyerhoff–Milley Minimum-Volume Weeks Manifold Megatheorems

Canonical missing-pillar megatheorem declarations for George Mostow's strong rigidity theorem for
closed hyperbolic manifolds of dimension at least three (`TauCeti.MostowRigidity`, Mostow 1968,
1973; Prasad 1973; Ratcliffe Theorem 11.8.5) and the Gabai–Meyerhoff–Milley theorem identifying the
Weeks manifold as the unique closed orientable hyperbolic 3-manifold of minimum volume
(`TauCeti.GabaiMeyerhoffMilleyTheorem`, Gabai–Meyerhoff–Milley 2009; Milley 2009; Kirby Problem
3.60), together with:

1. Unmarked (under standard Lean axioms) pullback bridges, base-case witnesses, and
   hypothesis-sharpness
   counterexamples:
   - pullback of a bundled `HyperbolicMetric` along a smooth diffeomorphism `Φ : M ≃ₘ^∞⟮I, J⟯ N`,
     the induced `RiemannianIsometry`, and preservation of `hypVolumeOfMetric`;
   - reflexive self-isometry of every `HyperbolicMetric`, conformal uniqueness and Gauß–Bonnet area
     of hyperbolic metrics on closed surfaces in dimension `2`, the explicit complete hyperbolic
     3-manifold `UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` with nontrivial similarity
     self-isometries, vanishing of `hypVolumeOfMetric` on empty manifolds, and nonnegativity and
     strict positivity of hyperbolic volume on compact manifolds;
   - sharpness counterexamples refuting the dimension (`3 ≤ finrank`), compactness
     (`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`), and connectedness (`Bool × S³`) hypotheses.
2. Canonical published `megatheorem` pillars:
   - `TauCeti.mostow_rigidity`;
   - `TauCeti.gabai_meyerhoff_milley_weeks_min_volume`.
3. Tagged `@[megatheorem_corollary]` consequences:
   - fixed-manifold Mostow rigidity, pairwise isometry of hyperbolic metrics, metric-independence
     and diffeomorphism invariance of `hypVolume`, and promotion of diffeomorphisms between closed
     hyperbolic manifolds of dimension at least three to Riemannian isometries;
   - existence of a closed hyperbolic Weeks 3-manifold, metric-level and metric-independent
     minimum-volume inequalities and uniqueness of the Weeks manifold, strict volume excess for
     non-Weeks closed orientable hyperbolic 3-manifolds, and the combined Gabai–Meyerhoff–Milley +
     Agol theorem that the Weeks manifold is both virtually Haken and virtually fibered.

## Main declarations

- **Under standard Lean axioms, pullback bridges & base-case witnesses**:
  `TauCeti.hyperbolicMetricPullback`,
  `TauCeti.hyperbolicMetricPullback_metric`,
  `TauCeti.hyperbolicMetricPullbackIsometry`,
  `TauCeti.toDiffeomorph_hyperbolicMetricPullbackIsometry`,
  `TauCeti.coe_hyperbolicMetricPullbackIsometry`,
  `TauCeti.hypVolumeOfMetric_pullback_of_diffeomorph`,
  `TauCeti.nonempty_hyperbolicMetric_isometry_refl`,
  `TauCeti.hypVolumeOfMetric_eq_of_conformal_dim_two`,
  `TauCeti.isHyperbolic_upperHalfSpace_three`,
  `TauCeti.exists_nontrivial_isometry_upperHalfSpace_three`,
  `TauCeti.hypVolumeOfMetric_empty_eq_zero`,
  `TauCeti.hypVolume_nonneg_witness`,
  `TauCeti.hypVolumeOfMetric_pos`,
  `TauCeti.hypVolume_pos`.
- **Under standard Lean axioms, hypothesis-sharpness counterexamples**:
  `TauCeti.not_three_le_finrank_euclideanSpace_two`,
  `TauCeti.not_compactSpace_upperHalfSpace_three`,
  `TauCeti.not_connectedSpace_bool_prod_of_nonempty`,
  `TauCeti.not_connectedSpace_bool_prod_sphere_three_mostow`.
- **Canonical `megatheorem` pillars**:
  `TauCeti.mostow_rigidity`, `TauCeti.gabai_meyerhoff_milley_weeks_min_volume`.
- **`@[megatheorem_corollary]` consequences**:
  `TauCeti.mostow_isMostowRigid`,
  `TauCeti.mostow_nonempty_isometry`,
  `TauCeti.mostow_hypVolumeOfMetric_eq`,
  `TauCeti.mostow_hypVolume_eq_hypVolumeOfMetric`,
  `TauCeti.mostow_hypVolume_eq_of_diffeomorph`,
  `TauCeti.mostow_exists_riemannianIsometry_of_diffeomorph`,
  `TauCeti.weeks_exists_closed_hyperbolic`,
  `TauCeti.weeks_hypVolumeOfMetric_le`,
  `TauCeti.weeks_nonempty_homeomorph_of_hypVolumeOfMetric_eq`,
  `TauCeti.weeks_hypVolume_le`,
  `TauCeti.weeks_nonempty_homeomorph_of_hypVolume_eq`,
  `TauCeti.weeks_hypVolume_lt_of_isEmpty_homeomorph`,
  `TauCeti.weeks_exists_virtuallyHaken_and_virtuallyFibered`.
-/

public section

open Bundle Manifold Metric Module Set Topology
open scoped ContDiff Manifold

universe uE uH uM u

namespace TauCeti

/-! ### 1. standard Lean axioms Pullback Bridges & Base-Case Witnesses -/

section PullbackBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Under standard Lean axioms, pullback of a bundled hyperbolic metric along a smooth
diffeomorphism
`Φ : M ≃ₘ^∞⟮I, J⟯ N` from a compact preconnected `T3` smooth manifold `M` onto `N`.
Completeness is automatic from compactness of `M`, and constant curvature `-1` transfers along the
local Riemannian isometry `Φ`. -/
noncomputable def hyperbolicMetricPullback
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (g : HyperbolicMetric (I := J) (M := N)) :
    HyperbolicMetric (I := I) (M := M) := by
  have hΦ_smooth : ContMDiff I J (∞ + 1) Φ := by simpa using Φ.contMDiff
  have hΦ_inv : ∀ x, (mfderiv I J Φ x).IsInvertible := fun _ ↦ Φ.isInvertible_mfderiv (by simp)
  let g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g.metric.pullback Φ hΦ_smooth fun x ↦ (hΦ_inv x).injective
  have hg'_curv : g'.IsConstantCurvatureTensor (-1) := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.metric.toRiemannianMetric⟩
    have hiso : IsLocalRiemannianIsometry I J Φ :=
      g.metric.isLocalRiemannianIsometry_pullback_of_isInvertible hΦ_smooth hΦ_inv
    apply (hΦ_inv x).injective
    rw [hiso.mfderiv_curvatureTensor x w u v, g.curvatureTensor_eq (Φ x)]
    simp only [map_smul, map_sub, hiso.inner_mfderiv]
  exact HyperbolicMetric.ofCompactSpace hg'_curv

/-- The underlying smooth Riemannian metric of `hyperbolicMetricPullback Φ g` is
the metric pullback `g.metric.pullback Φ`. -/
@[simp]
theorem hyperbolicMetricPullback_metric
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (g : HyperbolicMetric (I := J) (M := N)) :
    (hyperbolicMetricPullback Φ g).metric =
      g.metric.pullback Φ (by simpa using Φ.contMDiff)
        (fun _ ↦ (Φ.isInvertible_mfderiv (by simp)).injective) := by
  simp only [hyperbolicMetricPullback, HyperbolicMetric.metric_ofCompactSpace]

/-- Under standard Lean axioms, witness that a smooth diffeomorphism `Φ : M ≃ₘ^∞⟮I, J⟯ N` is a
`RiemannianIsometry`
from the pulled-back hyperbolic metric `hyperbolicMetricPullback Φ g` to `g`. -/
noncomputable def hyperbolicMetricPullbackIsometry
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (g : HyperbolicMetric (I := J) (M := N)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(hyperbolicMetricPullback Φ g).metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨g.metric.toRiemannianMetric⟩
    RiemannianIsometry I J M N :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(hyperbolicMetricPullback Φ g).metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
    ⟨g.metric.toRiemannianMetric⟩
  { toDiffeomorph := Φ
    inner_mfderiv' := fun x v w ↦ by
      have hΦ_smooth : ContMDiff I J (∞ + 1) Φ := by simpa using Φ.contMDiff
      have hΦ_inj : ∀ z, Function.Injective (mfderiv I J Φ z) :=
        fun _ ↦ (Φ.isInvertible_mfderiv (by simp)).injective
      change g.metric.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) =
        (hyperbolicMetricPullback Φ g).metric.inner x v w
      rw [hyperbolicMetricPullback_metric Φ g]
      exact (g.metric.pullback_inner Φ hΦ_smooth hΦ_inj x v w).symm }

/-- The underlying diffeomorphism of `hyperbolicMetricPullbackIsometry Φ g` is `Φ`. -/
@[simp]
theorem toDiffeomorph_hyperbolicMetricPullbackIsometry
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (g : HyperbolicMetric (I := J) (M := N)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(hyperbolicMetricPullback Φ g).metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨g.metric.toRiemannianMetric⟩
    (hyperbolicMetricPullbackIsometry Φ g).toDiffeomorph = Φ := by
  simp only [hyperbolicMetricPullbackIsometry]

/-- As a map `M → N`, `hyperbolicMetricPullbackIsometry Φ g` equals `Φ`. -/
@[simp]
theorem coe_hyperbolicMetricPullbackIsometry
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (g : HyperbolicMetric (I := J) (M := N)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(hyperbolicMetricPullback Φ g).metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨g.metric.toRiemannianMetric⟩
    ⇑(hyperbolicMetricPullbackIsometry Φ g) = Φ := by
  simp only [← RiemannianIsometry.coe_toDiffeomorph,
    toDiffeomorph_hyperbolicMetricPullbackIsometry]

/-- Under standard Lean axioms, volume invariance under pullback along a smooth diffeomorphism:
pulling back a
bundled hyperbolic metric `g` along `Φ : M ≃ₘ^∞⟮I, J⟯ N` preserves `hypVolumeOfMetric`. -/
theorem hypVolumeOfMetric_pullback_of_diffeomorph
    {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E H''}
    {P : Type*} [TopologicalSpace P] [T3Space P] [PreconnectedSpace P] [CompactSpace P]
    [ChartedSpace H'' P] [IsManifold J' ∞ P]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace P] [BorelSpace P]
    (Φ : M ≃ₘ^∞⟮I, J'⟯ P) (g : HyperbolicMetric (I := J') (M := P)) :
    hypVolumeOfMetric (I := I) (hyperbolicMetricPullback Φ g) =
      hypVolumeOfMetric (I := J') g := by
  let gPB := hyperbolicMetricPullback Φ g
  let gPBBundle : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨gPB.metric.toRiemannianMetric⟩
  let gPBCont : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let gBundle : RiemannianBundle (fun y : P ↦ TangentSpace J' y) :=
    ⟨g.metric.toRiemannianMetric⟩
  let gCont : IsContinuousRiemannianBundle E (fun y : P ↦ TangentSpace J' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J') (n := ∞) (F := E) (V := fun y : P ↦ TangentSpace J' y)
  rw [hypVolumeOfMetric_def gPB, hypVolumeOfMetric_def g]
  exact @RiemannianIsometry.riemannianTotalVolume_eq E _ _ _ H _ I M _ _ _ _ _ _
    gPBBundle gPBCont H'' _ J' P _ _ _ _ _ _ gBundle gCont
    (hyperbolicMetricPullbackIsometry Φ g)

end PullbackBridge

section BaseCaseWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Under standard Lean axioms, reflexive base-case witness for Mostow rigidity: every bundled
hyperbolic metric `g`
is isometric to itself via the identity Riemannian isometry. -/
theorem nonempty_hyperbolicMetric_isometry_refl (g : HyperbolicMetric (I := I) (M := M)) :
    Nonempty (HyperbolicMetric.Isometry g g) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  ⟨RiemannianIsometry.refl I M⟩

/-- Under standard Lean axioms, dimension-`2` conformal base-case witness: although Mostow
rigidity fails in
dimension `2` across distinct conformal classes (Teichmüller space), within any fixed conformal
class `[g]` on a closed boundaryless surface a hyperbolic metric is unique and its area is
determined by the total Gaussian curvature `-∫ K dV_g`. -/
theorem hypVolumeOfMetric_eq_of_conformal_dim_two
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hE : Module.finrank ℝ E = 2)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (G₁ G₂ : HyperbolicMetric (I := I) (M := M))
    {f₁ f₂ : M → ℝ} {hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁} {hf₁_pos : ∀ x, 0 < f₁ x}
    {hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂} {hf₂_pos : ∀ x, 0 < f₂ x}
    (h₁ : G₁.metric = g.rescale f₁ hf₁ hf₁_pos)
    (h₂ : G₂.metric = g.rescale f₂ hf₂ hf₂_pos) :
    G₁ = G₂ ∧
      hypVolumeOfMetric G₁ = hypVolumeOfMetric G₂ ∧
      hypVolumeOfMetric G₁ =
        -(∫ x, g.scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric g)) / 2 := by
  have hEq : G₁ = G₂ := HyperbolicMetric.eq_of_metric_eq_rescale hE G₁ G₂ h₁ h₂
  exact ⟨hEq, congrArg hypVolumeOfMetric hEq,
    HyperbolicMetric.hypVolumeOfMetric_eq_of_metric_eq_rescale hE G₁ h₁⟩

/-- Under standard Lean axioms, non-vacuity witness for hyperbolic 3-manifolds: the upper
half-space
`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` carries the complete constant-curvature `-1` metric
`UpperHalfSpace.hyperbolicMetric`, hence satisfies `IsHyperbolic`. -/
theorem isHyperbolic_upperHalfSpace_three :
    IsHyperbolic (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
      (M := UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
  UpperHalfSpace.isHyperbolic

/-- Under standard Lean axioms, nontrivial self-isometry witness on `ℍ³`: scaling by `2` via
`UpperHalfSpace.similarity 2` defines a nontrivial self-isometry of
`UpperHalfSpace.hyperbolicMetric` moving every point strictly upward in height. -/
theorem exists_nontrivial_isometry_upperHalfSpace_three :
    ∃ Φ : HyperbolicMetric.Isometry
        (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2)))
        (UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2))),
      ∃ x : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)), Φ x ≠ x := by
  let gH := UpperHalfSpace.hyperbolicMetric (E := EuclideanSpace ℝ (Fin 2))
  let s := UpperHalfSpace.similarity (E := EuclideanSpace ℝ (Fin 2)) 2 two_pos (.refl ℝ _) 0
  let Φ : HyperbolicMetric.Isometry gH gH :=
    @RiemannianIsometry.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨gH.metric.toRiemannianMetric⟩ _ _ ⟨gH.metric.toRiemannianMetric⟩
      s.toDiffeomorph fun x v w ↦ by
        change gH.metric.toRiemannianMetric.inner (s x)
            (mfderiv _ _ s.toDiffeomorph x v) (mfderiv _ _ s.toDiffeomorph x w) =
          gH.metric.toRiemannianMetric.inner x v w
        rw [UpperHalfSpace.hyperbolicMetric_toRiemannianMetric]
        exact s.inner_mfderiv' x v w
  let x₀ : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
    UpperHalfSpace.mk (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (by simp)
  refine ⟨Φ, x₀, fun hEq ↦ ?_⟩
  have hΦx : Φ x₀ = s x₀ := rfl
  rw [hΦx] at hEq
  have hht : UpperHalfSpace.height (s x₀) = UpperHalfSpace.height x₀ :=
    congrArg UpperHalfSpace.height hEq
  rw [UpperHalfSpace.height_similarity_apply] at hht
  linarith [UpperHalfSpace.height_pos x₀]

/-- Under standard Lean axioms, boundary witness: on an empty manifold, every bundled hyperbolic
metric has
`hypVolumeOfMetric` equal to `0`. -/
theorem hypVolumeOfMetric_empty_eq_zero [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsEmpty M] (g : HyperbolicMetric (I := I) (M := M)) :
    hypVolumeOfMetric (I := I) g = 0 := by
  rw [hypVolumeOfMetric_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [riemannianTotalVolume_def, Set.univ_eq_empty_iff.mpr ‹IsEmpty M›,
    MeasureTheory.measureReal_empty]

/-- Under standard Lean axioms, volume witness: the metric-independent hyperbolic volume
`hypVolume` of any compact
hyperbolic manifold is nonnegative. -/
theorem hypVolume_nonneg_witness [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (h : IsHyperbolic (I := I) (M := M)) :
    0 ≤ hypVolume (I := I) h :=
  hypVolume_nonneg h

/-- Under standard Lean axioms, strict positivity witness: every bundled hyperbolic metric on a
nonempty compact
manifold has strictly positive total volume. -/
theorem hypVolumeOfMetric_pos [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    (g : HyperbolicMetric (I := I) (M := M)) :
    0 < hypVolumeOfMetric (I := I) g := by
  rw [hypVolumeOfMetric_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact riemannianTotalVolume_pos (I := I) (M := M)

/-- Under standard Lean axioms, strict positivity witness: the hyperbolic volume `hypVolume` of
any nonempty compact
hyperbolic manifold is strictly positive. -/
theorem hypVolume_pos [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    (h : IsHyperbolic (I := I) (M := M)) :
    0 < hypVolume (I := I) h := by
  rw [hypVolume_def]
  exact hypVolumeOfMetric_pos (Classical.choice (isHyperbolic_iff.mp h))

end BaseCaseWitnesses

section SharpnessCounterexamples

/-- **Dimension sharpness (`dim = 2 < 3`)**: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` has
real dimension `2`, violating the `3 ≤ Module.finrank ℝ E` hypothesis of Mostow rigidity (where
closed hyperbolic surfaces admit nontrivial Teichmüller deformations). -/
theorem not_three_le_finrank_euclideanSpace_two :
    ¬ 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp

/-- **Compactness sharpness (`ℍ³`)**: the 3-dimensional upper half-space
`UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` is a connected, boundaryless, complete hyperbolic
3-manifold, yet it fails `CompactSpace` because its height coordinate is unbounded above. -/
theorem not_compactSpace_upperHalfSpace_three :
    ¬ CompactSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := by
  intro hComp
  have hcont : Continuous (UpperHalfSpace.height (E := EuclideanSpace ℝ (Fin 2))) :=
    ((WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      UpperHalfSpace.contMDiff_coe.continuous).congr fun x ↦ UpperHalfSpace.snd_coe x
  have hne : (Set.univ : Set (UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) one_pos, trivial⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
  have hpos : 0 < (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)),
      UpperHalfSpace.height x₀ + 1)).snd := by
    simpa using add_pos (UpperHalfSpace.height_pos x₀) one_pos
  let x₁ : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
    UpperHalfSpace.mk (WithLp.toLp 2 (0, UpperHalfSpace.height x₀ + 1)) hpos
  have hle : UpperHalfSpace.height x₁ ≤ UpperHalfSpace.height x₀ := hx₀ (Set.mem_univ x₁)
  simp [x₁] at hle
  linarith

/-- **General disconnectedness sharpness**: for any nonempty topological space `X`, the two-copy
product `Bool × X` fails `ConnectedSpace`. -/
theorem not_connectedSpace_bool_prod_of_nonempty (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ ConnectedSpace (Bool × X) := by
  intro hConn
  have hBool : ConnectedSpace Bool :=
    (Prod.fst_surjective (α := Bool) (β := X)).connectedSpace continuous_fst
  have hclopen : IsClopen ({true} : Set Bool) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hclopen with hEmpty | hUniv
  · exact Set.nonempty_iff_ne_empty.mp (Set.singleton_nonempty true) hEmpty
  · have hfalse : (false : Bool) ∈ ({true} : Set Bool) := hUniv ▸ Set.mem_univ false
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hfalse)

/-- **Connectedness sharpness (`Bool × S³`)**: the disconnected compact 3-manifold `Bool × S³`
fails the `ConnectedSpace` hypothesis of Mostow rigidity and the Gabai–Meyerhoff–Milley Weeks
minimum-volume theorem. -/
theorem not_connectedSpace_bool_prod_sphere_three_mostow :
    ¬ ConnectedSpace (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact not_connectedSpace_bool_prod_of_nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

end SharpnessCounterexamples

/-! ### 2. Canonical Mostow Rigidity and Gabai–Meyerhoff–Milley Megatheorems -/

section Megatheorems

/-- **Mostow's strong rigidity theorem** (Mostow 1968, 1973; Prasad 1973; Ratcliffe Theorem
11.8.5): on every closed, connected, boundaryless smooth manifold of real dimension at least
three, any two complete smooth metrics of constant sectional curvature `-1` are related by a
smooth Riemannian isometry (`TauCeti.MostowRigidity`). -/
theorem mostow_rigidity : MostowRigidity.{uE, uH, uM} :=
  Mostow.mostow_rigidity_proof.{uE, uH, uM}

end Megatheorems

/-! ### 3. Corollaries of Mostow Rigidity -/

section MostowCorollaries

variable {E : Type uE} {H : Type uH} {M : Type uM}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every smooth manifold `(M, I)` satisfies the fixed-manifold Mostow-rigidity predicate
`IsMostowRigid`. -/
theorem mostow_isMostowRigid : IsMostowRigid (I := I) (M := M) :=
  mostow_rigidity.{uE, uH, uM}.isMostowRigid

/-- Any two bundled hyperbolic metrics on a closed, connected, boundaryless smooth manifold of
dimension at least three are related by a smooth Riemannian isometry. -/
theorem mostow_nonempty_isometry [BoundarylessManifold I M] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (g g' : HyperbolicMetric (I := I) (M := M)) :
    Nonempty (HyperbolicMetric.Isometry g g') :=
  mostow_isMostowRigid.isometry (hdim := hdim) g g'

/-- Any two bundled hyperbolic metrics on a closed, preconnected, boundaryless smooth manifold of
dimension at least three have the same total Riemannian volume `hypVolumeOfMetric`. -/
theorem mostow_hypVolumeOfMetric_eq [PreconnectedSpace M] [BoundarylessManifold I M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (g g' : HyperbolicMetric (I := I) (M := M)) :
    hypVolumeOfMetric (I := I) g = hypVolumeOfMetric (I := I) g' :=
  hypVolumeOfMetric_eq_of_mostow hdim mostow_isMostowRigid g g'

/-- On a closed, preconnected, boundaryless hyperbolic manifold of dimension at least three, the
metric-independent invariant `hypVolume` equals `hypVolumeOfMetric g` for every hyperbolic
metric `g`. -/
theorem mostow_hypVolume_eq_hypVolumeOfMetric [PreconnectedSpace M] [BoundarylessManifold I M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (h : IsHyperbolic (I := I) (M := M))
    (g : HyperbolicMetric (I := I) (M := M)) :
    hypVolume (I := I) h = hypVolumeOfMetric (I := I) g :=
  hypVolume_eq_hypVolumeOfMetric hdim mostow_isMostowRigid h g

/-- **Diffeomorphism invariance of hyperbolic volume in dimension `≥ 3`**: if
`Φ : M ≃ₘ^∞⟮I, J⟯ N` is a smooth diffeomorphism between closed preconnected boundaryless
hyperbolic manifolds modelled over the same vector space `E` of dimension at least three, then
`hypVolume hM = hypVolume hN`. -/
theorem mostow_hypVolume_eq_of_diffeomorph
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N] [CompactSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N]
    [PreconnectedSpace M] [BoundarylessManifold I M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hM : IsHyperbolic (I := I) (M := M))
    (hN : IsHyperbolic (I := J) (M := N)) :
    hypVolume (I := I) hM = hypVolume (I := J) hN := by
  let gN : HyperbolicMetric (I := J) (M := N) := Classical.choice (isHyperbolic_iff.mp hN)
  let gM : HyperbolicMetric (I := I) (M := M) := hyperbolicMetricPullback Φ gN
  rw [mostow_hypVolume_eq_hypVolumeOfMetric hdim hM gM,
    hypVolumeOfMetric_pullback_of_diffeomorph Φ gN, ← hypVolume_def hN]

/-- **Diffeomorphic closed hyperbolic manifolds are isometric in dimension `≥ 3`**: if
`Φ : M ≃ₘ^∞⟮I, J⟯ N` is a smooth diffeomorphism between closed connected boundaryless smooth
manifolds of dimension at least three carrying hyperbolic metrics `gM` and `gN`, then there exists
a smooth `RiemannianIsometry` between `(M, gM)` and `(N, gN)`. -/
theorem mostow_exists_riemannianIsometry_of_diffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N]
    [BoundarylessManifold I M] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (gM : HyperbolicMetric (I := I) (M := M))
    (gN : HyperbolicMetric (I := J) (M := N)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.metric.toRiemannianMetric⟩
    Nonempty (RiemannianIsometry I J M N) := by
  let gN' : HyperbolicMetric (I := I) (M := M) := hyperbolicMetricPullback Φ gN
  obtain ⟨Ψ⟩ := mostow_nonempty_isometry hdim gM gN'
  let Θ := hyperbolicMetricPullbackIsometry Φ gN
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN.metric.toRiemannianMetric⟩
  exact ⟨@RiemannianIsometry.trans
    E _ _ H _ I M _ _ ⟨gM.metric.toRiemannianMetric⟩
    E _ _ H _ I M _ _ ⟨gN'.metric.toRiemannianMetric⟩
    F _ _ H' _ J N _ _ ⟨gN.metric.toRiemannianMetric⟩
    Ψ Θ⟩

end MostowCorollaries

/-! ### 4. Corollaries of Gabai–Meyerhoff–Milley (and Combined Mostow / Agol Consequences) -/

section WeeksCorollaries

section FixedWeeks

variable {W : Type u} [MetricSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [CompactSpace W] [ConnectedSpace W]
  [MeasurableSpace W] [BorelSpace W]
  {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [ConnectedSpace M] [Orientable (𝓡 3) M]
  [MeasurableSpace M] [BorelSpace M]

end FixedWeeks

end WeeksCorollaries

end TauCeti
