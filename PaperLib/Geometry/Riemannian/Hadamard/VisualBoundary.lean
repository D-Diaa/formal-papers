/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.UnitTangent
public import PaperLib.Geometry.Riemannian.Hadamard.HyperbolicTrig

import Mathlib.Topology.CompactOpen
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Visual Boundary and Cone Compactification on Hadamard Manifolds

Asymptotic equivalence of unit-speed geodesic rays, the basepoint-free visual boundary
`Riemannian.VisualBoundary`, unique rays from arbitrary basepoints (`Riemannian.visualRayDir`,
`Riemannian.visualRay`), sphere and cone topologies (`Riemannian.visualSphereHomeomorph`,
`Riemannian.coneParam`, `Riemannian.coneTransitionHomeomorph`), and isometry equivariance
(`Riemannian.RiemannianIsometry.visualBoundaryHomeomorph`) under standard Lean axioms.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set
open PaperLib.Geometry.Riemannian TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Asymptotic Geodesic Rays and `VisualBoundary` -/

section RaysDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (X : Type*) [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]

/-- Two unit tangent vectors define **asymptotic geodesic rays** when the forward distance
between their maximal geodesics is bounded above on `[0, ∞)`. -/
def RaysAsymptotic (v w : UnitTangentBundle I X) : Prop :=
  BddAbove ((fun t : ℝ ↦
    dist (maximalGeodesic I X v.1.proj v.1.2 t) (maximalGeodesic I X w.1.proj w.1.2 t)) '' Ici 0)

/-- Definitional formula for `RaysAsymptotic`. -/
theorem raysAsymptotic_def (v w : UnitTangentBundle I X) :
    RaysAsymptotic I X v w = BddAbove ((fun t : ℝ ↦
      dist (maximalGeodesic I X v.1.proj v.1.2 t)
        (maximalGeodesic I X w.1.proj w.1.2 t)) '' Ici 0) := by rfl

/-- Forward asymptoticity is an equivalence relation on `UnitTangentBundle I X`. -/
theorem raysAsymptotic_equivalence : Equivalence (RaysAsymptotic I X) where
  refl v := ⟨0, by rintro _ ⟨t, _, rfl⟩; simp⟩
  symm := fun ⟨C, hC⟩ ↦ ⟨C, by
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [dist_comm]; exact hC ⟨t, ht, rfl⟩⟩
  trans := fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ ⟨C₁ + C₂, by
    rintro _ ⟨t, ht, rfl⟩
    exact (dist_triangle _ _ _).trans (add_le_add (hC₁ ⟨t, ht, rfl⟩) (hC₂ ⟨t, ht, rfl⟩))⟩

/-- The setoid of forward-asymptotic unit tangent vectors on `(X, g)`. -/
def raysAsymptoticSetoid : Setoid (UnitTangentBundle I X) where
  r := RaysAsymptotic I X
  iseqv := raysAsymptotic_equivalence I X

/-- The **visual (ideal) boundary** `∂X` of `(X, g)` as the quotient of unit-speed geodesic rays
by forward asymptoticity. -/
@[ext]
structure VisualBoundary : Type _ where
  /-- Construct a boundary point from a quotient class of asymptotic rays. -/
  ofQuotient ::
  /-- Underlying quotient class of forward-asymptotic rays. -/
  toQuotient : Quotient (raysAsymptoticSetoid I X)

/-- Quotient topology on `VisualBoundary I X`, induced from `Quotient (raysAsymptoticSetoid I X)`.
-/
instance instTopologicalSpaceVisualBoundary : TopologicalSpace (VisualBoundary I X) :=
  TopologicalSpace.induced VisualBoundary.toQuotient instTopologicalSpaceQuotient

/-- The **future ideal endpoint** `v⁺ ∈ ∂X` of a unit tangent vector `v`. -/
def futureEndpoint (v : UnitTangentBundle I X) : VisualBoundary I X :=
  ⟨Quotient.mk (raysAsymptoticSetoid I X) v⟩

/-- Definitional formula for `futureEndpoint`. -/
theorem futureEndpoint_def (v : UnitTangentBundle I X) :
    futureEndpoint I X v = ⟨Quotient.mk (raysAsymptoticSetoid I X) v⟩ := by rfl

/-- The **past ideal endpoint** `v⁻ ∈ ∂X` of a unit tangent vector `v`. -/
def pastEndpoint (v : UnitTangentBundle I X) : VisualBoundary I X :=
  futureEndpoint I X (flipUnitTangent I X v)

/-- Definitional formula for `pastEndpoint`. -/
theorem pastEndpoint_def (v : UnitTangentBundle I X) :
    pastEndpoint I X v = futureEndpoint I X (flipUnitTangent I X v) := by rfl

/-- Off-diagonal pairs `(ξ, η) ∈ ∂X × ∂X` with `ξ ≠ η`. -/
abbrev VisualBoundaryDiagCompl : Type _ :=
  {p : VisualBoundary I X × VisualBoundary I X // p.1 ≠ p.2}

/-- Homeomorphism between `VisualBoundary I X` and `Quotient (raysAsymptoticSetoid I X)`. -/
def visualBoundaryQuotientHomeomorph :
    VisualBoundary I X ≃ₜ Quotient (raysAsymptoticSetoid I X) where
  toFun := VisualBoundary.toQuotient; invFun := VisualBoundary.ofQuotient
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem visualBoundaryQuotientHomeomorph_apply (ξ : VisualBoundary I X) :
    visualBoundaryQuotientHomeomorph I X ξ = ξ.toQuotient := by rfl

@[simp]
theorem visualBoundaryQuotientHomeomorph_symm_apply (q : Quotient (raysAsymptoticSetoid I X)) :
    (visualBoundaryQuotientHomeomorph I X).symm q = ⟨q⟩ := by rfl

/-- The future-endpoint projection `UnitTangentBundle I X → VisualBoundary I X` is a quotient map.
-/
theorem isQuotientMap_futureEndpoint : Topology.IsQuotientMap (futureEndpoint I X) := by
  let _ := raysAsymptoticSetoid I X
  exact (visualBoundaryQuotientHomeomorph I X).symm.isQuotientMap.comp isQuotientMap_quotient_mk'

/-- Continuity of `futureEndpoint I X`. -/
theorem continuous_futureEndpoint : Continuous (futureEndpoint I X) :=
  (isQuotientMap_futureEndpoint I X).continuous

/-- Continuity of `pastEndpoint I X`. -/
theorem continuous_pastEndpoint : Continuous (pastEndpoint I X) :=
  (continuous_futureEndpoint I X).comp continuous_flipUnitTangent

@[simp]
theorem futureEndpoint_flipUnitTangent (v : UnitTangentBundle I X) :
    futureEndpoint I X (flipUnitTangent I X v) = pastEndpoint I X v := by rfl

@[simp]
theorem pastEndpoint_flipUnitTangent (v : UnitTangentBundle I X) :
    pastEndpoint I X (flipUnitTangent I X v) = futureEndpoint I X v := by
  rw [pastEndpoint_def, flipUnitTangent_flipUnitTangent]

variable {I X}

@[simp]
theorem futureEndpoint_eq_iff {v w : UnitTangentBundle I X} :
    futureEndpoint I X v = futureEndpoint I X w ↔ RaysAsymptotic I X v w := by
  rw [futureEndpoint_def, futureEndpoint_def, VisualBoundary.ext_iff]; exact Quotient.eq

/-- Induction principle for `VisualBoundary I X` via `futureEndpoint`. -/
@[elab_as_elim]
theorem VisualBoundary.ind {motive : VisualBoundary I X → Prop}
    (h : ∀ v : UnitTangentBundle I X, motive (futureEndpoint I X v)) :
    ∀ ξ : VisualBoundary I X, motive ξ
  | ⟨q⟩ => Quotient.inductionOn q h

end RaysDef

section RaysFlow

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

@[simp]
theorem futureEndpoint_unitGeodesicFlow (t : ℝ) (v : UnitTangentBundle I X) :
    futureEndpoint I X (unitGeodesicFlow I X t v) = futureEndpoint I X v := by
  rw [futureEndpoint_eq_iff]
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) v.1.proj v.1.2
  have hv1 : (unitGeodesicFlow I X t v).1 = TotalSpace.mk' E
      (maximalGeodesic I X v.1.proj v.1.2 t)
      (curveVelocity I (maximalGeodesic I X v.1.proj v.1.2) t) := by
    rw [unitGeodesicFlow_val, completeGeodesicFlow_eq_mk_curveVelocity (hI ▸ mem_univ t)]
  have hmk : ∀ z : TangentBundle I X, z = (unitGeodesicFlow I X t v).1 → ∀ s,
      maximalGeodesic I X z.proj z.2 s = maximalGeodesic I X
        (unitGeodesicFlow I X t v).1.proj (unitGeodesicFlow I X t v).1.2 s := by
    rintro z rfl s; rfl
  refine ⟨|t|, ?_⟩; rintro _ ⟨s, _, rfl⟩; dsimp only
  have hadd := maximalGeodesic_add (I := I) (M := X) (p := v.1.proj) (v := v.1.2)
    (hI ▸ mem_univ t) (hI ▸ mem_univ (t + s))
  rw [hI, curveVelocityWithin_univ] at hadd; rw [← hmk _ hv1.symm s, ← hadd]
  have hdist := (lipschitzOnWith_maximalGeodesic (I := I) (M := X) (p := v.1.proj)
    (v := v.1.2)).dist_le_mul (t + s) (hI ▸ mem_univ _) s (hI ▸ mem_univ _)
  have hvn : ‖v.1.2‖₊ = 1 := NNReal.coe_injective ((mem_unitTangentSet_iff I X).mp v.2)
  simpa only [hvn, NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_right] using hdist

@[simp]
theorem pastEndpoint_unitGeodesicFlow (t : ℝ) (v : UnitTangentBundle I X) :
    pastEndpoint I X (unitGeodesicFlow I X t v) = pastEndpoint I X v := by
  rw [pastEndpoint_def, ← unitGeodesicFlow_flip
    (isGeodesicallyCompleteAt_of_completeSpace (I := I)),
    futureEndpoint_unitGeodesicFlow, pastEndpoint_def]

private theorem continuous_maximalGeodesic_tangent (t : ℝ) :
    Continuous (fun z : TangentBundle I X ↦ maximalGeodesic I X z.proj z.2 t) :=
  ((FiberBundle.continuous_proj E (TangentSpace I)).comp
    ((continuous_completeGeodesicFlow (isGeodesicallyCompleteAt_of_completeSpace (I := I))).comp
      ((continuous_const (y := t)).prodMk continuous_id))).congr fun z ↦
    completeGeodesicFlow_proj t z

private theorem raysAsymptotic_of_clusterPt_dist_le
    {wT : ℝ → TangentBundle I X} {z₀ : TangentBundle I X}
    (hz₀_norm : ‖z₀.2‖ = 1) (hcl : ClusterPt z₀ (map wT atTop))
    {w : UnitTangentBundle I X} {C : ℝ}
    (hbd : ∀ᶠ T in atTop, ∀ t ∈ Icc (0 : ℝ) (T - C),
      dist (maximalGeodesic I X (wT T).proj (wT T).2 t)
        (maximalGeodesic I X w.1.proj w.1.2 t) ≤ C) :
    RaysAsymptotic I X ⟨z₀, (mem_unitTangentSet_iff I X).mpr hz₀_norm⟩ w := by
  refine ⟨C, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only; by_contra hgt; push Not at hgt
  have hcont : Continuous (fun z : TangentBundle I X ↦
      dist (maximalGeodesic I X z.proj z.2 t) (maximalGeodesic I X w.1.proj w.1.2 t)) :=
    (continuous_maximalGeodesic_tangent (I := I) (X := X) t).dist continuous_const
  have hfreq := frequently_map.mp (clusterPt_iff_frequently.mp hcl _
    (hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)))
  obtain ⟨T, hT1, hT2, _⟩ :=
    (hfreq.and_eventually (hbd.and (eventually_atTop.mpr ⟨t + C, fun _ h ↦ h⟩))).exists
  exact absurd (hT2 t ⟨ht, by linarith⟩) (not_le_of_gt hT1)

end RaysFlow

section RaysHadamard

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [SimplyConnectedSpace X]
  [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

/-- On a Hadamard manifold, two unit tangent vectors are asymptotic if and only if the distance
between their maximal geodesics at every `t ≥ 0` is at most the distance between their
basepoints. -/
theorem raysAsymptotic_iff_le_dist_proj (hK : HasNonposSectionalCurvature I X)
    {v w : UnitTangentBundle I X} :
    RaysAsymptotic I X v w ↔ ∀ t : ℝ, 0 ≤ t →
      dist (maximalGeodesic I X v.1.proj v.1.2 t) (maximalGeodesic I X w.1.proj w.1.2 t) ≤
        dist v.1.proj w.1.proj :=
  ⟨fun h _ ht ↦ by
    simpa only [maximalGeodesic_zero] using
      PaperLib.ConvexOn.antitone_of_bddAbove_Ici
        (convexOn_dist_maximalGeodesic hK v.1.proj w.1.proj v.1.2 w.1.2) h ht,
   fun h ↦ ⟨dist v.1.proj w.1.proj, by rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩⟩

/-- On a Hadamard manifold, the past and future endpoints of every unit tangent vector are
distinct. -/
theorem pastEndpoint_ne_futureEndpoint (hK : HasNonposSectionalCurvature I X)
    (v : UnitTangentBundle I X) : pastEndpoint I X v ≠ futureEndpoint I X v := by
  intro heq
  rw [pastEndpoint_def, futureEndpoint_eq_iff, raysAsymptotic_iff_le_dist_proj hK] at heq
  have h1 := heq 1 zero_le_one
  rw [flipUnitTangent_val, dist_self, maximalGeodesic_neg, Function.comp_apply,
    isIsometricLine_maximalGeodesic_of_unit hK ((mem_unitTangentSet_iff I X).mp v.2)] at h1
  norm_num at h1

/-! ### 2. Unique Rays, Sphere Topology, Cone Compactification, and Isometry Equivariance -/

private theorem eq_of_raysAsymptotic_proj_eq (hK : HasNonposSectionalCurvature I X)
    {v w : UnitTangentBundle I X} (hproj : v.1.proj = w.1.proj)
    (hasym : RaysAsymptotic I X v w) : v = w := by
  have hdist1 : maximalGeodesic I X v.1.proj v.1.2 1 = maximalGeodesic I X w.1.proj w.1.2 1 :=
    dist_le_zero.mp (((raysAsymptotic_iff_le_dist_proj hK).mp hasym 1 zero_le_one).trans_eq
      (by rw [hproj, dist_self]))
  have hmk : ∀ q : X, q = v.1.proj → ∀ u : TangentSpace I q, maximalGeodesic I X q u 1 =
      riemannianExp I X v.1.proj (tangentSpaceCast I q v.1.proj u) := by
    rintro q rfl u
    rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u), ← riemannianExp_smul, one_smul]
  have hvec : v.1.2 = tangentSpaceCast I w.1.proj v.1.proj w.1.2 :=
    injective_riemannianExp_of_hasNonposSectionalCurvature hK v.1.proj
      (by conv_lhs => rw [← one_smul ℝ v.1.2, riemannianExp_smul]; rw [hdist1, hmk _ hproj.symm])
  exact Subtype.ext (TotalSpace.ext hproj
    ((heq_of_eq hvec).trans (TauCeti.heq_tangentSpaceCast hproj.symm w.1.2)))

private theorem dist_maximalGeodesic_le_of_endpoints (hK : HasNonposSectionalCurvature I X)
    {q₁ q₂ : X} (u₁ : TangentSpace I q₁) (u₂ : TangentSpace I q₂)
    {B C t : ℝ} (hB : 0 < B) (ht : t ∈ Icc 0 B) (h0 : dist q₁ q₂ ≤ C)
    (hB_le : dist (maximalGeodesic I X q₁ u₁ B) (maximalGeodesic I X q₂ u₂ B) ≤ C) :
    dist (maximalGeodesic I X q₁ u₁ t) (maximalGeodesic I X q₂ u₂ t) ≤ C := by
  have htB := (div_le_one hB).mpr ht.2
  have hmem : t = (1 - t / B) * 0 + (t / B) * B := by field_simp [hB.ne']; ring
  have hcv := (convexOn_dist_maximalGeodesic hK q₁ q₂ u₁ u₂).2 (mem_univ 0) (mem_univ B)
    (sub_nonneg.mpr htB) (div_nonneg ht.1 hB.le) (by ring)
  simp only [smul_eq_mul, ← hmem, maximalGeodesic_zero] at hcv
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr htB),
    mul_le_mul_of_nonneg_left hB_le (div_nonneg ht.1 hB.le)]

private theorem dist_maximalGeodesic_hadamardDir_le (hK : HasNonposSectionalCurvature I X)
    (q p : X) {u : TangentSpace I p} (hu : ‖u‖ = 1) {T : ℝ} (hT : dist q p + 1 < T) :
    let y := maximalGeodesic I X p u T
    q ≠ y ∧ ‖hadamardDir hK q y‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) (T - dist q p),
      dist (maximalGeodesic I X q (hadamardDir hK q y) t) (maximalGeodesic I X p u t) ≤
        dist q p := by
  intro y
  have hTpos : 0 < T := by linarith [dist_nonneg (x := q) (y := p)]
  have hpy : dist p y = T := by
    simpa only [y, maximalGeodesic_zero, zero_sub, abs_neg, abs_of_pos hTpos] using
      isIsometricLine_maximalGeodesic_of_unit hK hu 0 T
  have hL_lo : T - dist q p ≤ dist q y := by
    have := dist_triangle p q y; rw [hpy, dist_comm p q] at this; linarith
  have hL_hi : dist q y ≤ T + dist q p := by have := dist_triangle q p y; rw [hpy] at this; linarith
  have hL_pos : 0 < dist q y := by linarith
  refine ⟨dist_pos.mp hL_pos, norm_hadamardDir hK (dist_pos.mp hL_pos), fun t ht ↦ ?_⟩
  have hB_le : dist (maximalGeodesic I X q (hadamardDir hK q y) (dist q y))
      (maximalGeodesic I X p u (dist q y)) ≤ dist q p := by
    rw [maximalGeodesic_hadamardDir_dist]
    change dist (maximalGeodesic I X p u T) (maximalGeodesic I X p u (dist q y)) ≤ dist q p
    rw [isIsometricLine_maximalGeodesic_of_unit hK hu, abs_le]; exact ⟨by linarith, by linarith⟩
  exact dist_maximalGeodesic_le_of_endpoints hK _ _ hL_pos ⟨ht.1, ht.2.trans hL_lo⟩ le_rfl hB_le

/-- **Unique geodesic ray from any basepoint.** For every `p : X` and `ξ : VisualBoundary I X`,
there is a unique unit vector `u ∈ S_p X` whose forward ideal endpoint is `ξ`. -/
theorem existsUnique_unitTangentAt_futureEndpoint (hK : HasNonposSectionalCurvature I X)
    (p : X) (ξ : VisualBoundary I X) :
    ∃! u : Metric.sphere (0 : TangentSpace I p) 1,
      futureEndpoint I X ⟨TotalSpace.mk' E p u.1,
        (mem_unitTangentSet_iff I X).mpr (mem_sphere_zero_iff_norm.mp u.2)⟩ = ξ := by
  have huniq : ∀ u₁ u₂ : Metric.sphere (0 : TangentSpace I p) 1,
      futureEndpoint I X ⟨TotalSpace.mk' E p u₁.1,
        (mem_unitTangentSet_iff I X).mpr (mem_sphere_zero_iff_norm.mp u₁.2)⟩ =
        futureEndpoint I X ⟨TotalSpace.mk' E p u₂.1,
          (mem_unitTangentSet_iff I X).mpr (mem_sphere_zero_iff_norm.mp u₂.2)⟩ →
      u₁ = u₂ := fun u₁ u₂ hu₁₂ ↦
    Subtype.ext (TotalSpace.mk_inj.mp (congrArg Subtype.val
      (eq_of_raysAsymptotic_proj_eq hK (v := ⟨TotalSpace.mk' E p u₁.1, _⟩)
        (w := ⟨TotalSpace.mk' E p u₂.1, _⟩) rfl (futureEndpoint_eq_iff.mp hu₁₂))))
  induction ξ using VisualBoundary.ind with
  | h w =>
    let uT : ℝ → TangentSpace I p :=
      fun T ↦ hadamardDir hK p (maximalGeodesic I X w.1.proj w.1.2 T)
    let R := dist p w.1.proj
    have hw_norm : ‖w.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp w.2
    have h_ev : ∀ᶠ T in atTop, uT T ∈ Metric.sphere (0 : TangentSpace I p) 1 :=
      eventually_atTop.mpr ⟨R + 2, fun T hT ↦ mem_sphere_zero_iff_norm.mpr
        (dist_maximalGeodesic_hadamardDir_le hK p w.1.proj hw_norm (by linarith)).2.1⟩
    obtain ⟨u₀, hu₀_mem, hu₀_cl⟩ := (isCompact_sphere (0 : TangentSpace I p) 1).exists_clusterPt
      (le_principal_iff.mpr (Filter.mem_map.mpr h_ev))
    have hmk_cont : Continuous (TotalSpace.mk p : TangentSpace I p → TangentBundle I X) :=
      (contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := ∞) p).continuous
    have hz₀_cl : ClusterPt (TotalSpace.mk p u₀) (map (TotalSpace.mk p ∘ uT) atTop) :=
      hu₀_cl.map hmk_cont.continuousAt Filter.tendsto_map
    have hv₀_asym := raysAsymptotic_of_clusterPt_dist_le (mem_sphere_zero_iff_norm.mp hu₀_mem)
      hz₀_cl (eventually_atTop.mpr ⟨R + 2, fun T hT ↦
        (dist_maximalGeodesic_hadamardDir_le hK p w.1.proj hw_norm (by linarith)).2.2⟩)
    exact ⟨⟨u₀, hu₀_mem⟩, futureEndpoint_eq_iff.mpr hv₀_asym,
      fun u hu ↦ huniq _ _ (hu.trans (futureEndpoint_eq_iff.mpr hv₀_asym).symm)⟩

/-- The unique unit tangent vector at `p : X` pointing toward `ξ : VisualBoundary I X`. -/
def visualRayDir (hK : HasNonposSectionalCurvature I X) (p : X) (ξ : VisualBoundary I X) :
    TangentSpace I p := (existsUnique_unitTangentAt_futureEndpoint hK p ξ).choose.1

/-- Definitional formula for `visualRayDir`. -/
theorem visualRayDir_def (hK : HasNonposSectionalCurvature I X) (p : X) (ξ : VisualBoundary I X) :
    visualRayDir hK p ξ = (existsUnique_unitTangentAt_futureEndpoint hK p ξ).choose.1 := by rfl

@[simp]
theorem norm_visualRayDir (hK : HasNonposSectionalCurvature I X) (p : X) (ξ : VisualBoundary I X) :
    ‖visualRayDir hK p ξ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (existsUnique_unitTangentAt_futureEndpoint hK p ξ).choose.2

/-- The unit tangent vector at `p : X` pointing toward `ξ : VisualBoundary I X`, bundled in
`UnitTangentBundle I X`. -/
def visualRayUnitTangent (hK : HasNonposSectionalCurvature I X) (p : X)
    (ξ : VisualBoundary I X) : UnitTangentBundle I X :=
  ⟨TotalSpace.mk' E p (visualRayDir hK p ξ),
    (mem_unitTangentSet_iff I X).mpr (norm_visualRayDir hK p ξ)⟩

/-- Definitional formula for `visualRayUnitTangent`. -/
theorem visualRayUnitTangent_def (hK : HasNonposSectionalCurvature I X) (p : X)
    (ξ : VisualBoundary I X) : visualRayUnitTangent hK p ξ =
      ⟨TotalSpace.mk' E p (visualRayDir hK p ξ),
        (mem_unitTangentSet_iff I X).mpr (norm_visualRayDir hK p ξ)⟩ := by rfl

@[simp]
theorem visualRayUnitTangent_proj (hK : HasNonposSectionalCurvature I X) (p : X)
    (ξ : VisualBoundary I X) : (visualRayUnitTangent hK p ξ).1.proj = p := by rfl

@[simp]
theorem visualRayUnitTangent_snd (hK : HasNonposSectionalCurvature I X) (p : X)
    (ξ : VisualBoundary I X) : (visualRayUnitTangent hK p ξ).1.2 = visualRayDir hK p ξ := by rfl

/-- The unique unit-speed geodesic ray starting at `p` with future endpoint `ξ`. -/
def visualRay (hK : HasNonposSectionalCurvature I X) (p : X) (ξ : VisualBoundary I X)
    (t : ℝ) : X := maximalGeodesic I X p (visualRayDir hK p ξ) t

/-- Definitional formula for `visualRay`. -/
theorem visualRay_def (hK : HasNonposSectionalCurvature I X) (p : X) (ξ : VisualBoundary I X)
    (t : ℝ) : visualRay hK p ξ t = maximalGeodesic I X p (visualRayDir hK p ξ) t := by rfl

@[simp]
theorem visualRay_zero (hK : HasNonposSectionalCurvature I X) (p : X) (ξ : VisualBoundary I X) :
    visualRay hK p ξ 0 = p := maximalGeodesic_zero p (visualRayDir hK p ξ)

@[simp]
theorem futureEndpoint_visualRayUnitTangent (hK : HasNonposSectionalCurvature I X) (p : X)
    (ξ : VisualBoundary I X) : futureEndpoint I X (visualRayUnitTangent hK p ξ) = ξ :=
  (existsUnique_unitTangentAt_futureEndpoint hK p ξ).choose_spec.1

/-- Uniqueness of `visualRayUnitTangent` at a given basepoint `p`. -/
theorem visualRayUnitTangent_futureEndpoint_of_proj_eq (hK : HasNonposSectionalCurvature I X)
    {p : X} {v : UnitTangentBundle I X} (hp : v.1.proj = p) :
    visualRayUnitTangent hK p (futureEndpoint I X v) = v :=
  eq_of_raysAsymptotic_proj_eq hK hp.symm
    (futureEndpoint_eq_iff.mp (futureEndpoint_visualRayUnitTangent hK p (futureEndpoint I X v)))

/-- Uniqueness of `visualRayDir` at a given basepoint `p`. -/
theorem visualRayDir_futureEndpoint_of_proj_eq (hK : HasNonposSectionalCurvature I X)
    {p : X} {v : UnitTangentBundle I X} (hp : v.1.proj = p) :
    visualRayDir hK p (futureEndpoint I X v) = tangentSpaceCast I v.1.proj p v.1.2 := by
  have hmk : ∀ (q : X) (hq : q = p) (u : TangentSpace I q)
      (hu : TotalSpace.mk' E p (visualRayDir hK p (futureEndpoint I X v)) = TotalSpace.mk' E q u),
      visualRayDir hK p (futureEndpoint I X v) = tangentSpaceCast I q p u := by
    rintro q rfl u hu
    rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u)]; exact TotalSpace.mk_inj.mp hu
  exact hmk v.1.proj hp v.1.2
    (congrArg Subtype.val (visualRayUnitTangent_futureEndpoint_of_proj_eq hK hp))

/-- Joint continuity of `(p, v) ↦ visualRayUnitTangent hK p (futureEndpoint I X v)` on
`X × UnitTangentBundle I X`. -/
theorem continuous_visualRayUnitTangent_uncurry (hK : HasNonposSectionalCurvature I X) :
    Continuous (fun pv : X × UnitTangentBundle I X ↦
      visualRayUnitTangent hK pv.1 (futureEndpoint I X pv.2)) := by
  have _ : ProperSpace X := properSpace_of_completeSpace I
  have _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : X ↦ TangentSpace I x)
  rw [continuous_iff_continuousAt]; intro ⟨p₀, v₀⟩
  rw [continuousAt_iff_ultrafilter]; intro 𝒰 h𝒰
  let f : X × UnitTangentBundle I X → UnitTangentBundle I X :=
    fun pv ↦ visualRayUnitTangent hK pv.1 (futureEndpoint I X pv.2)
  have hp_tend := continuousAt_fst.tendsto.mono_left h𝒰
  have hv_tend := continuousAt_snd.tendsto.mono_left h𝒰
  have hmem_ball : (fun pv : X × UnitTangentBundle I X ↦ (f pv).1) ⁻¹'
      {z : TangentBundle I X | z.proj ∈ Metric.closedBall p₀ 1 ∧ ‖z.2‖ ≤ 1} ∈ 𝒰 := by
    filter_upwards [hp_tend (Metric.closedBall_mem_nhds p₀ zero_lt_one)] with pv hpv
    exact ⟨hpv, by change ‖visualRayDir hK pv.1 _‖ ≤ 1; rw [norm_visualRayDir]⟩
  obtain ⟨z₀, _, hz₀_tend⟩ := ((isCompact_closedBall p₀ 1).norm_le_bundle 1).ultrafilter_le_nhds'
    (𝒰.map fun pv ↦ (f pv).1) (Filter.mem_map.mpr hmem_ball)
  have hz₀_proj : z₀.proj = p₀ := tendsto_nhds_unique
    ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp hz₀_tend)
    (hp_tend.congr fun pv ↦ (visualRayUnitTangent_proj hK _ _).symm)
  have hz₀_norm : ‖z₀.2‖ = 1 := tendsto_nhds_unique
    ((TauCeti.continuous_norm_bundle E (fun x : X ↦ TangentSpace I x)).continuousAt.tendsto.comp
      hz₀_tend) (tendsto_const_nhds.congr fun pv ↦ (norm_visualRayDir hK _ _).symm)
  let y₀ : UnitTangentBundle I X := ⟨z₀, (mem_unitTangentSet_iff I X).mpr hz₀_norm⟩
  have hy₀_asym : RaysAsymptotic I X y₀ v₀ := by
    rw [raysAsymptotic_iff_le_dist_proj hK]; intro t ht
    have h_proj : Tendsto (fun pv : X × UnitTangentBundle I X ↦ pv.1) (𝒰 : Filter _)
        (𝓝 y₀.1.proj) := hz₀_proj.symm ▸ hp_tend
    refine le_of_tendsto_of_tendsto
      (((continuous_maximalGeodesic_tangent (I := I) (X := X) t).continuousAt.tendsto.comp
        hz₀_tend).dist ((continuous_maximalGeodesic_tangent (I := I) (X := X)
        t).continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hv_tend)))
      (h_proj.dist ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hv_tend)))
      (Filter.Eventually.of_forall fun pv ↦ ?_)
    have hasym : RaysAsymptotic I X (f pv) pv.2 :=
      futureEndpoint_eq_iff.mp (futureEndpoint_visualRayUnitTangent hK pv.1 _)
    dsimp only [Function.comp_def, f]; rw [visualRayUnitTangent_proj]
    exact (raysAsymptotic_iff_le_dist_proj hK).mp hasym t ht
  have hy₀_eq : y₀ = f (p₀, v₀) :=
    (visualRayUnitTangent_futureEndpoint_of_proj_eq hK hz₀_proj).symm.trans
      (congrArg (visualRayUnitTangent hK p₀) (futureEndpoint_eq_iff.mpr hy₀_asym))
  have hlim : Tendsto f (𝒰 : Filter _) (𝓝 y₀) := tendsto_subtype_rng.mpr hz₀_tend
  dsimp only [f] at hlim hy₀_eq; rwa [← hy₀_eq]

/-- Joint continuity of `(p, ξ) ↦ visualRayUnitTangent hK p ξ` on `X × VisualBoundary I X`. -/
theorem continuous_visualRayUnitTangent (hK : HasNonposSectionalCurvature I X) :
    Continuous (fun pξ : X × VisualBoundary I X ↦ visualRayUnitTangent hK pξ.1 pξ.2) := by
  have _ : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  exact (isQuotientMap_futureEndpoint I X).continuous_lift_prod_right
    (continuous_visualRayUnitTangent_uncurry hK)

/-- Continuity of `visualRayDir hK p : VisualBoundary I X → TangentSpace I p`. -/
theorem continuous_visualRayDir (hK : HasNonposSectionalCurvature I X) (p : X) :
    Continuous (visualRayDir hK p) := by
  have hproj : Continuous (fun ξ : VisualBoundary I X ↦ (visualRayUnitTangent hK p ξ).1) :=
    continuous_subtype_val.comp
      ((continuous_visualRayUnitTangent hK).comp (continuous_const.prodMk continuous_id))
  let e := trivializationAt E (TangentSpace I) p
  have hp_base : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hcoord : Continuous (fun ξ : VisualBoundary I X ↦
      e.continuousLinearMapAt ℝ p (visualRayDir hK p ξ)) := by
    have hsub : (fun ξ : VisualBoundary I X ↦ e.continuousLinearMapAt ℝ p (visualRayDir hK p ξ)) =
        fun ξ ↦ (e (visualRayUnitTangent hK p ξ).1).2 :=
      funext fun ξ ↦ e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp_base (visualRayDir hK p ξ)
    rw [hsub]
    exact (e.continuousOn_toFun.comp_continuous hproj fun _ ↦ e.mem_source.mpr hp_base).snd
  have hsymm : (fun ξ : VisualBoundary I X ↦ visualRayDir hK p ξ) =
      fun ξ ↦ e.symmL ℝ p (e.continuousLinearMapAt ℝ p (visualRayDir hK p ξ)) :=
    funext fun ξ ↦ (e.symmL_continuousLinearMapAt (R := ℝ) hp_base _).symm
  change Continuous (fun ξ ↦ visualRayDir hK p ξ); rw [hsymm]
  exact (e.symmL ℝ p).continuous.comp hcoord

/-- **Basepoint-independence sphere homeomorphism**: the sphere `S_p X` is canonically
homeomorphic to `VisualBoundary I X` via `u ↦ (p, u)⁺`. -/
def visualSphereHomeomorph (hK : HasNonposSectionalCurvature I X) (p : X) :
    Metric.sphere (0 : TangentSpace I p) 1 ≃ₜ VisualBoundary I X where
  toFun u := futureEndpoint I X ⟨TotalSpace.mk' E p u.1,
    (mem_unitTangentSet_iff I X).mpr (mem_sphere_zero_iff_norm.mp u.2)⟩
  invFun ξ := ⟨visualRayDir hK p ξ, mem_sphere_zero_iff_norm.mpr (norm_visualRayDir hK p ξ)⟩
  left_inv u := by
    ext1; have h := visualRayDir_futureEndpoint_of_proj_eq hK (p := p)
      (v := ⟨TotalSpace.mk' E p u.1,
        (mem_unitTangentSet_iff I X).mpr (mem_sphere_zero_iff_norm.mp u.2)⟩) rfl
    rwa [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u.1)] at h
  right_inv ξ := futureEndpoint_visualRayUnitTangent hK p ξ
  continuous_toFun := (continuous_futureEndpoint I X).comp (Continuous.subtype_mk
    ((contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := ∞) p).continuous.comp
      continuous_subtype_val) _)
  continuous_invFun := (continuous_visualRayDir hK p).subtype_mk _

@[simp]
theorem visualSphereHomeomorph_apply (hK : HasNonposSectionalCurvature I X) (p : X)
    (u : Metric.sphere (0 : TangentSpace I p) 1) :
    visualSphereHomeomorph hK p u = futureEndpoint I X ⟨TotalSpace.mk' E p u.1,
      (mem_unitTangentSet_iff I X).mpr (mem_sphere_zero_iff_norm.mp u.2)⟩ := by rfl

@[simp]
theorem visualSphereHomeomorph_symm_apply (hK : HasNonposSectionalCurvature I X) (p : X)
    (ξ : VisualBoundary I X) :
    ((visualSphereHomeomorph hK p).symm ξ).1 = visualRayDir hK p ξ := by rfl

/-- `VisualBoundary I X` is compact whenever `X` is nonempty. -/
theorem compactSpace_visualBoundary (hK : HasNonposSectionalCurvature I X) [Nonempty X] :
    CompactSpace (VisualBoundary I X) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  have _ : CompactSpace (Metric.sphere (0 : TangentSpace I p) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (visualSphereHomeomorph hK p).compactSpace

/-- `VisualBoundary I X` is Hausdorff (`T2Space`). -/
theorem t2Space_visualBoundary (hK : HasNonposSectionalCurvature I X) :
    T2Space (VisualBoundary I X) := by
  by_cases hne : Nonempty X
  · obtain ⟨p⟩ := hne; exact (visualSphereHomeomorph hK p).t2Space
  · have : IsEmpty (VisualBoundary I X) :=
      ⟨fun ξ ↦ VisualBoundary.ind (fun v ↦ (hne ⟨v.1.proj⟩).elim) ξ⟩
    infer_instance

/-- **Ray direction convergence.** For any `p, q : X` and `ξ : VisualBoundary I X`, the unit
geodesic direction from `q` to `visualRay hK p ξ T` converges to `visualRayDir hK q ξ` as
`T → ∞`. -/
theorem tendsto_hadamardDir_visualRay (hK : HasNonposSectionalCurvature I X) (p q : X)
    (ξ : VisualBoundary I X) :
    Tendsto (fun T : ℝ ↦ hadamardDir hK q (visualRay hK p ξ T)) atTop
      (𝓝 (visualRayDir hK q ξ)) := by
  let R := dist q p
  have hconv : ∀ {T : ℝ}, R + 1 < T →
      hadamardDir hK q (visualRay hK p ξ T) ∈ Metric.sphere (0 : TangentSpace I q) 1 ∧
        ∀ t ∈ Icc (0 : ℝ) (T - R),
          dist (maximalGeodesic I X q (hadamardDir hK q (visualRay hK p ξ T)) t)
            (visualRay hK p ξ t) ≤ R := fun hT ↦ by
    have h := dist_maximalGeodesic_hadamardDir_le hK q p (norm_visualRayDir hK p ξ) hT
    exact ⟨mem_sphere_zero_iff_norm.mpr h.2.1, h.2.2⟩
  refine (isCompact_sphere (0 : TangentSpace I q) 1).le_nhds_of_unique_clusterPt
    (Filter.mem_map.mpr (eventually_atTop.mpr ⟨R + 2, fun T hT ↦ (hconv (by linarith)).1⟩))
    fun u₀ hu₀ hcl ↦ ?_
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
  have hmk_cont : Continuous (TotalSpace.mk q : TangentSpace I q → TangentBundle I X) :=
    (contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := ∞) q).continuous
  have hz₀_cl : ClusterPt (TotalSpace.mk q u₀)
      (map (TotalSpace.mk q ∘ fun T ↦ hadamardDir hK q (visualRay hK p ξ T)) atTop) :=
    hcl.map hmk_cont.continuousAt Filter.tendsto_map
  have hv₀_asym := raysAsymptotic_of_clusterPt_dist_le hu₀_norm hz₀_cl
    (w := visualRayUnitTangent hK p ξ) (eventually_atTop.mpr ⟨R + 2, fun T hT t ht ↦ by
      dsimp only [Function.comp_def]
      rw [visualRayUnitTangent_proj, visualRayUnitTangent_snd, ← visualRay_def]
      exact (hconv (by linarith)).2 t ht⟩)
  have heq : futureEndpoint I X ⟨TotalSpace.mk' E q u₀,
      (mem_unitTangentSet_iff I X).mpr hu₀_norm⟩ = ξ :=
    (futureEndpoint_eq_iff.mpr hv₀_asym).trans (futureEndpoint_visualRayUnitTangent hK p ξ)
  have hdir := visualRayDir_futureEndpoint_of_proj_eq hK (p := q)
    (v := ⟨TotalSpace.mk' E q u₀, (mem_unitTangentSet_iff I X).mpr hu₀_norm⟩) rfl
  rw [heq, eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u₀)] at hdir; exact hdir.symm

/-- The radial **cone compactification map** from the closed unit ball `closedBall 0 1 ⊆ T_p X`
to `X ⊕ VisualBoundary I X`. -/
def coneParam (_hK : HasNonposSectionalCurvature I X) (p : X)
    (v : Metric.closedBall (0 : TangentSpace I p) 1) : X ⊕ VisualBoundary I X := by
  classical
  exact if hv : ‖v.1‖ < 1 then Sum.inl (riemannianExp I X p ((1 - ‖v.1‖)⁻¹ • v.1))
  else Sum.inr (futureEndpoint I X ⟨TotalSpace.mk' E p v.1, (mem_unitTangentSet_iff I X).mpr
    (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv))⟩)

omit [I.Boundaryless] [SimplyConnectedSpace X] [IsRiemannianManifold I X] [CompleteSpace X] in
/-- Definitional formula for `coneParam`. -/
theorem coneParam_def (hK : HasNonposSectionalCurvature I X) (p : X)
    (v : Metric.closedBall (0 : TangentSpace I p) 1) :
    coneParam hK p v = by
      classical
      exact if hv : ‖v.1‖ < 1 then Sum.inl (riemannianExp I X p ((1 - ‖v.1‖)⁻¹ • v.1))
      else Sum.inr (futureEndpoint I X ⟨TotalSpace.mk' E p v.1, (mem_unitTangentSet_iff I X).mpr
        (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv))⟩) := by rfl

omit [I.Boundaryless] [SimplyConnectedSpace X] [IsRiemannianManifold I X] [CompleteSpace X] in
@[simp]
theorem coneParam_of_norm_lt_one (hK : HasNonposSectionalCurvature I X) (p : X)
    {v : Metric.closedBall (0 : TangentSpace I p) 1} (hv : ‖v.1‖ < 1) :
    coneParam hK p v = Sum.inl (riemannianExp I X p ((1 - ‖v.1‖)⁻¹ • v.1)) := by
  classical
  rw [coneParam_def]; split_ifs; rfl

omit [I.Boundaryless] [SimplyConnectedSpace X] [IsRiemannianManifold I X] [CompleteSpace X] in
@[simp]
theorem coneParam_of_norm_eq_one (hK : HasNonposSectionalCurvature I X) (p : X)
    {v : Metric.closedBall (0 : TangentSpace I p) 1} (hv : ‖v.1‖ = 1) :
    coneParam hK p v = Sum.inr (futureEndpoint I X ⟨TotalSpace.mk' E p v.1,
      (mem_unitTangentSet_iff I X).mpr hv⟩) := by
  classical
  rw [coneParam_def]; split_ifs with h; exacts [absurd hv h.ne, rfl]

private def coneEquiv (hK : HasNonposSectionalCurvature I X) (p : X) :
    Metric.closedBall (0 : TangentSpace I p) 1 ≃ X ⊕ VisualBoundary I X where
  toFun := coneParam hK p
  invFun
    | Sum.inl x => ⟨(1 + ‖hadamardLog hK p x‖)⁻¹ • hadamardLog hK p x,
        mem_closedBall_zero_iff.mpr <| by
          have hpos : 0 < 1 + ‖hadamardLog hK p x‖ := by positivity
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div,
            div_le_one hpos]; linarith⟩
    | Sum.inr ξ =>
        ⟨visualRayDir hK p ξ, mem_closedBall_zero_iff.mpr (norm_visualRayDir hK p ξ).le⟩
  left_inv v := by
    by_cases hv : ‖v.1‖ < 1
    · rw [coneParam_of_norm_lt_one hK p hv]; dsimp only; rw [hadamardLog_riemannianExp]
      have hd : 0 < 1 - ‖v.1‖ := sub_pos.mpr hv
      have hn : 1 + ‖(1 - ‖v.1‖)⁻¹ • v.1‖ = (1 - ‖v.1‖)⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div]
        field_simp [hd.ne']; ring
      ext1; dsimp only; rw [hn, inv_inv, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    · have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
      rw [coneParam_of_norm_eq_one hK p hv1]; dsimp only; ext1
      have h := visualRayDir_futureEndpoint_of_proj_eq hK (p := p)
        (v := ⟨TotalSpace.mk' E p v.1, (mem_unitTangentSet_iff I X).mpr hv1⟩) rfl
      rwa [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v.1)] at h
  right_inv
    | Sum.inl x => by
        have hpos : 0 < 1 + ‖hadamardLog hK p x‖ := by positivity
        have hnorm : ‖(1 + ‖hadamardLog hK p x‖)⁻¹ • hadamardLog hK p x‖ =
            ‖hadamardLog hK p x‖ / (1 + ‖hadamardLog hK p x‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
        have hlt : ‖(1 + ‖hadamardLog hK p x‖)⁻¹ • hadamardLog hK p x‖ < 1 := by
          rw [hnorm, div_lt_one hpos]; linarith
        rw [coneParam_of_norm_lt_one hK p hlt]
        have h1s : 1 - ‖(1 + ‖hadamardLog hK p x‖)⁻¹ • hadamardLog hK p x‖ =
            (1 + ‖hadamardLog hK p x‖)⁻¹ := by rw [hnorm]; field_simp [hpos.ne']; ring
        rw [h1s, inv_inv, smul_inv_smul₀ hpos.ne', riemannianExp_hadamardLog]
    | Sum.inr ξ => by
        rw [coneParam_of_norm_eq_one hK p (norm_visualRayDir hK p ξ)]
        exact congrArg Sum.inr (futureEndpoint_visualRayUnitTangent hK p ξ)

/-- The radial cone compactification map `coneParam hK p` is a bijection onto
`X ⊕ VisualBoundary I X`. -/
theorem bijective_coneParam (hK : HasNonposSectionalCurvature I X) (p : X) :
    Function.Bijective (coneParam hK p) := (coneEquiv hK p).bijective

private theorem coneTransition_boundary_interior_tendsto (hK : HasNonposSectionalCurvature I X)
    (p q : X) (v₀ : Metric.closedBall (0 : TangentSpace I p) 1) (hv₀_norm : ‖v₀.1‖ = 1)
    (𝒰 : Ultrafilter (Metric.closedBall (0 : TangentSpace I p) 1)) (h𝒰 : ↑𝒰 ≤ 𝓝 v₀)
    (h_int : {v : Metric.closedBall (0 : TangentSpace I p) 1 | ‖v.1‖ < 1} ∈ 𝒰) :
    Tendsto (fun v ↦ ((coneEquiv hK q).symm (coneParam hK p v)).1) (𝒰 : Filter _)
      (𝓝 (visualRayDir hK q (futureEndpoint I X ⟨TotalSpace.mk' E p v₀.1,
        (mem_unitTangentSet_iff I X).mpr hv₀_norm⟩))) := by
  let Bp := Metric.closedBall (0 : TangentSpace I p) 1
  have h_int' : ∀ᶠ v in (𝒰 : Filter Bp), ‖v.1‖ < 1 := h_int
  let e : Bp → Metric.closedBall (0 : TangentSpace I q) 1 :=
    fun v ↦ (coneEquiv hK q).symm (coneParam hK p v)
  let z : Bp → X := fun v ↦ riemannianExp I X p ((1 - ‖v.1‖)⁻¹ • v.1)
  let u : Bp → TangentSpace I p := fun v ↦ ‖v.1‖⁻¹ • v.1
  have he_lt (v : Bp) (hv : ‖v.1‖ < 1) :
      (e v).1 = (1 + ‖hadamardLog hK q (z v)‖)⁻¹ • hadamardLog hK q (z v) := by
    dsimp only [e, z]; rw [coneParam_of_norm_lt_one hK p hv]; rfl
  obtain ⟨w₀, _, hw₀_tend⟩ :=
    (isCompact_closedBall (0 : TangentSpace I q) 1).ultrafilter_le_nhds'
      (𝒰.map fun v ↦ (e v).1) (Filter.mem_map.mpr (Filter.Eventually.of_forall fun v ↦
        mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp (e v).2)))
  have hw₀_t : Tendsto (fun v ↦ (e v).1) (𝒰 : Filter Bp) (𝓝 w₀) := hw₀_tend
  have hval_tend : Tendsto (fun v : Bp ↦ v.1) (𝒰 : Filter Bp) (𝓝 v₀.1) :=
    continuous_subtype_val.continuousAt.tendsto.mono_left h𝒰
  have hnorm_tend : Tendsto (fun v : Bp ↦ ‖v.1‖) (𝒰 : Filter Bp) (𝓝 1) := by
    simpa only [hv₀_norm] using hval_tend.norm
  have hpos_v : ∀ᶠ v : Bp in (𝒰 : Filter Bp), 0 < ‖v.1‖ ∧ ‖v.1‖ < 1 := by
    filter_upwards [hnorm_tend (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), h_int']
      with v h1 h2
    rw [mem_preimage, mem_Ioi] at h1; exact ⟨by linarith, h2⟩
  have hR_top : Tendsto (fun v : Bp ↦ (1 - ‖v.1‖)⁻¹ * ‖v.1‖) (𝒰 : Filter Bp) atTop :=
    Tendsto.atTop_mul_pos zero_lt_one (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnorm_tend,
        h_int'.mono fun _ hv ↦ sub_pos.mpr hv⟩)) hnorm_tend
  have hdist_top : Tendsto (fun v ↦ dist q (z v)) (𝒰 : Filter Bp) atTop := by
    refine tendsto_atTop_mono' (l := (𝒰 : Filter Bp)) ?_
      (hR_top.atTop_add (tendsto_const_nhds (x := -dist q p)))
    filter_upwards [hpos_v] with v _
    have hz_eq : dist p (z v) = (1 - ‖v.1‖)⁻¹ * ‖v.1‖ := by
      rw [dist_riemannianExp_eq_norm hK, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (mem_closedBall_zero_iff.mp v.2)))]
    have := dist_triangle p q (z v); rw [dist_comm p q, hz_eq] at this; linarith
  have he_dir : ∀ᶠ v : Bp in (𝒰 : Filter Bp),
      (e v).1 = (dist q (z v) / (1 + dist q (z v))) • hadamardDir hK q (z v) := by
    filter_upwards [h_int'] with v hv; change (e v).1 = _
    rw [he_lt v hv, norm_hadamardLog, ← dist_smul_hadamardDir hK q, smul_smul, div_eq_inv_mul,
      mul_comm]
  have hratio : Tendsto (fun v ↦ dist q (z v) / (1 + dist q (z v))) (𝒰 : Filter Bp) (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ ↦ (1 + r⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, inv_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_inv_atTop_zero).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    refine (hdiv.comp hdist_top).congr' (hdist_top.eventually_gt_atTop 0 |>.mono fun v hv ↦ by
      dsimp only [Function.comp_def]; field_simp [hv.ne']; ring)
  have hw₀_norm : ‖w₀‖ = 1 := tendsto_nhds_unique hw₀_t.norm
    (hratio.congr' (he_dir.and (hdist_top.eventually_gt_atTop 0) |>.mono fun v ⟨hev, hd⟩ ↦ by
      dsimp only; symm; rw [show (e v).1 = _ from hev, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_hadamardDir hK (dist_pos.mp hd), mul_one]))
  have hdir_tend : Tendsto (fun v ↦ hadamardDir hK q (z v)) (𝒰 : Filter Bp) (𝓝 w₀) := by
    refine (((hratio.inv₀ one_ne_zero).smul hw₀_t).congr' ?_).trans (by rw [inv_one, one_smul])
    filter_upwards [he_dir, hdist_top.eventually_gt_atTop 0] with v hev hd
    change (dist q (z v) / (1 + dist q (z v)))⁻¹ • (e v).1 = _
    rw [show (e v).1 = _ from hev, smul_smul, inv_mul_cancel₀ (div_pos hd (by positivity)).ne',
      one_smul]
  have hu_tend : Tendsto u (𝒰 : Filter Bp) (𝓝 v₀.1) := by
    simpa only [inv_one, one_smul] using (hnorm_tend.inv₀ one_ne_zero).smul hval_tend
  have hw₀_asym : RaysAsymptotic I X
      ⟨TotalSpace.mk' E q w₀, (mem_unitTangentSet_iff I X).mpr hw₀_norm⟩
      ⟨TotalSpace.mk' E p v₀.1, (mem_unitTangentSet_iff I X).mpr hv₀_norm⟩ := by
    rw [raysAsymptotic_iff_le_dist_proj hK]; intro t ht; dsimp only
    have hcont_l : Continuous (fun ab : TangentSpace I q × TangentSpace I p ↦
        dist (maximalGeodesic I X q ab.1 t) (maximalGeodesic I X p ab.2 t)) :=
      ((continuous_maximalGeodesic_tangent (I := I) (X := X) t).comp
        ((contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := ∞) q).continuous.comp
          continuous_fst)).dist ((continuous_maximalGeodesic_tangent (I := I) (X := X) t).comp
        ((contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := ∞) p).continuous.comp continuous_snd))
    refine le_of_tendsto_of_tendsto
      ((hcont_l.tendsto (w₀, v₀.1)).comp (hdir_tend.prodMk_nhds hu_tend)) tendsto_const_nhds ?_
    filter_upwards [hpos_v, hR_top.eventually_gt_atTop (dist q p + t + 1)] with v ⟨hv0, _⟩ hbig
    have hbig' : dist q p + t + 1 < (1 - ‖v.1‖)⁻¹ * ‖v.1‖ := hbig
    have hu_norm : ‖u v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
    have hz_eq : z v = maximalGeodesic I X p (u v) ((1 - ‖v.1‖)⁻¹ * ‖v.1‖) := by
      dsimp only [z, u]
      rw [← riemannianExp_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hv0.ne', mul_one]
    have hle := (dist_maximalGeodesic_hadamardDir_le hK q p hu_norm
      (by linarith : dist q p + 1 < (1 - ‖v.1‖)⁻¹ * ‖v.1‖)).2.2 t ⟨ht, by linarith⟩
    change dist (maximalGeodesic I X q (hadamardDir hK q (z v)) t)
      (maximalGeodesic I X p (u v) t) ≤ dist q p
    rw [hz_eq]; exact hle
  have hdir_eq := visualRayDir_futureEndpoint_of_proj_eq hK (p := q)
    (v := ⟨TotalSpace.mk' E q w₀, (mem_unitTangentSet_iff I X).mpr hw₀_norm⟩) rfl
  rw [futureEndpoint_eq_iff.mpr hw₀_asym,
    eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w₀)] at hdir_eq
  exact hdir_eq.symm ▸ hw₀_t

/-- **Basepoint independence of the cone compactification.** The transition map
`coneTransitionHomeomorph hK p q` identifying the closed unit balls `closedBall 0 1 ⊆ T_p X` and
`closedBall 0 1 ⊆ T_q X` across `X ⊕ VisualBoundary I X` is a homeomorphism. -/
def coneTransitionHomeomorph (hK : HasNonposSectionalCurvature I X) (p q : X) :
    Metric.closedBall (0 : TangentSpace I p) 1 ≃ₜ
      Metric.closedBall (0 : TangentSpace I q) 1 := by
  let Bp := Metric.closedBall (0 : TangentSpace I p) 1
  let e := (coneEquiv hK p).trans (coneEquiv hK q).symm
  have _ : CompactSpace Bp := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let liftPt : X → TangentSpace I q := fun x ↦ (1 + ‖hadamardLog hK q x‖)⁻¹ • hadamardLog hK q x
  have hcont_lift : Continuous liftPt :=
    ((continuous_const.add (continuous_hadamardLog hK q).norm).inv₀
      fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne').smul
        (continuous_hadamardLog hK q)
  have he_lt (v : Bp) (hv : ‖v.1‖ < 1) :
      (e v).1 = liftPt (riemannianExp I X p ((1 - ‖v.1‖)⁻¹ • v.1)) := by
    change ((coneEquiv hK q).symm (coneParam hK p v)).1 = _
    rw [coneParam_of_norm_lt_one hK p hv]; rfl
  have he_bd (v : Bp) (hv : ‖v.1‖ = 1) : (e v).1 = visualRayDir hK q (futureEndpoint I X
      ⟨TotalSpace.mk' E p v.1, (mem_unitTangentSet_iff I X).mpr hv⟩) := by
    change ((coneEquiv hK q).symm (coneParam hK p v)).1 = _
    rw [coneParam_of_norm_eq_one hK p hv]; rfl
  have hcont : Continuous e := by
    rw [continuous_iff_continuousAt]; intro v₀; rw [continuousAt_iff_ultrafilter]; intro 𝒰 h𝒰
    refine tendsto_subtype_rng.mpr ?_
    by_cases hv₀ : ‖v₀.1‖ < 1
    · have hv₀_ev : ∀ᶠ v : Bp in (𝒰 : Filter Bp), ‖v.1‖ < 1 := h𝒰
        (continuous_subtype_val.norm.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hv₀))
      have hsmul : ContinuousAt (fun v : Bp ↦ (1 - ‖v.1‖)⁻¹ • v.1) v₀ :=
        ((continuousAt_const.sub continuous_subtype_val.norm.continuousAt).inv₀
          (sub_pos.mpr hv₀).ne').smul continuous_subtype_val.continuousAt
      have hexp : Continuous (riemannianExp I X p) := by
        have hc := continuousOn_riemannianExp (I := I) (M := X) p
        rwa [expDomain_eq_univ_of_completeSpace p, continuousOn_univ] at hc
      have hlim := (hcont_lift.continuousAt.comp
        (hexp.continuousAt.comp hsmul)).tendsto.mono_left h𝒰
      dsimp only [Function.comp_def] at hlim; rw [← he_lt v₀ hv₀] at hlim
      exact hlim.congr' (hv₀_ev.mono fun v hv ↦ (he_lt v hv).symm)
    · have hv₀_norm : ‖v₀.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp v₀.2) (not_lt.mp hv₀)
      rw [he_bd v₀ hv₀_norm]
      rcases 𝒰.mem_or_compl_mem {v : Bp | ‖v.1‖ < 1} with h_int | h_bd
      · exact coneTransition_boundary_interior_tendsto hK p q v₀ hv₀_norm 𝒰 h𝒰 h_int
      · have h_bd' : ∀ᶠ v in (𝒰 : Filter Bp), ¬‖v.1‖ < 1 := h_bd
        have hbd' : ∀ᶠ v : Bp in (𝒰 : Filter Bp), ‖v.1‖ = 1 :=
          h_bd'.mono fun v hv ↦ le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
        let v_sph : Bp → Metric.sphere (0 : TangentSpace I p) 1 := fun v ↦
          if hv : ‖v.1‖ = 1 then ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩
          else ⟨v₀.1, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
        have hv_sph_tend : Tendsto v_sph (𝒰 : Filter Bp)
            (𝓝 ⟨v₀.1, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩) := tendsto_subtype_rng.mpr
          ((continuous_subtype_val.continuousAt.tendsto.mono_left h𝒰).congr'
            (hbd'.mono fun v hv ↦ by dsimp only [v_sph]; split_ifs; rfl))
        refine (((continuous_visualRayDir hK q).comp
          (visualSphereHomeomorph hK p).continuous).continuousAt.tendsto.comp
          hv_sph_tend).congr' (hbd'.mono fun v hv ↦ ?_)
        dsimp only [Function.comp_def, v_sph]; split_ifs; rw [he_bd v hv]; rfl
  exact { toEquiv := e, continuous_toFun := hcont
          continuous_invFun := hcont.continuous_symm_of_equiv_compact_to_t2 }

end RaysHadamard

section IsometryEquivariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {Y : Type*} [MetricSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : Y ↦ TangentSpace J y)]
  [IsRiemannianManifold J Y]

private def unitTangentPush (Φ : RiemannianIsometry I J X Y)
    (v : UnitTangentBundle I X) : UnitTangentBundle J Y :=
  ⟨TotalSpace.mk' F (Φ v.1.proj) (mfderiv I J Φ v.1.proj v.1.2),
    (mem_unitTangentSet_iff J Y).mpr
      (by rw [Φ.norm_mfderiv, (mem_unitTangentSet_iff I X).mp v.2])⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  [FiniteDimensional ℝ F] [J.Boundaryless]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : Y ↦ TangentSpace J y)]
  [IsRiemannianManifold J Y] in
private theorem continuous_unitTangentPush (Φ : RiemannianIsometry I J X Y) :
    Continuous (unitTangentPush Φ) :=
  Continuous.subtype_mk
    ((Φ.toDiffeomorph.contMDiff.continuous_tangentMap (by simp)).comp continuous_subtype_val) _

private theorem raysAsymptotic_unitTangentPush_iff (Φ : RiemannianIsometry I J X Y)
    {v w : UnitTangentBundle I X} :
    RaysAsymptotic J Y (unitTangentPush Φ v) (unitTangentPush Φ w) ↔
      RaysAsymptotic I X v w := by
  simp only [raysAsymptotic_def, unitTangentPush, Φ.maximalGeodesic_mfderiv,
    (IsometryClass.isometry Φ).dist_eq]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ Y]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : Y ↦ TangentSpace J y)]
  [IsRiemannianManifold J Y] in
private theorem unitTangentPush_symm_apply (Φ : RiemannianIsometry I J X Y)
    (v : UnitTangentBundle I X) : unitTangentPush Φ.symm (unitTangentPush Φ v) = v := by
  apply Subtype.ext; apply TotalSpace.ext (Φ.symm_apply_apply v.1.proj)
  have h := Φ.toDiffeomorph.mfderiv_symm_apply_mfderiv_apply (n := ∞) (by simp) v.1.proj v.1.2
  rw [← Φ.symm_toDiffeomorph] at h; exact heq_of_eq h

/-- **Isometry equivariance of the visual boundary.** Any smooth Riemannian isometry `Φ : X → Y`
induces a canonical homeomorphism `VisualBoundary I X ≃ₜ VisualBoundary J Y`. -/
def RiemannianIsometry.visualBoundaryHomeomorph (Φ : RiemannianIsometry I J X Y) :
    VisualBoundary I X ≃ₜ VisualBoundary J Y where
  toFun ξ := ⟨Quotient.lift (fun v ↦ (futureEndpoint J Y (unitTangentPush Φ v)).toQuotient)
    (fun _ _ h ↦ VisualBoundary.ext_iff.mp
      (futureEndpoint_eq_iff.mpr ((raysAsymptotic_unitTangentPush_iff Φ).mpr h))) ξ.toQuotient⟩
  invFun η := ⟨Quotient.lift
    (fun w ↦ (futureEndpoint I X (unitTangentPush Φ.symm w)).toQuotient)
    (fun _ _ h ↦ VisualBoundary.ext_iff.mp
      (futureEndpoint_eq_iff.mpr ((raysAsymptotic_unitTangentPush_iff Φ.symm).mpr h)))
    η.toQuotient⟩
  left_inv := VisualBoundary.ind fun v ↦ by
    change futureEndpoint I X (unitTangentPush Φ.symm (unitTangentPush Φ v)) = _
    rw [unitTangentPush_symm_apply]
  right_inv := VisualBoundary.ind fun w ↦ by
    change futureEndpoint J Y (unitTangentPush Φ (unitTangentPush Φ.symm w)) = _
    simpa only [Φ.symm_symm] using
      congrArg (futureEndpoint J Y) (unitTangentPush_symm_apply Φ.symm w)
  continuous_toFun := (isQuotientMap_futureEndpoint I X).continuous_iff.mpr
    ((continuous_futureEndpoint J Y).comp (continuous_unitTangentPush Φ))
  continuous_invFun := (isQuotientMap_futureEndpoint J Y).continuous_iff.mpr
    ((continuous_futureEndpoint I X).comp (continuous_unitTangentPush Φ.symm))

@[simp]
theorem visualBoundaryHomeomorph_futureEndpoint (Φ : RiemannianIsometry I J X Y)
    (v : UnitTangentBundle I X) :
    RiemannianIsometry.visualBoundaryHomeomorph Φ (futureEndpoint I X v) =
      futureEndpoint J Y ⟨TotalSpace.mk' F (Φ v.1.proj) (mfderiv I J Φ v.1.proj v.1.2),
        (mem_unitTangentSet_iff J Y).mpr
          (by rw [Φ.norm_mfderiv, (mem_unitTangentSet_iff I X).mp v.2])⟩ := by rfl

@[simp]
theorem visualBoundaryHomeomorph_pastEndpoint (Φ : RiemannianIsometry I J X Y)
    (v : UnitTangentBundle I X) :
    RiemannianIsometry.visualBoundaryHomeomorph Φ (pastEndpoint I X v) =
      pastEndpoint J Y ⟨TotalSpace.mk' F (Φ v.1.proj) (mfderiv I J Φ v.1.proj v.1.2),
        (mem_unitTangentSet_iff J Y).mpr
          (by rw [Φ.norm_mfderiv, (mem_unitTangentSet_iff I X).mp v.2])⟩ := by
  rw [pastEndpoint_def, visualBoundaryHomeomorph_futureEndpoint, pastEndpoint_def]
  congr 1; apply Subtype.ext; dsimp only; simp only [flipUnitTangent_val]
  have hf : (flipUnitTangent I X v).1 = TotalSpace.mk' E v.1.proj (-v.1.2) := flipUnitTangent_val v
  revert hf; generalize (flipUnitTangent I X v).1 = z; rintro rfl
  exact TotalSpace.ext rfl (heq_of_eq (map_neg _ _))

@[simp]
theorem visualBoundaryHomeomorph_refl :
    RiemannianIsometry.visualBoundaryHomeomorph (RiemannianIsometry.refl I X) =
      Homeomorph.refl (VisualBoundary I X) := Homeomorph.ext fun ξ ↦
  VisualBoundary.ind (fun v ↦ by
    rw [visualBoundaryHomeomorph_futureEndpoint]; simp only [Homeomorph.refl_apply]
    congr 1; apply Subtype.ext
    apply TotalSpace.ext (RiemannianIsometry.refl_apply I X v.1.proj)
    have hheq : HEq (mfderiv I I (RiemannianIsometry.refl I X) v.1.proj v.1.2)
        (mfderiv I I id v.1.proj v.1.2) := by
      rw [show (⇑(RiemannianIsometry.refl I X) : X → X) = id from
        funext (RiemannianIsometry.refl_apply I X)]
    exact hheq.trans (heq_of_eq (by rw [mfderiv_id]; rfl))) ξ

theorem visualBoundaryHomeomorph_symm (Φ : RiemannianIsometry I J X Y) :
    (RiemannianIsometry.visualBoundaryHomeomorph Φ).symm =
      RiemannianIsometry.visualBoundaryHomeomorph Φ.symm := Homeomorph.ext fun η ↦
  VisualBoundary.ind (fun w ↦ (RiemannianIsometry.visualBoundaryHomeomorph Φ).injective <| by
    simp only [Homeomorph.apply_symm_apply, visualBoundaryHomeomorph_futureEndpoint]
    have h1 : (RiemannianIsometry.visualBoundaryHomeomorph Φ)
        (futureEndpoint I X (unitTangentPush Φ.symm w)) =
        futureEndpoint J Y (unitTangentPush Φ (unitTangentPush Φ.symm w)) :=
      visualBoundaryHomeomorph_futureEndpoint Φ _
    rw [show unitTangentPush Φ (unitTangentPush Φ.symm w) = w by
      simpa only [Φ.symm_symm] using unitTangentPush_symm_apply Φ.symm w] at h1
    exact h1.symm) η

theorem visualBoundaryHomeomorph_trans
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''} [K.Boundaryless]
    {Z : Type*} [MetricSpace Z] [ChartedSpace H'' Z] [IsManifold K ∞ Z]
    [RiemannianBundle (fun z : Z ↦ TangentSpace K z)]
    [IsContMDiffRiemannianBundle K ∞ G (fun z : Z ↦ TangentSpace K z)]
    [IsRiemannianManifold K Z]
    (Φ : RiemannianIsometry I J X Y) (Ψ : RiemannianIsometry J K Y Z) :
    RiemannianIsometry.visualBoundaryHomeomorph (Φ.trans Ψ) =
      (RiemannianIsometry.visualBoundaryHomeomorph Φ).trans
        (RiemannianIsometry.visualBoundaryHomeomorph Ψ) := Homeomorph.ext fun ξ ↦
  VisualBoundary.ind (fun v ↦ by
    simp only [Homeomorph.trans_apply, visualBoundaryHomeomorph_futureEndpoint]
    congr 1; apply Subtype.ext; apply TotalSpace.ext (Φ.trans_apply Ψ v.1.proj)
    have hheq : HEq (mfderiv I K (Φ.trans Ψ) v.1.proj v.1.2)
        (mfderiv I K (Ψ ∘ Φ) v.1.proj v.1.2) := by
      rw [show (⇑(Φ.trans Ψ) : X → Z) = ⇑Ψ ∘ ⇑Φ from funext (Φ.trans_apply Ψ)]
    exact hheq.trans (heq_of_eq (mfderiv_comp_apply v.1.proj
      (Ψ.mdifferentiableAt (Φ v.1.proj)) (Φ.mdifferentiableAt v.1.proj) v.1.2))) ξ

/-- **Equivariance of `visualRayDir` under smooth Riemannian isometries.** -/
theorem mfderiv_visualRayDir [SimplyConnectedSpace X] [CompleteSpace X]
    [SimplyConnectedSpace Y] [CompleteSpace Y]
    (Φ : RiemannianIsometry I J X Y) (hKX : HasNonposSectionalCurvature I X)
    (hKY : HasNonposSectionalCurvature J Y) (p : X) (ξ : VisualBoundary I X) :
    mfderiv I J Φ p (visualRayDir hKX p ξ) =
      visualRayDir hKY (Φ p) (RiemannianIsometry.visualBoundaryHomeomorph Φ ξ) := by
  have hfut : futureEndpoint J Y (unitTangentPush Φ (visualRayUnitTangent hKX p ξ)) =
      RiemannianIsometry.visualBoundaryHomeomorph Φ ξ :=
    (visualBoundaryHomeomorph_futureEndpoint Φ (visualRayUnitTangent hKX p ξ)).symm.trans
      (congrArg (RiemannianIsometry.visualBoundaryHomeomorph Φ)
        (futureEndpoint_visualRayUnitTangent hKX p ξ))
  have hproj : (unitTangentPush Φ (visualRayUnitTangent hKX p ξ)).1.proj = Φ p := rfl
  have hdir := visualRayDir_futureEndpoint_of_proj_eq hKY hproj
  rw [hfut, eq_of_heq (TauCeti.heq_tangentSpaceCast hproj _)] at hdir; exact hdir.symm

/-- **Equivariance of `visualRay` under smooth Riemannian isometries.** -/
theorem visualRay_map [SimplyConnectedSpace X] [CompleteSpace X]
    [SimplyConnectedSpace Y] [CompleteSpace Y]
    (Φ : RiemannianIsometry I J X Y) (hKX : HasNonposSectionalCurvature I X)
    (hKY : HasNonposSectionalCurvature J Y) (p : X) (ξ : VisualBoundary I X) (t : ℝ) :
    visualRay hKY (Φ p) (RiemannianIsometry.visualBoundaryHomeomorph Φ ξ) t =
      Φ (visualRay hKX p ξ t) := by
  rw [visualRay_def, visualRay_def, ← mfderiv_visualRayDir Φ hKX hKY p ξ,
    Φ.maximalGeodesic_mfderiv]

end IsometryEquivariance


end Riemannian

end
