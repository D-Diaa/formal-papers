/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.JumpCalculus
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.Distribution.LineDeriv
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Planar Spacetime Wave Operator, Retarded Neumann Green's Functions, and Polygonal Cones

Foundational definitions and standard Lean axioms algebraic/topological APIs for two-dimensional
exterior
Neumann wave scattering by strictly convex polygonal obstacles: planar Euclidean spacetime
`Spacetime2`, the distributional planar d'Alembertian `waveOp2Dist` and spacetime impulse
`diracSpacetime2`, pointwise consistency off Lebesgue-null sets (`IsPointwiseConsistentOn`),
positive-time test-function smearing (`temporalSmear`), variational retarded homogeneous Neumann
Green's functions (`IsRetardedNeumannWaveGreen`), strictly convex counter-clockwise planar polygons
(`IsPlanarConvexPolygon`), smooth counter-clockwise sector angles (`ccwSectorAngle`), edge mirror
reflections (`planarEdgeMirror`), grazing-ray avoidance (`HasNoPlanarGrazingRay`), and the
Cheeger–Taylor primary diffracted wave (`cheegerTaylorPrincipal`, `cheegerTaylorVertexWave`) on
admissible post-geometric spacetime cylinders (`IsPostGeometricCylinder`).

## Main declarations

* `PDE.CornerDiffraction.Spacetime2`, `PDE.CornerDiffraction.spacetime2BasisSpatial`,
  `PDE.CornerDiffraction.spacetime2BasisTime`, `PDE.CornerDiffraction.spacetimeCylinder2`,
  `PDE.CornerDiffraction.spacetimeBox2`: planar Euclidean spacetime and open spacetime cylinders
  and boxes.
* `PDE.CornerDiffraction.waveOp2Dist`, `PDE.CornerDiffraction.diracSpacetime2`,
  `PDE.CornerDiffraction.neumannWaveDist`: distributional planar d'Alembertian, point-source Dirac
  impulse, and `L¹_loc`-induced spacetime distribution.
* `PDE.CornerDiffraction.posTimeOpens`, `PDE.CornerDiffraction.IsPointwiseConsistentOn`,
  `PDE.CornerDiffraction.IsPointwiseConsistentOn.eq_of_ae_eq_continuousOn`,
  `PDE.CornerDiffraction.isPointwiseConsistentOn_of_continuousOn_of_unbounded`,
  `PDE.CornerDiffraction.temporalSmear`, `PDE.CornerDiffraction.IsRetardedNeumannWaveGreen`:
  pointwise consistency and the variational retarded Neumann Green's function formulation.
* `PDE.CornerDiffraction.planarCross`, `PDE.CornerDiffraction.IsPlanarConvexPolygon`,
  `PDE.CornerDiffraction.planarPolygonHull`, `PDE.CornerDiffraction.planarPolygonExterior`,
  `PDE.CornerDiffraction.planarVertexAngle`, `PDE.CornerDiffraction.planarVertexOpening`,
  `PDE.CornerDiffraction.euclToComplex2`, `PDE.CornerDiffraction.ccwSectorAngle`,
  `PDE.CornerDiffraction.euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle`,
  `PDE.CornerDiffraction.planarPrevEdgeAngle`, `PDE.CornerDiffraction.planarSourceAngle`,
  `PDE.CornerDiffraction.planarReceiverAngle`, `PDE.CornerDiffraction.planarOutwardNormalVec`,
  `PDE.CornerDiffraction.planarEdgeMirror`, `PDE.CornerDiffraction.IsPlanarGrazingRay`,
  `PDE.CornerDiffraction.HasNoPlanarGrazingRay`: planar convex polygon geometry, intrinsic
  exterior polar angles, mirror images, and grazing rays.
* `PDE.CornerDiffraction.cheegerTaylorFactor`, `PDE.CornerDiffraction.cheegerTaylorCoeff`,
  `PDE.CornerDiffraction.cheegerTaylorPrincipal`,
  `PDE.CornerDiffraction.cheegerTaylorVertexWave`,
  `PDE.CornerDiffraction.planarVisibleVertices`,
  `PDE.CornerDiffraction.IsPostGeometricCylinder`: Cheeger–Taylor angular factor, principal
  diffracted wave, and admissible post-geometric observation cylinders.
-/

@[expose] public section

noncomputable section

open Complex Distribution Filter Function LineDeriv MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace PDE.CornerDiffraction

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar Euclidean spacetime and distributional wave operator -/

section SpacetimeWaveOperator

/-- Two-dimensional Euclidean spacetime `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)` carrying the
canonical product inner product `⟪(x, t), (y, s)⟫ = ⟪x, y⟫ + t * s`. -/
abbrev Spacetime2 : Type := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)

/-- The `i`-th spatial coordinate unit vector `(e_i, 0)` in `Spacetime2`. -/
def spacetime2BasisSpatial (i : Fin 2) : Spacetime2 :=
  toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))

/-- The temporal unit vector `(0, 1)` in `Spacetime2`. -/
def spacetime2BasisTime : Spacetime2 :=
  toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))

theorem spacetime2BasisSpatial_def (i : Fin 2) :
    spacetime2BasisSpatial i = toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) := rfl

theorem spacetime2BasisTime_def :
    spacetime2BasisTime = toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := rfl

@[simp, grind =]
theorem spacetime2BasisSpatial_fst (i : Fin 2) :
    (spacetime2BasisSpatial i).fst = EuclideanSpace.single i (1 : ℝ) := rfl

@[simp, grind =]
theorem spacetime2BasisSpatial_snd (i : Fin 2) :
    (spacetime2BasisSpatial i).snd = 0 := rfl

@[simp, grind =]
theorem spacetime2BasisTime_fst : spacetime2BasisTime.fst = 0 := rfl

@[simp, grind =]
theorem spacetime2BasisTime_snd : spacetime2BasisTime.snd = 1 := rfl

/-- Inner product with the `i`-th spatial basis vector extracts the `i`-th spatial coordinate. -/
@[grind =]
theorem inner_spacetime2BasisSpatial (i : Fin 2) (q : Spacetime2) :
    ⟪spacetime2BasisSpatial i, q⟫ = q.fst i := by
  rw [WithLp.prod_inner_apply]
  simp [spacetime2BasisSpatial, EuclideanSpace.inner_single_left]

/-- Inner product with the temporal basis vector extracts the time coordinate. -/
@[grind =]
theorem inner_spacetime2BasisTime (q : Spacetime2) :
    ⟪spacetime2BasisTime, q⟫ = q.snd := by
  rw [WithLp.prod_inner_apply]
  simp [spacetime2BasisTime]

/-- The open spacetime cylinder `Ω × ℝ ⊆ Spacetime2` over an open spatial domain `Ω ⊆ ℝ²`. -/
def spacetimeCylinder2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Opens Spacetime2 :=
  ⟨{z : Spacetime2 | z.fst ∈ Ω},
    Ω.isOpen.preimage (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).continuous⟩

theorem spacetimeCylinder2_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (spacetimeCylinder2 Ω : Set Spacetime2) = {z : Spacetime2 | z.fst ∈ Ω} := rfl

@[simp, grind =]
theorem mem_spacetimeCylinder2_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {z : Spacetime2} :
    z ∈ spacetimeCylinder2 Ω ↔ z.fst ∈ Ω := Iff.rfl

@[simp]
theorem spacetimeCylinder2_top :
    spacetimeCylinder2 (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  ext z; simp

/-- The open spacetime box `U × (t₁, t₂) ⊆ Spacetime2` over an open spatial subset `U ⊆ ℝ²` and
time interval `(t₁, t₂)`. -/
def spacetimeBox2 {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (t₁ t₂ : ℝ) :
    Opens Spacetime2 :=
  ⟨{z : Spacetime2 | z.fst ∈ U ∧ z.snd ∈ Set.Ioo t₁ t₂},
    (hU.preimage (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).continuous).inter
      (isOpen_Ioo.preimage (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).continuous)⟩

theorem spacetimeBox2_def {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (t₁ t₂ : ℝ) :
    (spacetimeBox2 hU t₁ t₂ : Set Spacetime2) =
      {z : Spacetime2 | z.fst ∈ U ∧ z.snd ∈ Set.Ioo t₁ t₂} := rfl

@[simp, grind =]
theorem mem_spacetimeBox2_iff {U : Set (EuclideanSpace ℝ (Fin 2))} {hU : IsOpen U}
    {t₁ t₂ : ℝ} {z : Spacetime2} :
    z ∈ spacetimeBox2 hU t₁ t₂ ↔ z.fst ∈ U ∧ z.snd ∈ Set.Ioo t₁ t₂ := Iff.rfl

/-- Inclusion of `spacetimeBox2 hU t₁ t₂` in `spacetimeCylinder2 Ω` when `U ⊆ Ω`. -/
theorem spacetimeBox2_le_spacetimeCylinder2 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hsub : U ⊆ Ω) (t₁ t₂ : ℝ) :
    spacetimeBox2 hU t₁ t₂ ≤ spacetimeCylinder2 Ω :=
  fun _ hz ↦ hsub hz.1

/-- Distributional planar d'Alembertian `□ T = ∂_t^2 T - ∑_{i=0}^1 ∂_{x_i}^2 T` on any open subset
`𝒲 ⊆ Spacetime2`. -/
def waveOp2Dist {𝒲 : Opens Spacetime2} (T : 𝓓'(𝒲, ℂ)) : 𝓓'(𝒲, ℂ) :=
  ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} T) -
    ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} T)

theorem waveOp2Dist_def {𝒲 : Opens Spacetime2} (T : 𝓓'(𝒲, ℂ)) :
    waveOp2Dist T =
      ∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} T) -
        ∑ i : Fin 2, ∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} T) := rfl

@[simp]
theorem waveOp2Dist_zero (𝒲 : Opens Spacetime2) :
    waveOp2Dist (0 : 𝓓'(𝒲, ℂ)) = 0 := by
  simp [waveOp2Dist]

@[simp]
theorem waveOp2Dist_add {𝒲 : Opens Spacetime2} (T S : 𝓓'(𝒲, ℂ)) :
    waveOp2Dist (T + S) = waveOp2Dist T + waveOp2Dist S := by
  ext φ
  simp only [waveOp2Dist_def, lineDerivOp_add, add_apply, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_add_distrib]
  abel

@[simp]
theorem waveOp2Dist_smul {𝒲 : Opens Spacetime2} (c : ℝ) (T : 𝓓'(𝒲, ℂ)) :
    waveOp2Dist (c • T) = c • waveOp2Dist T := by
  ext φ
  simp only [waveOp2Dist_def, lineDerivOp_smul, smul_apply, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, Complex.real_smul]
  rw [← Finset.mul_sum]
  ring

@[simp]
theorem waveOp2Dist_sub {𝒲 : Opens Spacetime2} (T S : 𝓓'(𝒲, ℂ)) :
    waveOp2Dist (T - S) = waveOp2Dist T - waveOp2Dist S := by
  rw [sub_eq_add_neg, waveOp2Dist_add, ← neg_one_smul ℝ S, waveOp2Dist_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Pairing of `waveOp2Dist T` against a test function `φ` transfers the planar d'Alembertian onto
`φ`. -/
theorem waveOp2Dist_apply {𝒲 : Opens Spacetime2} (T : 𝓓'(𝒲, ℂ)) (φ : 𝓓(𝒲, ℝ)) :
    waveOp2Dist T φ =
      T (∂_{spacetime2BasisTime} (∂_{spacetime2BasisTime} φ)) -
        ∑ i : Fin 2, T (∂_{spacetime2BasisSpatial i} (∂_{spacetime2BasisSpatial i} φ)) := by
  simp [waveOp2Dist_def, lineDerivOp_apply_apply]

/-- Unit spacetime point-source impulse `δ_{(O, 0)}` on `spacetimeCylinder2 Ω`. -/
def diracSpacetime2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (O : EuclideanSpace ℝ (Fin 2)) :
    𝓓'(spacetimeCylinder2 Ω, ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM
    (Distribution.delta (toLp 2 (O, (0 : ℝ))) : 𝓓'(spacetimeCylinder2 Ω, ℝ))

theorem diracSpacetime2_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2)) :
    diracSpacetime2 Ω O =
      Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta (toLp 2 (O, (0 : ℝ))) : 𝓓'(spacetimeCylinder2 Ω, ℝ)) := rfl

@[simp, grind =]
theorem diracSpacetime2_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2)) (φ : 𝓓(spacetimeCylinder2 Ω, ℝ)) :
    diracSpacetime2 Ω O φ = (φ (toLp 2 (O, 0)) : ℂ) := rfl

/-- Complex distribution on `spacetimeCylinder2 Ω` induced by a real-valued spacetime function `u`
against Lebesgue measure. -/
def neumannWaveDist (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : Spacetime2 → ℝ) :
    𝓓'(spacetimeCylinder2 Ω, ℂ) :=
  Distribution.ofFun (spacetimeCylinder2 Ω) (fun z ↦ (u z : ℂ)) MeasureTheory.volume ⊤

theorem neumannWaveDist_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : Spacetime2 → ℝ) :
    neumannWaveDist Ω u =
      Distribution.ofFun (spacetimeCylinder2 Ω) (fun z ↦ (u z : ℂ)) MeasureTheory.volume ⊤ := rfl

/-- Integral evaluation of `neumannWaveDist Ω u` for a locally integrable function `u`. -/
theorem neumannWaveDist_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : Spacetime2 → ℝ}
    (hu : LocallyIntegrableOn u (spacetimeCylinder2 Ω) MeasureTheory.volume)
    (φ : 𝓓(spacetimeCylinder2 Ω, ℝ)) :
    neumannWaveDist Ω u φ = ∫ z : Spacetime2, (φ z : ℂ) * (u z : ℂ) := by
  have huc : LocallyIntegrableOn (fun z : Spacetime2 ↦ (u z : ℂ)) (spacetimeCylinder2 Ω)
      MeasureTheory.volume := Complex.ofRealCLM.locallyIntegrableOn_comp hu
  rw [neumannWaveDist_def, Distribution.ofFun_apply huc]
  simp [Complex.real_smul]

end SpacetimeWaveOperator

/-! ### 2. Pointwise consistency, positive-time smearing, and retarded Neumann Green's functions -/

section RetardedNeumannGreen

/-- The open positive half-line `(0, ∞) ⊆ ℝ` used for temporal test functions avoiding `t = 0`. -/
def posTimeOpens : Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

theorem posTimeOpens_def : (posTimeOpens : Set ℝ) = Set.Ioi (0 : ℝ) := rfl

@[simp, grind =]
theorem mem_posTimeOpens_iff {t : ℝ} : t ∈ posTimeOpens ↔ 0 < t := Iff.rfl

/-- A spacetime function `u : Spacetime2 → ℝ` is pointwise consistent on `spacetimeCylinder2 Ω` if
at every point `z₀ ∈ spacetimeCylinder2 Ω` where `u` agrees Lebesgue-almost-everywhere on an open
neighborhood `V ⊆ spacetimeCylinder2 Ω` with a function `g` continuous on `V`, one has
`u z₀ = g z₀`. This rules out arbitrary modifications on Lebesgue-null receiver curves off singular
wavefronts. -/
def IsPointwiseConsistentOn (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : Spacetime2 → ℝ) : Prop :=
  ∀ z₀ ∈ spacetimeCylinder2 Ω, ∀ V : Set Spacetime2, IsOpen V →
    V ⊆ spacetimeCylinder2 Ω → z₀ ∈ V → ∀ g : Spacetime2 → ℝ,
      ContinuousOn g V → u =ᵐ[MeasureTheory.volume.restrict V] g → u z₀ = g z₀

theorem isPointwiseConsistentOn_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : Spacetime2 → ℝ) :
    IsPointwiseConsistentOn Ω u ↔
      ∀ z₀ ∈ spacetimeCylinder2 Ω, ∀ V : Set Spacetime2, IsOpen V →
        V ⊆ spacetimeCylinder2 Ω → z₀ ∈ V → ∀ g : Spacetime2 → ℝ,
          ContinuousOn g V → u =ᵐ[MeasureTheory.volume.restrict V] g → u z₀ = g z₀ := Iff.rfl

/-- Pointwise evaluation of a pointwise-consistent function on any open subset `V` where it agrees
almost everywhere with a continuous function `g`. -/
theorem IsPointwiseConsistentOn.eq_of_ae_eq_continuousOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u g : Spacetime2 → ℝ} {V : Set Spacetime2}
    (hu : IsPointwiseConsistentOn Ω u) (hV_open : IsOpen V)
    (hV_sub : V ⊆ spacetimeCylinder2 Ω) (hg : ContinuousOn g V)
    (hae : u =ᵐ[MeasureTheory.volume.restrict V] g) {z : Spacetime2} (hz : z ∈ V) :
    u z = g z :=
  hu z (hV_sub hz) V hV_open hV_sub hz g hg hae

/-- Pointwise consistency restricts monotonically to smaller open spatial domains. -/
theorem IsPointwiseConsistentOn.mono {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : Spacetime2 → ℝ} (hsub : Ω₁ ≤ Ω₂) (hu : IsPointwiseConsistentOn Ω₂ u) :
    IsPointwiseConsistentOn Ω₁ u :=
  fun z₀ hz₀ V hVo hVsub hzV g hg hae ↦
    hu z₀ (hsub hz₀) V hVo (hVsub.trans fun _ h ↦ hsub h) hzV g hg hae

/-- Criterion for `IsPointwiseConsistentOn`: if `u` is continuous on `R ∩ spacetimeCylinder2 Ω` for
an open set `R` and exceeds every constant in absolute value on a non-empty open subset of every
neighborhood of each point of `spacetimeCylinder2 Ω \ R`, then `u` is pointwise consistent on
`spacetimeCylinder2 Ω`. -/
theorem isPointwiseConsistentOn_of_continuousOn_of_unbounded
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : Spacetime2 → ℝ} {R : Set Spacetime2}
    (hR_open : IsOpen R)
    (hcont : ContinuousOn u (R ∩ spacetimeCylinder2 Ω))
    (hunb : ∀ z₀ ∈ (spacetimeCylinder2 Ω : Set Spacetime2) \ R, ∀ ε > 0, ∀ M : ℝ,
      ∃ W : Set Spacetime2, IsOpen W ∧ W.Nonempty ∧
        W ⊆ Metric.ball z₀ ε ∩ spacetimeCylinder2 Ω ∧ ∀ z ∈ W, M < |u z|) :
    IsPointwiseConsistentOn Ω u := by
  intro z₀ hz₀ V hVo hVsub hzV g hg hae
  by_cases hzR : z₀ ∈ R
  · let V' := V ∩ R
    have hV'_open : IsOpen V' := hVo.inter hR_open
    have hu_cont : ContinuousOn u V' :=
      hcont.mono fun z hz ↦ ⟨hz.2, hVsub hz.1⟩
    have hg_cont : ContinuousOn g V' := hg.mono inter_subset_left
    have hae' : u =ᵐ[MeasureTheory.volume.restrict V'] g :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hae
    by_contra hne
    let D := {z ∈ V' | u z ≠ g z}
    have hD_sub_V' : D ⊆ V' := fun _ hz ↦ hz.1
    have hD_open : IsOpen D := by
      have : D = {z ∈ V' | (u z - g z) ∈ ({0}ᶜ : Set ℝ)} := by
        ext z; simp [D, sub_eq_zero]
      rw [this]
      exact (hu_cont.sub hg_cont).isOpen_inter_preimage hV'_open isOpen_compl_singleton
    have hD_ne : D.Nonempty := ⟨z₀, ⟨hzV, hzR⟩, hne⟩
    have hmeas_pos : MeasureTheory.volume D ≠ 0 :=
      hD_open.measure_ne_zero MeasureTheory.volume hD_ne
    have hae_D : ∀ᵐ z ∂MeasureTheory.volume, z ∈ D → u z = g z :=
      (ae_restrict_iff' hD_open.measurableSet).mp
        (ae_restrict_of_ae_restrict_of_subset hD_sub_V' hae')
    have hD_ae : ∃ z ∈ D, u z = g z := by
      by_contra hno
      push Not at hno
      have hzero : MeasureTheory.volume D = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hae_D)
        exact fun z hz himp ↦ hno z hz (himp hz)
      exact hmeas_pos hzero
    rcases hD_ae with ⟨z, hzD, heq⟩
    exact hzD.2 heq
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo z₀ hzV
    let K := Metric.closedBall z₀ (ε / 2)
    have hK_sub_ball : K ⊆ Metric.ball z₀ ε :=
      Metric.closedBall_subset_ball (half_lt_self hε)
    have hK_sub_V : K ⊆ V := hK_sub_ball.trans hball
    have hK_comp : IsCompact K := isCompact_closedBall z₀ (ε / 2)
    have hK_ne : K.Nonempty := ⟨z₀, Metric.mem_closedBall_self (half_pos hε).le⟩
    obtain ⟨z_max, _, hmax⟩ :=
      hK_comp.exists_isMaxOn hK_ne (continuous_abs.comp_continuousOn (hg.mono hK_sub_V))
    obtain ⟨W, hWo, hWne, hWsub, hWgt⟩ :=
      hunb z₀ ⟨hz₀, hzR⟩ (ε / 2) (half_pos hε) |g z_max|
    have hW_sub_K : W ⊆ K :=
      (hWsub.trans inter_subset_left).trans Metric.ball_subset_closedBall
    have hW_sub_V : W ⊆ V := hW_sub_K.trans hK_sub_V
    have hae_W : ∀ᵐ z ∂MeasureTheory.volume, z ∈ W → u z = g z :=
      (ae_restrict_iff' hWo.measurableSet).mp
        (ae_restrict_of_ae_restrict_of_subset hW_sub_V hae)
    have hmeas_pos : MeasureTheory.volume W ≠ 0 := hWo.measure_ne_zero MeasureTheory.volume hWne
    obtain ⟨z₁, hz₁W, heq₁⟩ : ∃ z₁ ∈ W, u z₁ = g z₁ := by
      by_contra hno
      push Not at hno
      have hzero : MeasureTheory.volume W = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hae_W)
        exact fun z hz himp ↦ hno z hz (himp hz)
      exact hmeas_pos hzero
    have hlt : |g z_max| < |g z₁| := heq₁ ▸ hWgt z₁ hz₁W
    have hle : |g z₁| ≤ |g z_max| := hmax (hW_sub_K hz₁W)
    exact (lt_irrefl _ (hlt.trans_le hle)).elim

/-- Spatial smearing `u_η(x) = ∫_{ℝ} η(t) u(x, t) dt` of a spacetime function `u` against a
positive-time test function `η ∈ 𝓓((0, ∞), ℝ)`. -/
def temporalSmear (η : 𝓓(posTimeOpens, ℝ)) (u : Spacetime2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t : ℝ, η t * u (toLp 2 (x, t))

theorem temporalSmear_def (η : 𝓓(posTimeOpens, ℝ)) (u : Spacetime2 → ℝ) :
    temporalSmear η u = fun x ↦ ∫ t : ℝ, η t * u (toLp 2 (x, t)) := rfl

@[simp, grind =]
theorem temporalSmear_apply (η : 𝓓(posTimeOpens, ℝ)) (u : Spacetime2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    temporalSmear η u x = ∫ t : ℝ, η t * u (toLp 2 (x, t)) := rfl

/-- Variational retarded homogeneous Neumann wave Green's function on an open domain `Ω ⊆ ℝ²` with
source `O`: `u` is locally integrable and pointwise consistent on `Ω × ℝ`, vanishes outside the
forward light cone (`t < ‖x - O‖`), satisfies `□ u = δ_{(O, 0)}` in `𝓓'(Ω × ℝ, ℂ)`, and its
positive-time smearings `u_η` lift to `W^{1,2}(Ω)` and satisfy the homogeneous Neumann variational
pairing `∫_Ω ⟪∇w_η, ∇ψ⟫ dx + ∫_Ω u_{η''} ψ dx = 0` for all `ψ ∈ W^{1,2}(Ω)`. -/
def IsRetardedNeumannWaveGreen (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2)) (u : Spacetime2 → ℝ) : Prop :=
  LocallyIntegrableOn u (spacetimeCylinder2 Ω) MeasureTheory.volume ∧
    IsPointwiseConsistentOn Ω u ∧
    (∀ x ∈ Ω, ∀ t : ℝ, t < ‖x - O‖ → u (toLp 2 (x, t)) = 0) ∧
    waveOp2Dist (neumannWaveDist Ω u) = diracSpacetime2 Ω O ∧
    ∀ η : 𝓓(posTimeOpens, ℝ),
      MeasureTheory.MemLp (temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) u) 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ w : W1p MeasureTheory.volume Ω 2,
        (W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[MeasureTheory.volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin 2)))] temporalSmear η u ∧
        ∀ ψ : W1p MeasureTheory.volume Ω 2,
          ⟪W1p.gradient w, W1p.gradient ψ⟫ +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) u x * W1p.value ψ x = 0

theorem isRetardedNeumannWaveGreen_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2)) (u : Spacetime2 → ℝ) :
    IsRetardedNeumannWaveGreen Ω O u ↔
      LocallyIntegrableOn u (spacetimeCylinder2 Ω) MeasureTheory.volume ∧
        IsPointwiseConsistentOn Ω u ∧
        (∀ x ∈ Ω, ∀ t : ℝ, t < ‖x - O‖ → u (toLp 2 (x, t)) = 0) ∧
        waveOp2Dist (neumannWaveDist Ω u) = diracSpacetime2 Ω O ∧
        ∀ η : 𝓓(posTimeOpens, ℝ),
          MeasureTheory.MemLp (temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) u) 2
            (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          ∃ w : W1p MeasureTheory.volume Ω 2,
            (W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[MeasureTheory.volume.restrict
              (Ω : Set (EuclideanSpace ℝ (Fin 2)))] temporalSmear η u ∧
            ∀ ψ : W1p MeasureTheory.volume Ω 2,
              ⟪W1p.gradient w, W1p.gradient ψ⟫ +
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
                  temporalSmear (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} η)) u x * W1p.value ψ x = 0 :=
  Iff.rfl

/-- Local integrability extracted from `IsRetardedNeumannWaveGreen`. -/
theorem IsRetardedNeumannWaveGreen.locallyIntegrableOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {O : EuclideanSpace ℝ (Fin 2)} {u : Spacetime2 → ℝ}
    (hu : IsRetardedNeumannWaveGreen Ω O u) :
    LocallyIntegrableOn u (spacetimeCylinder2 Ω) MeasureTheory.volume := hu.1

/-- Pointwise consistency extracted from `IsRetardedNeumannWaveGreen`. -/
theorem IsRetardedNeumannWaveGreen.isPointwiseConsistentOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {O : EuclideanSpace ℝ (Fin 2)} {u : Spacetime2 → ℝ}
    (hu : IsRetardedNeumannWaveGreen Ω O u) :
    IsPointwiseConsistentOn Ω u := hu.2.1

/-- Forward-cone causal vanishing for `t < ‖x - O‖` extracted from `IsRetardedNeumannWaveGreen`. -/
theorem IsRetardedNeumannWaveGreen.eq_zero_of_lt_norm
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {O : EuclideanSpace ℝ (Fin 2)} {u : Spacetime2 → ℝ}
    (hu : IsRetardedNeumannWaveGreen Ω O u) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t < ‖x - O‖) :
    u (toLp 2 (x, t)) = 0 := hu.2.2.1 x hx t ht

/-- Causal vanishing for `t < 0` extracted from `IsRetardedNeumannWaveGreen`. -/
theorem IsRetardedNeumannWaveGreen.eq_zero_of_lt_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {O : EuclideanSpace ℝ (Fin 2)} {u : Spacetime2 → ℝ}
    (hu : IsRetardedNeumannWaveGreen Ω O u) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t < 0) :
    u (toLp 2 (x, t)) = 0 :=
  hu.eq_zero_of_lt_norm hx (ht.trans_le (norm_nonneg _))

/-- Interior distributional point-source wave equation extracted from `IsRetardedNeumannWaveGreen`.
-/
theorem IsRetardedNeumannWaveGreen.waveOp2Dist_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {O : EuclideanSpace ℝ (Fin 2)} {u : Spacetime2 → ℝ}
    (hu : IsRetardedNeumannWaveGreen Ω O u) :
    waveOp2Dist (neumannWaveDist Ω u) = diracSpacetime2 Ω O := hu.2.2.2.1

end RetardedNeumannGreen

/-! ### 3. Planar convex polygons, intrinsic exterior angles, mirror images, and grazing rays -/

section PlanarPolygonGeometry

/-- Oriented two-dimensional determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarCross (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

theorem planarCross_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp, grind =]
theorem planarCross_self (u : EuclideanSpace ℝ (Fin 2)) : planarCross u u = 0 := by
  rw [planarCross_def]; ring

theorem planarCross_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = -planarCross v u := by
  rw [planarCross_def, planarCross_def]; ring

theorem planarCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (u₁ + u₂) v = planarCross u₁ v + planarCross u₂ v := by
  simp only [planarCross_def, PiLp.add_apply]; ring

theorem planarCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (v₁ + v₂) = planarCross u v₁ + planarCross u v₂ := by
  simp only [planarCross_def, PiLp.add_apply]; ring

theorem planarCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (c • u) v = c * planarCross u v := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

theorem planarCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u (c • v) = c * planarCross u v := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

private lemma norm_sq_e2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma inner_e2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Lagrange's identity in `ℝ²`: `⟪u, v⟫² + planarCross(u, v)² = ‖u‖² ‖v‖²`. -/
theorem inner_sq_add_planarCross_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ ^ 2 + planarCross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_e2, planarCross_def, norm_sq_e2 u, norm_sq_e2 v]; ring

/-- Three planar points `a, b, c` are collinear iff `planarCross (b - a) (c - a) = 0`. -/
theorem collinear_triple_iff_planarCross_eq_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      planarCross (b - a) (c - a) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    rcases hv a (by simp) with ⟨ra, ha⟩
    rcases hv b (by simp) with ⟨rb, hb⟩
    rcases hv c (by simp) with ⟨rc, hc⟩
    have hba : b - a = (rb - ra) • v := by
      rw [hb, ha, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
    have hca : c - a = (rc - ra) • v := by
      rw [hc, ha, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
    rw [hba, hca, planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero,
      mul_zero]
  · intro hzero
    by_cases hba : b = a
    · rw [hba]
      have hset : ({a, a, c} : Set E2) = {a, c} := by ext x; simp
      rw [hset]; exact collinear_pair ℝ a c
    · set u := b - a
      set w := c - a
      have hcross : u 0 * w 1 - u 1 * w 0 = 0 := hzero
      have hnorm : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
        rw [← norm_sq_e2 u]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hba))
      have hw : w = (⟪w, u⟫ / ‖u‖ ^ 2) • u := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, inner_e2, norm_sq_e2]
          field_simp [hnorm]; linear_combination -u 1 * hcross
        · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, inner_e2, norm_sq_e2]
          field_simp [hnorm]; linear_combination u 0 * hcross
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, u, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [u]⟩
      · exact ⟨⟪w, u⟫ / ‖u‖ ^ 2, by rw [← hw, vadd_eq_add]; simp [w]⟩

/-- A cyclically indexed vertex family `P : Fin M → ℝ²` defines a strictly convex counter-clockwise
polygon if `M ≥ 3`, `P` is injective, and every directed edge `P j → P (j + 1)` keeps all remaining
vertices strictly in its open left half-plane. -/
def IsPlanarConvexPolygon {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2)) : Prop :=
  3 ≤ M ∧ Function.Injective P ∧
    ∀ j k : Fin M, k ≠ j → k ≠ j + 1 → 0 < planarCross (P (j + 1) - P j) (P k - P j)

@[simp, grind =]
theorem isPlanarConvexPolygon_iff {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsPlanarConvexPolygon P ↔
      3 ≤ M ∧ Function.Injective P ∧
        ∀ j k : Fin M, k ≠ j → k ≠ j + 1 → 0 < planarCross (P (j + 1) - P j) (P k - P j) :=
  Iff.rfl

/-- Compact convex polygonal obstacle body `K = conv(range P) ⊆ ℝ²`. -/
def planarPolygonHull {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range P)

theorem planarPolygonHull_def {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    planarPolygonHull P = convexHull ℝ (Set.range P) := rfl

/-- Compactness of `planarPolygonHull P`. -/
theorem isCompact_planarPolygonHull {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsCompact (planarPolygonHull P) :=
  (Set.finite_range P).isCompact_convexHull ℝ

/-- Every vertex `P j` belongs to `planarPolygonHull P`. -/
theorem vertex_mem_planarPolygonHull {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) :
    P j ∈ planarPolygonHull P :=
  subset_convexHull ℝ (Set.range P) ⟨j, rfl⟩

/-- Open exterior domain `Ω_P = ℝ² \ conv(range P)` of a planar polygon `P`. -/
def planarPolygonExterior {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(planarPolygonHull P)ᶜ, (isCompact_planarPolygonHull P).isClosed.isOpen_compl⟩

theorem planarPolygonExterior_def {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (planarPolygonExterior P : Set (EuclideanSpace ℝ (Fin 2))) = (planarPolygonHull P)ᶜ := rfl

@[simp, grind =]
theorem mem_planarPolygonExterior_iff {M : ℕ} {P : Fin M → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarPolygonExterior P ↔ x ∉ planarPolygonHull P := Iff.rfl

/-- No exterior point coincides with a polygon vertex. -/
theorem ne_vertex_of_mem_planarPolygonExterior {M : ℕ} {P : Fin M → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarPolygonExterior P) (j : Fin M) :
    x ≠ P j :=
  fun h ↦ hx (h ▸ vertex_mem_planarPolygonHull P j)

/-- Unoriented Euclidean interior angle at vertex `P j` between `P (j + 1) - P j` and
`P (j - 1) - P j`. -/
def planarVertexAngle {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) : ℝ :=
  InnerProductGeometry.angle (P (j + 1) - P j) (P (j - 1) - P j)

theorem planarVertexAngle_def {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) :
    planarVertexAngle P j =
      InnerProductGeometry.angle (P (j + 1) - P j) (P (j - 1) - P j) := rfl

/-- Exterior corner opening parameter `β_j = 1 - θ_{int, j} / (2π)` at vertex `P j`. -/
def planarVertexOpening {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (j : Fin M) : ℝ :=
  1 - planarVertexAngle P j / (2 * Real.pi)

theorem planarVertexOpening_def {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) :
    planarVertexOpening P j = 1 - planarVertexAngle P j / (2 * Real.pi) := rfl

/-- Canonical real-linear isometric identification `v ↦ v₀ + i v₁` of `EuclideanSpace ℝ (Fin 2)`
with `ℂ`. -/
def euclToComplex2 (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

theorem euclToComplex2_def (v : EuclideanSpace ℝ (Fin 2)) :
    euclToComplex2 v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := rfl

@[simp, grind =]
theorem euclToComplex2_re (v : EuclideanSpace ℝ (Fin 2)) :
    (euclToComplex2 v).re = v 0 := by
  rw [euclToComplex2_def]; simp

@[simp, grind =]
theorem euclToComplex2_im (v : EuclideanSpace ℝ (Fin 2)) :
    (euclToComplex2 v).im = v 1 := by
  rw [euclToComplex2_def]; simp

@[simp]
theorem euclToComplex2_zero : euclToComplex2 0 = 0 := by
  rw [euclToComplex2_def]; simp

theorem euclToComplex2_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    euclToComplex2 (u - v) = euclToComplex2 u - euclToComplex2 v := by
  apply Complex.ext <;> simp

theorem euclToComplex2_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    euclToComplex2 (c • v) = (c : ℂ) * euclToComplex2 v := by
  apply Complex.ext <;> simp

/-- `euclToComplex2` is injective. -/
theorem euclToComplex2_injective : Function.Injective euclToComplex2 := by
  intro u v h; ext i; fin_cases i
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

/-- `euclToComplex2` preserves Euclidean norms. -/
@[simp]
theorem norm_euclToComplex2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖euclToComplex2 v‖ = ‖v‖ := by
  have hsq : ‖euclToComplex2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, euclToComplex2_re, euclToComplex2_im,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq, sq]
  nlinarith [norm_nonneg (euclToComplex2 v), norm_nonneg v]

/-- `euclToComplex2` is continuous. -/
theorem continuous_euclToComplex2 : Continuous euclToComplex2 :=
  (Complex.continuous_ofReal.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).add
    ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (1 : Fin 2)).continuous).mul
      continuous_const)

/-- Intrinsic counter-clockwise polar angle `Θ(y) = π + arg(-((y - P) e^{-iψ})) ∈ (0, 2π]`
measured from a reference ray direction `ψ` around `P`, smooth across the entire open complement of
the closed ray `{P + r (cos ψ, sin ψ) : r ≥ 0}`. -/
def ccwSectorAngle (P : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi + Complex.arg (-(euclToComplex2 (y - P) * Complex.exp (-(ψ : ℂ) * Complex.I)))

theorem ccwSectorAngle_def (P : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ccwSectorAngle P ψ y =
      Real.pi + Complex.arg (-(euclToComplex2 (y - P) * Complex.exp (-(ψ : ℂ) * Complex.I))) := rfl

/-- Exact polar reconstruction of `y - P` from `‖y - P‖` and `ψ + ccwSectorAngle P ψ y`, valid
unconditionally for every `P, ψ, y`. -/
theorem euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle
    (P : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    euclToComplex2 (y - P) =
      (‖y - P‖ : ℂ) * Complex.exp (((ψ + ccwSectorAngle P ψ y : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := -(euclToComplex2 (y - P) * Complex.exp (-(ψ : ℂ) * Complex.I))
  have hnorm_z : ‖z‖ = ‖y - P‖ := by
    simp only [z, norm_neg, norm_mul, norm_euclToComplex2]
    have hexp : ‖Complex.exp (-(ψ : ℂ) * Complex.I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-ψ)
    rw [hexp, mul_one]
  have hexp_split :
      Complex.exp (((ψ + ccwSectorAngle P ψ y : ℝ) : ℂ) * Complex.I) =
        -(Complex.exp ((Complex.arg z : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
    rw [ccwSectorAngle_def]
    have hsum : (((ψ + (Real.pi + Complex.arg z) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I + ((Complex.arg z : ℂ) * Complex.I + (ψ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add, neg_one_mul]
  rw [hexp_split, ← hnorm_z, mul_neg, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I z]
  simp only [z, neg_neg, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
    mul_one]

/-- `ccwSectorAngle P ψ y` always lies in `(0, 2π]`. -/
theorem ccwSectorAngle_mem_Ioc (P : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ccwSectorAngle P ψ y ∈ Set.Ioc 0 (2 * Real.pi) := by
  rw [ccwSectorAngle_def, Set.mem_Ioc]
  exact ⟨by linarith [Complex.neg_pi_lt_arg (-(euclToComplex2 (y - P) *
      Complex.exp (-(ψ : ℂ) * Complex.I)))],
    by linarith [Complex.arg_le_pi (-(euclToComplex2 (y - P) *
      Complex.exp (-(ψ : ℂ) * Complex.I)))]⟩

/-- Continuity of `ccwSectorAngle P ψ` at any point `y ≠ P` where `ccwSectorAngle P ψ y < 2π`. -/
theorem continuousAt_ccwSectorAngle {P : EuclideanSpace ℝ (Fin 2)} {ψ : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hyP : y ≠ P) (hlt : ccwSectorAngle P ψ y < 2 * Real.pi) :
    ContinuousAt (ccwSectorAngle P ψ) y := by
  set f : E2 → ℂ := fun x ↦ -(euclToComplex2 (x - P) * Complex.exp (-(ψ : ℂ) * Complex.I))
  have hf_cont : Continuous f :=
    ((continuous_euclToComplex2.comp (continuous_id.sub continuous_const)).mul continuous_const).neg
  have hz_ne : f y ≠ 0 := by
    have heu : euclToComplex2 (y - P) ≠ 0 := fun h ↦
      hyP (sub_eq_zero.mp (euclToComplex2_injective (h.trans euclToComplex2_zero.symm)))
    exact neg_ne_zero.mpr (mul_ne_zero heu (Complex.exp_ne_zero _))
  have hz_slit : f y ∈ Complex.slitPlane := by
    by_contra hns
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hns
    have hre_lt : (f y).re < 0 :=
      lt_of_le_of_ne hns.1 fun h0 ↦ hz_ne (Complex.ext h0 hns.2)
    have harg_pi : Complex.arg (f y) = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_lt, hns.2⟩
    rw [ccwSectorAngle_def] at hlt
    change Real.pi + Complex.arg (f y) < 2 * Real.pi at hlt
    linarith
  exact continuousAt_const.add ((Complex.continuousAt_arg hz_slit).comp hf_cont.continuousAt)

/-- Direction angle `ψ_j = arg(P_{j-1} - P_j)` of the preceding polygon edge at vertex `P j`. -/
def planarPrevEdgeAngle {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) : ℝ :=
  Complex.arg (euclToComplex2 (P (j - 1) - P j))

theorem planarPrevEdgeAngle_def {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) :
    planarPrevEdgeAngle P j = Complex.arg (euclToComplex2 (P (j - 1) - P j)) := rfl

/-- Intrinsic source polar angle `φ_j = Θ_j(O) ∈ (0, 2π]` at vertex `P j`. -/
def planarSourceAngle {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (j : Fin M) : ℝ :=
  ccwSectorAngle (P j) (planarPrevEdgeAngle P j) O

theorem planarSourceAngle_def {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (j : Fin M) :
    planarSourceAngle P O j = ccwSectorAngle (P j) (planarPrevEdgeAngle P j) O := rfl

/-- Intrinsic receiver polar angle `θ_{1, j}(x) = Θ_j(x) ∈ (0, 2π]` at vertex `P j`. -/
def planarReceiverAngle {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (j : Fin M) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ccwSectorAngle (P j) (planarPrevEdgeAngle P j) x

theorem planarReceiverAngle_def {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (j : Fin M) (x : EuclideanSpace ℝ (Fin 2)) :
    planarReceiverAngle P j x = ccwSectorAngle (P j) (planarPrevEdgeAngle P j) x := rfl

/-- Unnormalized outward normal vector `((P_{e+1} - P_e)_1, -(P_{e+1} - P_e)_0)` to the directed
edge `P e → P (e + 1)` of a counter-clockwise polygon. -/
def planarOutwardNormalVec {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (e : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![(P (e + 1) - P e) 1, -((P (e + 1) - P e) 0)]

theorem planarOutwardNormalVec_def {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) (e : Fin M) :
    planarOutwardNormalVec P e = toLp 2 ![(P (e + 1) - P e) 1, -((P (e + 1) - P e) 0)] := rfl

@[simp, grind =]
theorem inner_planarOutwardNormalVec {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) (e : Fin M) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarOutwardNormalVec P e, v⟫ = -planarCross (P (e + 1) - P e) v := by
  rw [inner_e2, planarOutwardNormalVec_def, planarCross_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

@[simp]
theorem norm_planarOutwardNormalVec_sq {M : ℕ} [NeZero M]
    (P : Fin M → EuclideanSpace ℝ (Fin 2)) (e : Fin M) :
    ‖planarOutwardNormalVec P e‖ ^ 2 = ‖P (e + 1) - P e‖ ^ 2 := by
  rw [norm_sq_e2, norm_sq_e2, planarOutwardNormalVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Mirror reflection `O_e` of a point `O` across the affine line supporting the polygon edge
`[P e, P (e + 1)]`. -/
def planarEdgeMirror {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (e : Fin M) (O : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  O - (2 * ⟪planarOutwardNormalVec P e, O - P e⟫ / ‖P (e + 1) - P e‖ ^ 2) •
    planarOutwardNormalVec P e

theorem planarEdgeMirror_def {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (e : Fin M) (O : EuclideanSpace ℝ (Fin 2)) :
    planarEdgeMirror P e O =
      O - (2 * ⟪planarOutwardNormalVec P e, O - P e⟫ / ‖P (e + 1) - P e‖ ^ 2) •
        planarOutwardNormalVec P e := rfl

/-- Grazing-ray predicate at vertex `P j`: `O` lies on the line extending either polygon edge
incident to `P j`. -/
def IsPlanarGrazingRay {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (j : Fin M) : Prop :=
  Collinear ℝ ({O, P j, P (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∨
    Collinear ℝ ({O, P (j - 1), P j} : Set (EuclideanSpace ℝ (Fin 2)))

@[simp, grind =]
theorem isPlanarGrazingRay_iff {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (j : Fin M) :
    IsPlanarGrazingRay P O j ↔
      Collinear ℝ ({O, P j, P (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∨
        Collinear ℝ ({O, P (j - 1), P j} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Absence of grazing rays at all vertices of `P` from source `O`. -/
def HasNoPlanarGrazingRay {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ j : Fin M, ¬ IsPlanarGrazingRay P O j

@[simp, grind =]
theorem hasNoPlanarGrazingRay_iff {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) :
    HasNoPlanarGrazingRay P O ↔ ∀ j : Fin M, ¬ IsPlanarGrazingRay P O j := Iff.rfl

end PlanarPolygonGeometry

/-! ### 4. Cheeger–Taylor primary diffracted wave and post-geometric cylinders -/

section CheegerTaylorDefs

/-- Cheeger–Taylor angular diffraction factor `S(θ₁; φ, β)` for a wedge of exterior opening angle
`2πβ`, source angle `φ`, and receiver angle `θ₁`. -/
def cheegerTaylorFactor (θ₁ φ β : ℝ) : ℝ :=
  Real.cot ((Real.pi + θ₁ - φ) / (4 * β)) + Real.cot ((Real.pi - θ₁ + φ) / (4 * β)) +
    Real.cot ((Real.pi - θ₁ - φ) / (4 * β)) + Real.cot ((Real.pi + θ₁ + φ) / (4 * β))

theorem cheegerTaylorFactor_def (θ₁ φ β : ℝ) :
    cheegerTaylorFactor θ₁ φ β =
      Real.cot ((Real.pi + θ₁ - φ) / (4 * β)) + Real.cot ((Real.pi - θ₁ + φ) / (4 * β)) +
        Real.cot ((Real.pi - θ₁ - φ) / (4 * β)) + Real.cot ((Real.pi + θ₁ + φ) / (4 * β)) := rfl

/-- Normalized Cheeger–Taylor diffraction coefficient `S(θ₁; φ, β) / (16πβ)`. -/
def cheegerTaylorCoeff (θ₁ φ β : ℝ) : ℝ :=
  cheegerTaylorFactor θ₁ φ β / (16 * Real.pi * β)

theorem cheegerTaylorCoeff_def (θ₁ φ β : ℝ) :
    cheegerTaylorCoeff θ₁ φ β = cheegerTaylorFactor θ₁ φ β / (16 * Real.pi * β) := rfl

/-- Principal part of the Cheeger–Taylor primary diffracted wave
`H(t - r - r₁) * (-(S(θ₁; φ, β) / (16πβ √(r r₁))))`. -/
def cheegerTaylorPrincipal (t r₁ θ₁ r φ β : ℝ) : ℝ :=
  heavisideStep (t - r - r₁) *
    (-(cheegerTaylorFactor θ₁ φ β / (16 * Real.pi * β * Real.sqrt (r * r₁))))

theorem cheegerTaylorPrincipal_def (t r₁ θ₁ r φ β : ℝ) :
    cheegerTaylorPrincipal t r₁ θ₁ r φ β =
      heavisideStep (t - r - r₁) *
        (-(cheegerTaylorFactor θ₁ φ β / (16 * Real.pi * β * Real.sqrt (r * r₁)))) := rfl

@[simp, grind =]
theorem cheegerTaylorPrincipal_of_lt {t r₁ θ₁ r φ β : ℝ} (ht : t < r + r₁) :
    cheegerTaylorPrincipal t r₁ θ₁ r φ β = 0 := by
  rw [cheegerTaylorPrincipal_def, heavisideStep_of_neg (by linarith), zero_mul]

@[simp, grind =]
theorem cheegerTaylorPrincipal_of_ge {t r₁ θ₁ r φ β : ℝ} (ht : r + r₁ ≤ t) :
    cheegerTaylorPrincipal t r₁ θ₁ r φ β =
      -(cheegerTaylorCoeff θ₁ φ β / Real.sqrt (r * r₁)) := by
  rw [cheegerTaylorPrincipal_def, heavisideStep_of_nonneg (by linarith), one_mul,
    cheegerTaylorCoeff_def, div_div]

/-- Primary Cheeger–Taylor diffracted wave `u_{D, j}^{(P, O)}(x, t)` associated with vertex `P j`
of a polygon `P` and source `O`, evaluated in intrinsic exterior angles `planarReceiverAngle` and
`planarSourceAngle`. -/
def cheegerTaylorVertexWave {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (j : Fin M) (z : Spacetime2) : ℝ :=
  cheegerTaylorPrincipal z.snd (dist z.fst (P j)) (planarReceiverAngle P j z.fst)
    (dist O (P j)) (planarSourceAngle P O j) (planarVertexOpening P j)

theorem cheegerTaylorVertexWave_def {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (j : Fin M) (z : Spacetime2) :
    cheegerTaylorVertexWave P O j z =
      cheegerTaylorPrincipal z.snd (dist z.fst (P j)) (planarReceiverAngle P j z.fst)
        (dist O (P j)) (planarSourceAngle P O j) (planarVertexOpening P j) := rfl

@[simp, grind =]
theorem cheegerTaylorVertexWave_of_lt {M : ℕ} [NeZero M] {P : Fin M → EuclideanSpace ℝ (Fin 2)}
    {O : EuclideanSpace ℝ (Fin 2)} {j : Fin M} {z : Spacetime2}
    (ht : z.snd < dist O (P j) + dist z.fst (P j)) :
    cheegerTaylorVertexWave P O j z = 0 := by
  rw [cheegerTaylorVertexWave_def, cheegerTaylorPrincipal_of_lt ht]

@[simp, grind =]
theorem cheegerTaylorVertexWave_of_ge {M : ℕ} [NeZero M] {P : Fin M → EuclideanSpace ℝ (Fin 2)}
    {O : EuclideanSpace ℝ (Fin 2)} {j : Fin M} {z : Spacetime2}
    (ht : dist O (P j) + dist z.fst (P j) ≤ z.snd) :
    cheegerTaylorVertexWave P O j z =
      -(cheegerTaylorCoeff (planarReceiverAngle P j z.fst) (planarSourceAngle P O j)
          (planarVertexOpening P j) /
        Real.sqrt (dist O (P j) * dist z.fst (P j))) := by
  rw [cheegerTaylorVertexWave_def, cheegerTaylorPrincipal_of_ge ht]

/-- Finite set `𝒱(P, O, U)` of polygon vertices simultaneously visible from `O` and from every
receiver point `x ∈ U` inside `planarPolygonExterior P`. -/
def planarVisibleVertices {M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j ↦
    openSegment ℝ (P j) O ⊆ planarPolygonExterior P ∧
      ∀ x ∈ U, openSegment ℝ (P j) x ⊆ planarPolygonExterior P

@[simp, grind =]
theorem mem_planarVisibleVertices_iff {M : ℕ} {P : Fin M → EuclideanSpace ℝ (Fin 2)}
    {O : EuclideanSpace ℝ (Fin 2)} {U : Set (EuclideanSpace ℝ (Fin 2))} {j : Fin M} :
    j ∈ planarVisibleVertices P O U ↔
      openSegment ℝ (P j) O ⊆ planarPolygonExterior P ∧
        ∀ x ∈ U, openSegment ℝ (P j) x ⊆ planarPolygonExterior P := by
  classical
  simp [planarVisibleVertices]

/-- Admissible off-geometric spacetime cylinder `(U, t₁, t₂)` for a planar polygon `P` and
exterior source `O`: `U ⊆ Ω_P` is open with `0 < t₁ < t₂`, visibility of every vertex is uniform on
`U`, the direct wavefront arrives strictly before `t₁`, `U × (t₁, t₂)` avoids every active
illuminated-edge specular reflection wavefront `t = ‖x - planarEdgeMirror P e O‖`, and `U` avoids
all extended polygon edges as well as all direct and specular-reflection shadow boundaries. -/
def IsPostGeometricCylinder {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) (t₁ t₂ : ℝ) : Prop :=
  IsOpen U ∧
    U ⊆ planarPolygonExterior P ∧
    0 < t₁ ∧ t₁ < t₂ ∧
    (∀ j : Fin M,
      (∀ x ∈ U, openSegment ℝ (P j) x ⊆ planarPolygonExterior P) ∨
        (∀ x ∈ U, ¬ openSegment ℝ (P j) x ⊆ planarPolygonExterior P)) ∧
    (∀ x ∈ U, ‖x - O‖ < t₁ ∧
      ∀ e : Fin M, planarCross (P (e + 1) - P e) (O - P e) < 0 →
        (openSegment ℝ (planarEdgeMirror P e O) x ∩ openSegment ℝ (P e) (P (e + 1))).Nonempty →
          ∀ t ∈ Set.Ioo t₁ t₂, t ≠ ‖x - planarEdgeMirror P e O‖) ∧
    ∀ x ∈ U, ∀ j : Fin M,
      ¬ Collinear ℝ ({P j, P (j + 1), x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Collinear ℝ ({P (j - 1), P j, x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Collinear ℝ ({O, P j, x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Collinear ℝ ({planarEdgeMirror P j O, P j, x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ Collinear ℝ ({planarEdgeMirror P (j - 1) O, P j, x} : Set (EuclideanSpace ℝ (Fin 2)))

theorem isPostGeometricCylinder_iff {M : ℕ} [NeZero M] (P : Fin M → EuclideanSpace ℝ (Fin 2))
    (O : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) (t₁ t₂ : ℝ) :
    IsPostGeometricCylinder P O U t₁ t₂ ↔
      IsOpen U ∧
        U ⊆ planarPolygonExterior P ∧
        0 < t₁ ∧ t₁ < t₂ ∧
        (∀ j : Fin M,
          (∀ x ∈ U, openSegment ℝ (P j) x ⊆ planarPolygonExterior P) ∨
            (∀ x ∈ U, ¬ openSegment ℝ (P j) x ⊆ planarPolygonExterior P)) ∧
        (∀ x ∈ U, ‖x - O‖ < t₁ ∧
          ∀ e : Fin M, planarCross (P (e + 1) - P e) (O - P e) < 0 →
            (openSegment ℝ (planarEdgeMirror P e O) x ∩
              openSegment ℝ (P e) (P (e + 1))).Nonempty →
              ∀ t ∈ Set.Ioo t₁ t₂, t ≠ ‖x - planarEdgeMirror P e O‖) ∧
        ∀ x ∈ U, ∀ j : Fin M,
          ¬ Collinear ℝ ({P j, P (j + 1), x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ¬ Collinear ℝ ({P (j - 1), P j, x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ¬ Collinear ℝ ({O, P j, x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ¬ Collinear ℝ ({planarEdgeMirror P j O, P j, x} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ¬ Collinear ℝ ({planarEdgeMirror P (j - 1) O, P j, x} :
              Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Openness of `U` extracted from `IsPostGeometricCylinder`. -/
theorem IsPostGeometricCylinder.isOpen {M : ℕ} [NeZero M] {P : Fin M → E2} {O : E2} {U : Set E2}
    {t₁ t₂ : ℝ} (h : IsPostGeometricCylinder P O U t₁ t₂) : IsOpen U := h.1

/-- Exterior inclusion `U ⊆ planarPolygonExterior P` extracted from `IsPostGeometricCylinder`. -/
theorem IsPostGeometricCylinder.subset_exterior {M : ℕ} [NeZero M] {P : Fin M → E2} {O : E2}
    {U : Set E2} {t₁ t₂ : ℝ} (h : IsPostGeometricCylinder P O U t₁ t₂) :
    U ⊆ planarPolygonExterior P := h.2.1

end CheegerTaylorDefs
end PDE.CornerDiffraction
end
