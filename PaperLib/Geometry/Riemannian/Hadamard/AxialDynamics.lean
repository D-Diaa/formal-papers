/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Hadamard.CoveringDynamics
public import PaperLib.Geometry.Riemannian.Hadamard.Visibility

import PaperLib.Geometry.Riemannian.Hadamard.HyperbolicTrig
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Topology.Homeomorph.FixedPoint

/-!
# Axial Deck Transformations, North–South Dynamics, Preissmann's Theorem, and Visual Caps

Deck actions on `VisualBoundary I X`, geodesic axes `Riemannian.IsDeckAxis`, uniqueness and
North–South dynamics under `K ≤ -κ₁² < 0`, Preissmann's theorem on `axisStabilizer`, visual caps
`Riemannian.futureCap`/`pastCap`, and the Brouwer axis criterion, under standard Lean axioms.

## Main declarations

* `Riemannian.deckVisualBoundaryHomeomorph`: deck action on `VisualBoundary I X`, rays, angles.
* `Riemannian.IsDeckAxis`, `Riemannian.axisStabilizer`: axes, uniqueness, North–South dynamics,
  and Preissmann's theorem (`nonempty_mulEquiv_multiplicative_int_axisStabilizer`).
* `Riemannian.futureCap`, `Riemannian.pastCap`, `Riemannian.futureCapHomeomorphClosedBall`,
  `Riemannian.exists_fixedPt_futureCap`, `Riemannian.exists_isDeckAxis_of_mapsTo_caps`,
  `Riemannian.futureCap_pastCap_not_disjoint_pi_div_two`, `Riemannian.circle_isDeckAxis_witness`.

## Source correspondence (`AxialDynamics.tex`, `\label{sec:axd-axial-dynamics}`)

`\label{def:axd-deck-boundary}`, `\label{thm:axd-deck-boundary}`, `\label{def:axd-is-deck-axis}`,
`\label{thm:axd-axis-properties}`, `\label{thm:axd-north-south}`, `\label{thm:axd-preissmann}`,
`\label{def:axd-visual-caps}`, `\label{thm:axd-cap-homeomorph-brouwer}`,
`\label{thm:axd-brouwer-axis}`, `\label{prop:axd-sharpness}`.
-/

public noncomputable section

open Bundle Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology

namespace Riemannian

/-! ### 1. Deck Transformation Action on `VisualBoundary` -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]

section DeckVisualBoundary

variable [IsRiemannianManifold I X] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- Homeomorphism of `VisualBoundary I X` induced by a deck transformation `γ : deck pr`. -/
def deckVisualBoundaryHomeomorph {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) : VisualBoundary I X ≃ₜ VisualBoundary I X :=
  RiemannianIsometry.visualBoundaryHomeomorph (deckRiemannianIsometry hloc γ)

/-- Definitional formula for `deckVisualBoundaryHomeomorph`. -/
theorem deckVisualBoundaryHomeomorph_def {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) : deckVisualBoundaryHomeomorph hloc γ =
      RiemannianIsometry.visualBoundaryHomeomorph (deckRiemannianIsometry hloc γ) := by rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] in
private theorem deckUnitTangentMap_mk_eq {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (v : UnitTangentBundle I X) :
    (⟨TotalSpace.mk' E (deckRiemannianIsometry hloc γ v.1.proj)
        (mfderiv I I (deckRiemannianIsometry hloc γ) v.1.proj v.1.2),
      (mem_unitTangentSet_iff I X).mpr (by rw [(deckRiemannianIsometry hloc γ).norm_mfderiv,
        (mem_unitTangentSet_iff I X).mp v.2])⟩ : UnitTangentBundle I X) =
      deckUnitTangentMap hloc γ v :=
  Subtype.ext (TotalSpace.ext ((deckRiemannianIsometry_apply hloc γ v.1.proj).trans
    (deckUnitTangentMap_proj hloc γ v).symm) (by rw [deckUnitTangentMap_snd]; rfl))

@[simp] theorem deckVisualBoundaryHomeomorph_futureEndpoint {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (v : UnitTangentBundle I X) :
    deckVisualBoundaryHomeomorph hloc γ (futureEndpoint I X v) =
      futureEndpoint I X (deckUnitTangentMap hloc γ v) := by
  rw [deckVisualBoundaryHomeomorph_def, visualBoundaryHomeomorph_futureEndpoint,
    deckUnitTangentMap_mk_eq]

@[simp] theorem deckVisualBoundaryHomeomorph_pastEndpoint {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (v : UnitTangentBundle I X) :
    deckVisualBoundaryHomeomorph hloc γ (pastEndpoint I X v) =
      pastEndpoint I X (deckUnitTangentMap hloc γ v) := by
  rw [deckVisualBoundaryHomeomorph_def, visualBoundaryHomeomorph_pastEndpoint,
    deckUnitTangentMap_mk_eq]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] in
private theorem deckUnitTangentMap_mul_apply {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ₁ γ₂ : deck pr) (v : UnitTangentBundle I X) :
    deckUnitTangentMap hloc (γ₁ * γ₂) v =
      deckUnitTangentMap hloc γ₁ (deckUnitTangentMap hloc γ₂ v) := by
  let Φ₁ := deckRiemannianIsometry hloc γ₁; let Φ₂ := deckRiemannianIsometry hloc γ₂
  refine Subtype.ext (TotalSpace.ext (by simp only [deckUnitTangentMap_proj, mul_smul]) ?_)
  have hgen : ∀ q : X, q = Φ₂ v.1.proj → ∀ w : TangentSpace I q,
      HEq w (mfderiv I I Φ₂ v.1.proj v.1.2) → HEq (mfderiv I I Φ₁ (Φ₂ v.1.proj)
        (mfderiv I I Φ₂ v.1.proj v.1.2)) (mfderiv I I Φ₁ q w) := by
    rintro q rfl w hw; rw [eq_of_heq hw]
  rw [deckUnitTangentMap_snd, deckUnitTangentMap_snd]
  exact (show HEq (mfderiv I I (deckRiemannianIsometry hloc (γ₁ * γ₂)) v.1.proj v.1.2)
      (mfderiv I I (Φ₁ ∘ Φ₂) v.1.proj v.1.2) by
        rw [show (deckRiemannianIsometry hloc (γ₁ * γ₂) : X → X) = Φ₁ ∘ Φ₂ from funext fun _ ↦ by
          simp only [Function.comp_apply, deckRiemannianIsometry_apply, Φ₁, Φ₂, mul_smul]]).trans
    ((heq_of_eq (mfderiv_comp_apply v.1.proj (Φ₁.mdifferentiableAt (Φ₂ v.1.proj))
      (Φ₂.mdifferentiableAt v.1.proj) v.1.2)).trans (hgen _ (by rw [deckUnitTangentMap_proj,
        deckRiemannianIsometry_apply]) _ (heq_of_eq (deckUnitTangentMap_snd hloc γ₂ v))))

@[simp] theorem deckVisualBoundaryHomeomorph_one {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) :
    deckVisualBoundaryHomeomorph hloc 1 = Homeomorph.refl (VisualBoundary I X) := by
  ext ξ; refine VisualBoundary.ind (fun v ↦ ?_) ξ
  rw [deckVisualBoundaryHomeomorph_futureEndpoint, Homeomorph.refl_apply]
  have hv : deckUnitTangentMap hloc (1 : deck pr) v = v := by
    refine Subtype.ext (TotalSpace.ext (by rw [deckUnitTangentMap_proj, one_smul]) ?_)
    rw [deckUnitTangentMap_snd]
    exact (show HEq (mfderiv I I (deckRiemannianIsometry hloc 1) v.1.proj v.1.2)
      (mfderiv I I id v.1.proj v.1.2) by
        rw [show (deckRiemannianIsometry hloc (1 : deck pr) : X → X) = id from funext fun _ ↦ by
          rw [deckRiemannianIsometry_apply, one_smul]; rfl]).trans
      (heq_of_eq (by rw [mfderiv_id]; rfl))
  rw [hv]; rfl

@[simp] theorem deckVisualBoundaryHomeomorph_mul {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ₁ γ₂ : deck pr) (ξ : VisualBoundary I X) :
    deckVisualBoundaryHomeomorph hloc (γ₁ * γ₂) ξ =
      deckVisualBoundaryHomeomorph hloc γ₁ (deckVisualBoundaryHomeomorph hloc γ₂ ξ) :=
  VisualBoundary.ind (fun v ↦ by
    simp only [deckVisualBoundaryHomeomorph_futureEndpoint, deckUnitTangentMap_mul_apply]) ξ

@[simp] theorem deckVisualBoundaryHomeomorph_inv {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) :
    (deckVisualBoundaryHomeomorph hloc γ).symm = deckVisualBoundaryHomeomorph hloc γ⁻¹ := by
  refine Homeomorph.ext fun ξ ↦ (deckVisualBoundaryHomeomorph hloc γ).injective ?_
  rw [Homeomorph.apply_symm_apply, ← deckVisualBoundaryHomeomorph_mul, mul_inv_cancel,
    deckVisualBoundaryHomeomorph_one]; rfl

/-- Natural-number power equivariance of `deckVisualBoundaryHomeomorph`. -/
theorem deckVisualBoundaryHomeomorph_pow {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (n : ℕ) (ξ : VisualBoundary I X) :
    deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ =
      (deckVisualBoundaryHomeomorph hloc γ)^[n] ξ := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ', deckVisualBoundaryHomeomorph_mul, ih, Function.iterate_succ_apply']

/-- Integer-power equivariance of `deckVisualBoundaryHomeomorph` in `Equiv.Perm`. -/
theorem deckVisualBoundaryHomeomorph_zpow {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (n : ℤ) (ξ : VisualBoundary I X) :
    deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ =
      ((deckVisualBoundaryHomeomorph hloc γ).toEquiv ^ n) ξ := by
  let φ : deck pr →* Equiv.Perm (VisualBoundary I X) :=
    { toFun := fun g ↦ (deckVisualBoundaryHomeomorph hloc g).toEquiv,
      map_one' := Equiv.ext fun _ ↦ by simp,
      map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply] }
  exact congrArg (fun e : Equiv.Perm (VisualBoundary I X) ↦ e ξ) (map_zpow φ γ n)

/-- Deck equivariance of unit-speed visual rays `visualRay`. -/
theorem visualRay_deck [SimplyConnectedSpace X] [CompleteSpace X] {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (hK : HasNonposSectionalCurvature I X)
    (γ : deck pr) (p : X) (ξ : VisualBoundary I X) (t : ℝ) :
    visualRay hK (γ • p) (deckVisualBoundaryHomeomorph hloc γ ξ) t = γ • visualRay hK p ξ t := by
  simpa only [deckVisualBoundaryHomeomorph_def, deckRiemannianIsometry_apply] using
    visualRay_map (deckRiemannianIsometry hloc γ) hK hK p ξ t

/-- Deck invariance of Hadamard hinge angles `hadamardAngle`. -/
theorem hadamardAngle_deck [SimplyConnectedSpace X] [CompleteSpace X] {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (hK : HasNonposSectionalCurvature I X)
    (γ : deck pr) (p x y : X) :
    hadamardAngle hK (γ • p) (γ • x) (γ • y) = hadamardAngle hK p x y := by
  simpa only [deckRiemannianIsometry_apply] using
    hadamardAngle_map (deckRiemannianIsometry hloc γ) hK hK p x y

private theorem angle_eq_arccos_inner_div {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u v : V) :
    InnerProductGeometry.angle u v = Real.arccos (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := by
  rw [← InnerProductGeometry.cos_angle, Real.arccos_cos (InnerProductGeometry.angle_nonneg u v)
    (InnerProductGeometry.angle_le_pi u v)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X] in
private theorem angle_mfderiv_isometry {Φ : RiemannianIsometry I I X X} {p : X}
    (u v : TangentSpace I p) :
    InnerProductGeometry.angle (mfderiv I I Φ p u) (mfderiv I I Φ p v) =
      InnerProductGeometry.angle u v := by
  rw [angle_eq_arccos_inner_div, angle_eq_arccos_inner_div, Φ.inner_mfderiv, Φ.norm_mfderiv,
    Φ.norm_mfderiv]

/-- Deck invariance of visual angles between initial ray directions. -/
theorem angle_visualRayDir_deck [SimplyConnectedSpace X] [CompleteSpace X] {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (hK : HasNonposSectionalCurvature I X)
    (γ : deck pr) (p : X) (ξ η : VisualBoundary I X) :
    InnerProductGeometry.angle
        (visualRayDir hK (γ • p) (deckVisualBoundaryHomeomorph hloc γ ξ))
        (visualRayDir hK (γ • p) (deckVisualBoundaryHomeomorph hloc γ η)) =
      InnerProductGeometry.angle (visualRayDir hK p ξ) (visualRayDir hK p η) := by
  let Φ := deckRiemannianIsometry hloc γ
  suffices ∀ q : X, Φ p = q → InnerProductGeometry.angle
      (visualRayDir hK q (deckVisualBoundaryHomeomorph hloc γ ξ))
      (visualRayDir hK q (deckVisualBoundaryHomeomorph hloc γ η)) = _ from
    this (γ • p) (deckRiemannianIsometry_apply hloc γ p)
  rintro _ rfl; rw [deckVisualBoundaryHomeomorph_def, ← mfderiv_visualRayDir Φ hK hK p ξ,
    ← mfderiv_visualRayDir Φ hK hK p η, angle_mfderiv_isometry]

end DeckVisualBoundary

/-! ### 2. Axial Geodesics, Uniqueness, North–South Dynamics, and Preissmann's Theorem -/

section AxialGeodesics

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- `IsDeckAxis hloc γ v ℓ` means that the maximal unit-speed geodesic through `v` is an axis of
the deck transformation `γ` with positive translation length `ℓ`. -/
def IsDeckAxis {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (v : UnitTangentBundle I X) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∀ t : ℝ, maximalGeodesic I X v.1.proj v.1.2 (t + ℓ) =
    deckRiemannianIsometry hloc γ (maximalGeodesic I X v.1.proj v.1.2 t)

/-- Definitional formula for `IsDeckAxis`. -/
theorem isDeckAxis_def {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (v : UnitTangentBundle I X) (ℓ : ℝ) :
    IsDeckAxis hloc γ v ℓ = (0 < ℓ ∧ ∀ t : ℝ, maximalGeodesic I X v.1.proj v.1.2 (t + ℓ) =
      γ • maximalGeodesic I X v.1.proj v.1.2 t) := by
  simp only [IsDeckAxis, deckRiemannianIsometry_apply]

/-- The translation period `ℓ` of a deck axis is strictly positive. -/
theorem IsDeckAxis.pos {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr}
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) : 0 < ℓ := h.1

/-- Translation identity along a deck axis. -/
theorem IsDeckAxis.maximalGeodesic_add {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr}
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) (t : ℝ) :
    maximalGeodesic I X v.1.proj v.1.2 (t + ℓ) = γ • maximalGeodesic I X v.1.proj v.1.2 t := by
  simpa only [deckRiemannianIsometry_apply] using h.2 t

/-- Natural-number iterate translation identity along a deck axis. -/
theorem IsDeckAxis.maximalGeodesic_add_nsmul {pr : X → M}
    {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ}
    (h : IsDeckAxis hloc γ v ℓ) (t : ℝ) (n : ℕ) :
    maximalGeodesic I X v.1.proj v.1.2 (t + (n : ℝ) * ℓ) =
      (γ ^ n) • maximalGeodesic I X v.1.proj v.1.2 t := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h.maximalGeodesic_add, ih, pow_succ',
      mul_smul]

/-- Reversing a `γ`-axis yields a `γ⁻¹`-axis with the same translation length. -/
theorem IsDeckAxis.inv_flip {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr}
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) :
    IsDeckAxis hloc γ⁻¹ (flipUnitTangent I X v) ℓ := by
  refine ⟨h.1, fun t ↦ ?_⟩
  have hfl s : maximalGeodesic I X (flipUnitTangent I X v).1.proj (flipUnitTangent I X v).1.2 s =
      maximalGeodesic I X v.1.proj v.1.2 (-s) := by
    rw [flipUnitTangent_val]; exact congrFun (maximalGeodesic_neg v.1.proj v.1.2) s
  have hinv := congrArg (γ⁻¹ • ·) (h.maximalGeodesic_add (-(t + ℓ)))
  rw [show -(t + ℓ) + ℓ = -t by ring, inv_smul_smul] at hinv
  rw [deckRiemannianIsometry_apply, hfl (t + ℓ), hfl t, hinv]

section AxialRiemannian

variable [IsRiemannianManifold I X]

/-- Along a deck axis, advancing the geodesic flow by `ℓ` agrees with
`deckUnitTangentMap hloc γ`. -/
theorem IsDeckAxis.unitGeodesicFlow_eq_deckUnitTangentMap [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr}
    {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) (t : ℝ) :
    unitGeodesicFlow I X (t + ℓ) v = deckUnitTangentMap hloc γ (unitGeodesicFlow I X t v) := by
  rw [← unitTangentDynDist_eq_zero_iff]; refine le_antisymm ?_ (unitTangentDynDist_nonneg _ _)
  rw [unitTangentDynDist_le_iff]; intro s _
  have hgc (q : X) := (completeSpace_iff_isGeodesicallyCompleteAt (I := I) q).mp inferInstance
  have hp (r : ℝ) := congrArg (fun z : UnitTangentBundle I X ↦ z.1.proj)
    (unitGeodesicFlow_add (I := I) (M := X) hgc s r v)
  have hp₁ := hp (t + ℓ); have hp₂ := hp t
  rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, unitGeodesicFlow_val,
    completeGeodesicFlow_proj] at hp₁ hp₂
  let Φ := deckRiemannianIsometry hloc γ; let w := unitGeodesicFlow I X t v
  have h2 : maximalGeodesic I X (deckUnitTangentMap hloc γ w).1.proj
      (deckUnitTangentMap hloc γ w).1.2 s = γ • maximalGeodesic I X w.1.proj w.1.2 s := by
    suffices ∀ q : X, q = Φ w.1.proj → ∀ u : TangentSpace I q,
        HEq u (mfderiv I I Φ w.1.proj w.1.2) →
        maximalGeodesic I X q u s = γ • maximalGeodesic I X w.1.proj w.1.2 s from
      this _ (by rw [deckUnitTangentMap_proj, deckRiemannianIsometry_apply]) _
        (heq_of_eq (deckUnitTangentMap_snd hloc γ _))
    rintro q rfl u hu; rw [eq_of_heq hu, ← comp_maximalGeodesic Φ.isLocalRiemannianIsometry,
      deckRiemannianIsometry_apply]
  rw [← hp₁, h2, ← hp₂, ← add_assoc, h.maximalGeodesic_add (s + t), dist_self]

/-- At `t = 0`, `unitGeodesicFlow I X ℓ v = deckUnitTangentMap hloc γ v`. -/
theorem IsDeckAxis.unitGeodesicFlow_length [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr}
    {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) :
    unitGeodesicFlow I X ℓ v = deckUnitTangentMap hloc γ v := by
  simpa only [zero_add, unitGeodesicFlow_zero] using h.unitGeodesicFlow_eq_deckUnitTangentMap 0

/-- The future ideal endpoint of a `γ`-axis is fixed by `γ`. -/
theorem IsDeckAxis.fixes_futureEndpoint [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr}
    {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) :
    deckVisualBoundaryHomeomorph hloc γ (futureEndpoint I X v) = futureEndpoint I X v := by
  rw [deckVisualBoundaryHomeomorph_futureEndpoint, ← h.unitGeodesicFlow_length,
    futureEndpoint_unitGeodesicFlow]

/-- The past ideal endpoint of a `γ`-axis is fixed by `γ`. -/
theorem IsDeckAxis.fixes_pastEndpoint [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr}
    {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) :
    deckVisualBoundaryHomeomorph hloc γ (pastEndpoint I X v) = pastEndpoint I X v := by
  rw [deckVisualBoundaryHomeomorph_pastEndpoint, ← h.unitGeodesicFlow_length,
    pastEndpoint_unitGeodesicFlow]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] in
private theorem dist_pow_smul_le {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (q : X) (n : ℕ) : dist q ((γ ^ n) • q) ≤ (n : ℝ) * dist q (γ • q) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ', mul_smul, Nat.cast_succ, add_mul, one_mul]
    have htri := dist_triangle q (γ • q) (γ • ((γ ^ n) • q))
    rw [dist_deck_smul hloc γ q ((γ ^ n) • q)] at htri; linarith

private theorem dist_base_maximalGeodesic_unit [SimplyConnectedSpace X] [CompleteSpace X]
    (hK : HasNonposSectionalCurvature I X) (p : X) {u : TangentSpace I p} (hu : ‖u‖ = 1) (t : ℝ) :
    dist p (maximalGeodesic I X p u t) = |t| := by
  simpa only [maximalGeodesic_zero, zero_sub, abs_neg] using
    isIsometricLine_maximalGeodesic_of_unit hK hu 0 t

/-- On a Hadamard manifold `X`, the translation period of any `γ`-axis equals
`deckTranslationLength pr γ`. -/
theorem IsDeckAxis.length_eq_deckTranslationLength [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr}
    (hK : HasNonposSectionalCurvature I X) {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ}
    (h : IsDeckAxis hloc γ v ℓ) : ℓ = deckTranslationLength pr γ := by
  have hv : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  refine le_antisymm ?_ ((deckTranslationLength_le_dist pr γ v.1.proj).trans ?_)
  · have _ : Nonempty X := ⟨v.1.proj⟩; rw [deckTranslationLength_def]
    refine le_ciInf fun q ↦ ?_; by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * dist v.1.proj q) / (ℓ - dist q (γ • q)))
    have hnℓ : (n : ℝ) * ℓ = dist v.1.proj ((γ ^ n) • v.1.proj) := by
      have h0 := h.maximalGeodesic_add_nsmul 0 n; rw [zero_add, maximalGeodesic_zero] at h0
      rw [← h0, dist_base_maximalGeodesic_unit hK v.1.proj hv ((n : ℝ) * ℓ),
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) h.1.le)]
    have h2 := dist_triangle q ((γ ^ n) • q) ((γ ^ n) • v.1.proj)
    rw [dist_deck_smul hloc (γ ^ n) q v.1.proj, dist_comm q v.1.proj] at h2
    have hgt := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
    linarith [dist_triangle v.1.proj q ((γ ^ n) • v.1.proj), dist_pow_smul_le hloc γ q n]
  · have h0 := h.maximalGeodesic_add 0; rw [zero_add, maximalGeodesic_zero] at h0
    rw [← h0, dist_base_maximalGeodesic_unit hK v.1.proj hv ℓ, abs_of_pos h.1]

private theorem raysAsymptotic_of_isDeckAxis [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr}
    (hK : HasNonposSectionalCurvature I X) {γ : deck pr} {v w : UnitTangentBundle I X} {ℓ : ℝ}
    (hv : IsDeckAxis hloc γ v ℓ) (hw : IsDeckAxis hloc γ w ℓ) : RaysAsymptotic I X v w := by
  have hv1 : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have hw1 : ‖w.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp w.2
  rw [raysAsymptotic_def]; refine ⟨2 * ℓ + dist v.1.proj w.1.proj, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; dsimp only at ht ⊢; set n := ⌊t / ℓ⌋₊; set r := t - (n : ℝ) * ℓ
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hv.1).mp (Nat.floor_le (div_nonneg ht hv.1.le))]
  have hrℓ : r < ℓ := by linarith [(div_lt_iff₀ hv.1).mp (Nat.lt_floor_add_one (t / ℓ))]
  rw [show t = r + (n : ℝ) * ℓ by ring, hv.maximalGeodesic_add_nsmul r n,
    hw.maximalGeodesic_add_nsmul r n, dist_deck_smul hloc (γ ^ n)]
  have h1 := dist_triangle (maximalGeodesic I X v.1.proj v.1.2 r) v.1.proj
    (maximalGeodesic I X w.1.proj w.1.2 r)
  have h2 := dist_triangle v.1.proj w.1.proj (maximalGeodesic I X w.1.proj w.1.2 r)
  rw [dist_comm _ v.1.proj, dist_base_maximalGeodesic_unit hK v.1.proj hv1 r,
    abs_of_nonneg hr0] at h1
  rw [dist_base_maximalGeodesic_unit hK w.1.proj hw1 r, abs_of_nonneg hr0] at h2; linarith

/-- **Uniqueness of geodesic axes under `K ≤ -κ₁² < 0`.** Any two axes of the same deck
transformation `γ` have equal translation length and lie on the same geodesic-flow orbit. -/
theorem IsDeckAxis.unique_of_hasSectionalCurvatureLe [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ : deck pr} {v w : UnitTangentBundle I X} {ℓ₁ ℓ₂ : ℝ}
    (h₁ : IsDeckAxis hloc γ v ℓ₁) (h₂ : IsDeckAxis hloc γ w ℓ₂) :
    ℓ₁ = ℓ₂ ∧ ∃ s : ℝ, w = unitGeodesicFlow I X s v := by
  let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
  have hℓ : ℓ₁ = ℓ₂ :=
    (h₁.length_eq_deckTranslationLength hK).trans (h₂.length_eq_deckTranslationLength hK).symm
  subst hℓ; refine ⟨rfl, eq_unitGeodesicFlow_of_endpointMap_eq hK hK₁ hκ₁ ?_⟩
  rw [endpointMap_def, endpointMap_def]; exact Subtype.ext (Prod.ext
    (by dsimp only; rw [pastEndpoint_def, pastEndpoint_def, futureEndpoint_eq_iff]
        exact raysAsymptotic_of_isDeckAxis hK h₁.inv_flip h₂.inv_flip)
    (by dsimp only; exact futureEndpoint_eq_iff.mpr (raysAsymptotic_of_isDeckAxis hK h₁ h₂)))

private theorem eq_of_angle_eq_zero_unit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h0 : InnerProductGeometry.angle u v = 0) : v = u := by
  obtain ⟨_, r, hr, hrv⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0
  have h1 := congrArg norm hrv
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one, eq_comm] at h1
  rw [hrv, h1, one_smul]

private theorem tendsto_sinh_atTop_real : Tendsto Real.sinh atTop atTop := by
  rw [show Real.sinh = fun x : ℝ ↦ Real.cosh x + -Real.exp (-x) from funext fun x ↦ by
    linarith [Real.cosh_sub_sinh x]]
  exact Real.tendsto_cosh_atTop.atTop_add
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)

private theorem one_sub_cos_angle_pos [SimplyConnectedSpace X] [CompleteSpace X]
    (hK : HasNonposSectionalCurvature I X) {v : UnitTangentBundle I X}
    {ξ : VisualBoundary I X} (hξ : ξ ≠ pastEndpoint I X v) :
    0 < 1 - Real.cos (InnerProductGeometry.angle (-v.1.2) (visualRayDir hK v.1.proj ξ)) := by
  have hu₀ : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have huξ_ne : visualRayDir hK v.1.proj ξ ≠ -v.1.2 := fun heq ↦ hξ <| by
    have hvt : visualRayUnitTangent hK v.1.proj ξ = flipUnitTangent I X v :=
      Subtype.ext (TotalSpace.ext (by rw [visualRayUnitTangent_proj, flipUnitTangent_val])
        (by rw [visualRayUnitTangent_snd, flipUnitTangent_val]; exact heq_of_eq heq))
    rw [← futureEndpoint_visualRayUnitTangent hK v.1.proj ξ, hvt, futureEndpoint_flipUnitTangent]
  have hpos : 0 < InnerProductGeometry.angle (-v.1.2) (visualRayDir hK v.1.proj ξ) :=
    lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ huξ_ne
      (eq_of_angle_eq_zero_unit (by rw [norm_neg, hu₀]) (norm_visualRayDir hK _ _) h0.symm)
  exact sub_pos.mpr <| by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpos.le, InnerProductGeometry.angle_le_pi _ _⟩ hpos

private theorem one_sub_inner_visualRayDir_le [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (haxis : IsDeckAxis hloc γ v ℓ)
    {ξ : VisualBoundary I X} (hξ : ξ ≠ pastEndpoint I X v) {n : ℕ} (hn : 1 ≤ n) :
    let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
    let α₀ := InnerProductGeometry.angle (-v.1.2) (visualRayDir hK v.1.proj ξ)
    1 - ⟪visualRayDir hK v.1.proj (deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ), v.1.2⟫_ℝ ≤
      1 / (Real.sinh (κ₁ * ((n : ℝ) * ℓ)) ^ 2 * (1 - Real.cos α₀)) := by
  intro hK α₀; set p := v.1.proj; set u₀ := v.1.2; set a : ℝ := (n : ℝ) * ℓ
  have hu₀ : ‖u₀‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have ha_pos : 0 < a := mul_pos (Nat.cast_pos.mpr (by omega)) haxis.1
  have hsh_a_pos : 0 < Real.sinh (κ₁ * a) := Real.sinh_pos_iff.mpr (mul_pos hκ₁ ha_pos)
  let Φ := deckRiemannianIsometry hloc (γ ^ n); set qn : X := Φ p
  set ξn := deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ
  have hqn_eq : qn = maximalGeodesic I X p u₀ a := by
    simpa [qn, Φ, deckRiemannianIsometry_apply] using (haxis.maximalGeodesic_add_nsmul 0 n).symm
  have hdist_pqn : dist p qn = a := by
    rw [hqn_eq, dist_base_maximalGeodesic_unit hK p hu₀ a, abs_of_pos ha_pos]
  have hqn_ne_p : qn ≠ p := fun h ↦ by rw [h, dist_self] at hdist_pqn; linarith
  have hdir_qnp : hadamardDir hK qn p = mfderiv I I Φ p (-u₀) := by
    have h0 := haxis.maximalGeodesic_add_nsmul (-a) n
    have hneg : maximalGeodesic I X p u₀ (-a) = maximalGeodesic I X p (-u₀) a :=
      (congrFun (maximalGeodesic_neg p u₀) a).symm
    rw [neg_add_cancel, maximalGeodesic_zero, hneg, ← deckRiemannianIsometry_apply hloc (γ ^ n),
      comp_maximalGeodesic Φ.isLocalRiemannianIsometry] at h0
    conv_lhs => dsimp only [p]; rw [h0]
    exact hadamardDir_maximalGeodesic hK (by rw [Φ.norm_mfderiv, norm_neg, hu₀]) ha_pos
  set M₀ := Real.sinh (κ₁ * a) * (1 - Real.cos α₀)
  have hM₀_pos : 0 < M₀ := mul_pos hsh_a_pos (one_sub_cos_angle_pos hK hξ)
  have hcsh (A B c : ℝ) : Real.cosh A * Real.cosh B - Real.sinh A * Real.sinh B * c =
      Real.cosh (A - B) + Real.sinh A * Real.sinh B * (1 - c) := by rw [Real.cosh_sub]; ring
  have hκT : Tendsto (fun T : ℝ ↦ κ₁ * T) atTop atTop := tendsto_id.const_mul_atTop hκ₁
  have hbound : ∀ᶠ T : ℝ in atTop, 1 - ⟪hadamardDir hK p (visualRay hK qn ξn T), u₀⟫_ℝ ≤
      Real.cosh (κ₁ * T) / (Real.sinh (κ₁ * a) * (M₀ * Real.sinh (κ₁ * T) - 1)) := by
    filter_upwards [eventually_gt_atTop a, (tendsto_atTop_add_const_right atTop (-1)
      ((tendsto_sinh_atTop_real.comp hκT).const_mul_atTop hM₀_pos)).eventually_gt_atTop 0]
      with T hTa hMT
    have hT_pos : 0 < T := ha_pos.trans hTa; set yT : X := visualRay hK qn ξn T
    have hdist_qny : dist qn yT = T := by
      dsimp only [yT]; rw [visualRay_def, dist_base_maximalGeodesic_unit hK qn
        (norm_visualRayDir hK qn ξn) T, abs_of_pos hT_pos]
    have hyT_ne_qn : yT ≠ qn := fun h ↦ by rw [h, dist_self] at hdist_qny; linarith
    have hyT_ne_p : yT ≠ p := fun h ↦ by
      have ht := dist_triangle qn p yT
      rw [hdist_qny, h, dist_comm qn p, dist_self, hdist_pqn] at ht; linarith
    have hang_qn : hadamardAngle hK qn p yT = α₀ := by
      rw [hadamardAngle_eq_angle_hadamardDir hK hqn_ne_p.symm hyT_ne_qn, hdir_qnp,
        show hadamardDir hK qn yT = mfderiv I I Φ p (visualRayDir hK p ξ) by
          dsimp only [yT]; rw [visualRay_def, hadamardDir_maximalGeodesic hK
            (norm_visualRayDir hK qn ξn) hT_pos]
          exact (mfderiv_visualRayDir Φ hK hK p ξ).symm, angle_mfderiv_isometry]
    have hsinh_py : M₀ * Real.sinh (κ₁ * T) - 1 ≤ Real.sinh (κ₁ * dist p yT) := by
      have h1 := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ₁ p yT qn
      dsimp only at h1; rw [dist_comm yT qn, hdist_qny, hdist_pqn, hang_qn] at h1; dsimp only [M₀]
      linarith [Real.cosh_pos (κ₁ * T - κ₁ * a), hcsh (κ₁ * T) (κ₁ * a) (Real.cos α₀),
        Real.cosh_sub_sinh (κ₁ * dist p yT), Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hκ₁.le (dist_nonneg (x := p) (y := yT))))]
    have hprod : Real.sinh (κ₁ * a) * Real.sinh (κ₁ * dist p yT) *
        (1 - ⟪hadamardDir hK p yT, u₀⟫_ℝ) ≤ Real.cosh (κ₁ * T) := by
      have h2 := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ₁ yT qn p
      dsimp only at h2; rw [dist_comm yT qn, hdist_qny, dist_comm qn p, hdist_pqn, dist_comm yT p,
        cos_hadamardAngle hK hyT_ne_p hqn_ne_p, hqn_eq, hadamardDir_maximalGeodesic hK hu₀ ha_pos]
        at h2
      linarith [Real.cosh_pos (κ₁ * a - κ₁ * dist p yT),
        hcsh (κ₁ * a) (κ₁ * dist p yT) ⟪hadamardDir hK p yT, u₀⟫_ℝ]
    have hMT' : 0 < M₀ * Real.sinh (κ₁ * T) - 1 := by dsimp [Function.comp_def] at hMT; linarith
    rw [le_div_iff₀ (mul_pos hsh_a_pos hMT'), mul_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh_py hsh_a_pos.le)
      (sub_nonneg.mpr (by simpa only [norm_hadamardDir hK hyT_ne_p.symm, hu₀, mul_one] using
        real_inner_le_norm (hadamardDir hK p yT) u₀))).trans hprod
  have hinv_c : Tendsto (fun T : ℝ ↦ (Real.cosh (κ₁ * T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atTop.comp hκT)
  have hdiv_sh : Tendsto (fun T : ℝ ↦ Real.sinh (κ₁ * T) / Real.cosh (κ₁ * T)) atTop (𝓝 1) := by
    simp_rw [show ∀ T : ℝ, Real.sinh (κ₁ * T) / Real.cosh (κ₁ * T) =
        1 - Real.exp (-(κ₁ * T)) * (Real.cosh (κ₁ * T))⁻¹ from fun T ↦ by
      have := Real.cosh_sub_sinh (κ₁ * T); field_simp [(Real.cosh_pos _).ne']; linarith]
    simpa only [Function.comp_apply, sub_zero, zero_mul] using tendsto_const_nhds.sub
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hκT)).mul hinv_c)
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub
    ((tendsto_hadamardDir_visualRay hK qn p ξn).inner tendsto_const_nhds)) ?_ hbound
  simp_rw [show ∀ T : ℝ, Real.cosh (κ₁ * T) / (Real.sinh (κ₁ * a) *
      (M₀ * Real.sinh (κ₁ * T) - 1)) = 1 / (Real.sinh (κ₁ * a) *
      (M₀ * (Real.sinh (κ₁ * T) / Real.cosh (κ₁ * T)) - (Real.cosh (κ₁ * T))⁻¹)) from
    fun T ↦ by field_simp [(Real.cosh_pos (κ₁ * T)).ne']]
  rw [show Real.sinh (κ₁ * a) ^ 2 * (1 - Real.cos α₀) = Real.sinh (κ₁ * a) * M₀ by
    dsimp only [M₀]; ring]
  refine tendsto_const_nhds.div ?_ (mul_pos hsh_a_pos hM₀_pos).ne'
  simpa only [mul_one, sub_zero] using tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul hdiv_sh).sub hinv_c)

/-- **North–South dynamics (forward iterates)** under `K ≤ -κ₁² < 0`: for any `γ`-axis `v` and any
`ξ ≠ pastEndpoint I X v`, `γ ^ n • ξ → futureEndpoint I X v` as `n → ∞`. -/
theorem IsDeckAxis.tendsto_deckVisualBoundary_pow [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (haxis : IsDeckAxis hloc γ v ℓ)
    {ξ : VisualBoundary I X} (hξ : ξ ≠ pastEndpoint I X v) :
    Tendsto (fun n : ℕ ↦ deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ) atTop
      (𝓝 (futureEndpoint I X v)) := by
  let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁; set p := v.1.proj; set u₀ := v.1.2
  have hu₀ : ‖u₀‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  set α₀ := InnerProductGeometry.angle (-u₀) (visualRayDir hK p ξ)
  have hnorm_sq : Tendsto (fun n : ℕ ↦ ‖visualRayDir hK p
      (deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ) - u₀‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n : ℕ ↦ 2 / (Real.sinh (κ₁ * ((n : ℝ) * ℓ)) ^ 2 *
        (1 - Real.cos α₀))) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hle : 1 - ⟪visualRayDir hK p (deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ), u₀⟫_ℝ ≤
          1 / (Real.sinh (κ₁ * ((n : ℝ) * ℓ)) ^ 2 * (1 - Real.cos α₀)) :=
        one_sub_inner_visualRayDir_le hK₁ hκ₁ haxis hξ hn
      rw [div_eq_mul_inv] at hle
      rw [norm_sub_sq_real, norm_visualRayDir hK p _, hu₀, div_eq_mul_inv]; linarith
    · have hsh := tendsto_sinh_atTop_real.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const haxis.1).const_mul_atTop hκ₁)
      simp_rw [div_eq_mul_inv]; simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp
          ((hsh.atTop_mul_atTop₀ hsh |>.congr fun n ↦ (sq _).symm).atTop_mul_const
            (one_sub_cos_angle_pos hK hξ)))
  have hdir : Tendsto (fun n : ℕ ↦
      visualRayDir hK p (deckVisualBoundaryHomeomorph hloc (γ ^ n) ξ)) atTop (𝓝 u₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hnorm_sq).congr
        fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hmap := ((visualSphereHomeomorph hK p).continuous.tendsto
    ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩).comp (tendsto_subtype_rng.mpr
      (hdir.congr fun n ↦ (visualSphereHomeomorph_symm_apply hK p _).symm))
  rw [visualSphereHomeomorph_apply hK p ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩] at hmap
  exact hmap.congr fun n ↦ by simp

/-- **North–South dynamics (backward iterates)** under `K ≤ -κ₁² < 0`: for any `γ`-axis `v` and
any `ξ ≠ futureEndpoint I X v`, `(γ⁻¹) ^ n • ξ → pastEndpoint I X v` as `n → ∞`. -/
theorem IsDeckAxis.tendsto_deckVisualBoundary_inv_pow [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (haxis : IsDeckAxis hloc γ v ℓ)
    {ξ : VisualBoundary I X} (hξ : ξ ≠ futureEndpoint I X v) :
    Tendsto (fun n : ℕ ↦ deckVisualBoundaryHomeomorph hloc (γ⁻¹ ^ n) ξ) atTop
      (𝓝 (pastEndpoint I X v)) := by
  simpa only [futureEndpoint_flipUnitTangent] using
    haxis.inv_flip.tendsto_deckVisualBoundary_pow hK₁ hκ₁ (by rwa [pastEndpoint_flipUnitTangent])

/-- **Boundary fixed-point dichotomy** under `K ≤ -κ₁² < 0`: the only ideal boundary points fixed
by a deck transformation `γ` with axis `v` are `futureEndpoint I X v` and `pastEndpoint I X v`. -/
theorem IsDeckAxis.fixed_eq_endpoints [SimplyConnectedSpace X] [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ : deck pr} {v : UnitTangentBundle I X} {ℓ : ℝ} (haxis : IsDeckAxis hloc γ v ℓ)
    {ξ : VisualBoundary I X} (hfix : deckVisualBoundaryHomeomorph hloc γ ξ = ξ) :
    ξ = futureEndpoint I X v ∨ ξ = pastEndpoint I X v := by
  by_cases hpast : ξ = pastEndpoint I X v
  · exact Or.inr hpast
  · have _ := t2Space_visualBoundary (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁)
    exact Or.inl <| tendsto_nhds_unique tendsto_const_nhds
      ((haxis.tendsto_deckVisualBoundary_pow hK₁ hκ₁ hpast).congr fun n ↦ by
        rw [deckVisualBoundaryHomeomorph_pow]; exact Function.IsFixedPt.iterate hfix n)

/-- Subgroup of deck transformations fixing both ideal endpoints of a unit tangent vector `v`. -/
def axisStabilizer {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (v : UnitTangentBundle I X) : Subgroup (deck pr) where
  carrier := {γ : deck pr |
    deckVisualBoundaryHomeomorph hloc γ (pastEndpoint I X v) = pastEndpoint I X v ∧
    deckVisualBoundaryHomeomorph hloc γ (futureEndpoint I X v) = futureEndpoint I X v}
  mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ⟨by rw [deckVisualBoundaryHomeomorph_mul, hb1, ha1],
    by rw [deckVisualBoundaryHomeomorph_mul, hb2, ha2]⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' := fun ⟨ha1, ha2⟩ ↦
    ⟨by rw [← deckVisualBoundaryHomeomorph_inv]; exact (Homeomorph.symm_apply_eq _).mpr ha1.symm,
      by rw [← deckVisualBoundaryHomeomorph_inv]; exact (Homeomorph.symm_apply_eq _).mpr ha2.symm⟩

@[simp] theorem mem_axisStabilizer_iff {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (v : UnitTangentBundle I X) (γ : deck pr) :
    γ ∈ axisStabilizer hloc v ↔
      deckVisualBoundaryHomeomorph hloc γ (pastEndpoint I X v) = pastEndpoint I X v ∧
      deckVisualBoundaryHomeomorph hloc γ (futureEndpoint I X v) = futureEndpoint I X v := Iff.rfl

/-- Any deck transformation admitting `v` as an axis belongs to `axisStabilizer hloc v`. -/
theorem IsDeckAxis.mem_axisStabilizer [CompleteSpace X]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr}
    {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) :
    γ ∈ axisStabilizer hloc v := ⟨h.fixes_pastEndpoint, h.fixes_futureEndpoint⟩

end AxialRiemannian

end AxialGeodesics

section AxialGeodesicsMetric

variable [IsRiemannianManifold I X] [CompleteSpace X] {M : Type*} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] [IsRiemannianManifold I M]

/-- The projection of a deck axis of length `ℓ` is an `ℓ`-periodic closed geodesic on `M`. -/
theorem IsDeckAxis.unitGeodesicFlow_unitTangentMap [CompleteSpace M]
    {pr : X → M} {hloc : IsLocalRiemannianIsometry I I pr} {γ : deck pr}
    {v : UnitTangentBundle I X} {ℓ : ℝ} (h : IsDeckAxis hloc γ v ℓ) :
    unitGeodesicFlow I M ℓ (unitTangentMap hloc v) = unitTangentMap hloc v := by
  rw [← unitTangentMap_unitGeodesicFlow hloc ℓ v, h.unitGeodesicFlow_length,
    unitTangentMap_deckUnitTangentMap]

/-- **Existence of geodesic axes** on compact quotients of Hadamard manifolds: every nontrivial
deck transformation `γ ≠ 1` admits a geodesic axis of length `deckTranslationLength pr γ`. -/
theorem IsDeckAxis.exists_of_ne_one [SimplyConnectedSpace X] [CompleteSpace M] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) (hK : HasNonposSectionalCurvature I X)
    {γ : deck pr} (hγ : γ ≠ 1) :
    ∃ v : UnitTangentBundle I X, IsDeckAxis hloc γ v (deckTranslationLength pr γ) := by
  obtain ⟨q₀, hq₀⟩ := exists_dist_eq_deckTranslationLength hcov hloc γ
  let _ : Nonempty M := ⟨pr q₀⟩
  have hLpos := lt_of_lt_of_le (mul_pos two_pos (injectivityRadius_pos hdim))
    (two_mul_injectivityRadius_le_deckTranslationLength hdim hcov hloc hK hγ)
  have hne : q₀ ≠ γ • q₀ := fun h ↦ hγ ((deck_smul_eq_self_iff hcov).mp h.symm)
  refine ⟨⟨TotalSpace.mk' E q₀ (hadamardDir hK q₀ (γ • q₀)),
    (mem_unitTangentSet_iff I X).mpr (norm_hadamardDir hK hne)⟩, hLpos, fun t ↦ ?_⟩
  simpa only [deckRiemannianIsometry_apply] using
    maximalGeodesic_add_deckTranslationLength hcov hloc hK hγ hq₀ t

/-- **Preissmann's theorem (isomorphism with `ℤ`)**: under `K ≤ -κ₁² < 0` on a Hadamard cover of a
compact manifold `M`, the deck stabilizer `axisStabilizer hloc v` of any deck axis `v` is
isomorphic to `Multiplicative ℤ`. -/
theorem nonempty_mulEquiv_multiplicative_int_axisStabilizer [SimplyConnectedSpace X]
    [CompactSpace M] (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ₀ : deck pr} {v : UnitTangentBundle I X} {ℓ₀ : ℝ} (haxis : IsDeckAxis hloc γ₀ v ℓ₀) :
    Nonempty (axisStabilizer hloc v ≃* Multiplicative ℤ) := by
  let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
  have hv1 : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have hshift_ex (g : axisStabilizer hloc v) :
      ∃ s : ℝ, deckUnitTangentMap hloc g.1 v = unitGeodesicFlow I X s v :=
    eq_unitGeodesicFlow_of_endpointMap_eq hK hK₁ hκ₁ <| by
      rw [endpointMap_def, endpointMap_def]; refine Subtype.ext (Prod.ext
        (by dsimp only; rw [← deckVisualBoundaryHomeomorph_pastEndpoint, g.2.1])
        (by dsimp only; rw [← deckVisualBoundaryHomeomorph_futureEndpoint, g.2.2]))
  have hshift_uniq {s₁ s₂ : ℝ} (he : unitGeodesicFlow I X s₁ v = unitGeodesicFlow I X s₂ v) :
      s₁ = s₂ := by
    have hp := congrArg (fun z : UnitTangentBundle I X ↦ z.1.proj) he
    simp only [unitGeodesicFlow_val, completeGeodesicFlow_proj] at hp
    have hd : dist (maximalGeodesic I X v.1.proj v.1.2 s₁)
        (maximalGeodesic I X v.1.proj v.1.2 s₂) = 0 := hp ▸ dist_self _
    rwa [isIsometricLine_maximalGeodesic_of_unit hK hv1, abs_eq_zero, sub_eq_zero] at hd
  let τ : axisStabilizer hloc v → ℝ := fun g ↦ (hshift_ex g).choose
  have hτ_spec g : deckUnitTangentMap hloc g.1 v = unitGeodesicFlow I X (τ g) v :=
    (hshift_ex g).choose_spec
  have hτ_mul (a b : axisStabilizer hloc v) : τ (a * b) = τ a + τ b := hshift_uniq <| by
    rw [← hτ_spec (a * b)]; change deckUnitTangentMap hloc (a.1 * b.1) v = _
    rw [deckUnitTangentMap_mul_apply, hτ_spec b, deckUnitTangentMap_unitGeodesicFlow, hτ_spec a,
      ← unitGeodesicFlow_add (I := I) (M := X)
        (fun q ↦ (completeSpace_iff_isGeodesicallyCompleteAt (I := I) q).mp inferInstance),
      add_comm]
  have hτ_one : τ 1 = 0 := by have := hτ_mul 1 1; rw [mul_one] at this; linarith
  let τHom : axisStabilizer hloc v →* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (τ g), map_one' := by simp [hτ_one],
      map_mul' := fun a b ↦ by simp [hτ_mul] }
  have hτ_inv a : τ a⁻¹ = -τ a := congrArg Multiplicative.toAdd (map_inv τHom a)
  have hτ_zpow a (k : ℤ) : τ (a ^ k) = (k : ℝ) * τ a := by
    simpa [τHom] using congrArg Multiplicative.toAdd (map_zpow τHom a k)
  have hτ_inj : Function.Injective τ := fun a b hab ↦ by
    have hp := congrArg (fun z : UnitTangentBundle I X ↦ z.1.proj)
      ((hτ_spec a).trans (hab ▸ (hτ_spec b).symm))
    rw [deckUnitTangentMap_proj, deckUnitTangentMap_proj] at hp
    exact Subtype.ext (inv_mul_eq_one.mp ((deck_smul_eq_self_iff hcov).mp
      (by rw [mul_smul, hp, inv_smul_smul]))).symm
  let _ : Nonempty M := ⟨pr v.1.proj⟩; set δ := 2 * injectivityRadius I M
  have hδ_pos : 0 < δ := mul_pos two_pos (injectivityRadius_pos hdim)
  have hτ_ge_δ {g : axisStabilizer hloc v} (hg : g ≠ 1) : δ ≤ |τ g| := by
    have hp := congrArg (fun z : UnitTangentBundle I X ↦ z.1.proj) (hτ_spec g)
    rw [deckUnitTangentMap_proj, unitGeodesicFlow_val, completeGeodesicFlow_proj] at hp
    rw [← dist_base_maximalGeodesic_unit hK v.1.proj hv1 (τ g), ← hp]
    exact two_mul_injectivityRadius_le_dist_deck_smul hdim hcov hloc hK
      (fun h ↦ hg (Subtype.ext h)) v.1.proj
  have hfloor_inj {a b : axisStabilizer hloc v} (ha : 0 < τ a) (hb : 0 < τ b)
      (hfl : ⌊τ a / δ⌋₊ = ⌊τ b / δ⌋₊) : a = b := by
    by_contra hne; have hge := hτ_ge_δ (fun h ↦ hne (mul_inv_eq_one.mp h))
    rw [hτ_mul, hτ_inv, ← sub_eq_add_neg] at hge
    have h1 := Nat.floor_le (div_nonneg ha.le hδ_pos.le); rw [hfl] at h1
    have h3 := Nat.lt_floor_add_one (τ a / δ); rw [hfl] at h3
    have hlt : |τ a / δ - τ b / δ| < 1 := abs_lt.mpr
      ⟨by linarith [Nat.lt_floor_add_one (τ b / δ)],
       by linarith [Nat.floor_le (div_nonneg hb.le hδ_pos.le)]⟩
    rw [← sub_div, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hlt; linarith
  let g₀ : axisStabilizer hloc v := ⟨γ₀, haxis.mem_axisStabilizer⟩
  have hτ_g₀ : τ g₀ = ℓ₀ :=
    hshift_uniq ((hτ_spec g₀).symm.trans haxis.unitGeodesicFlow_length.symm)
  classical
  have hex_nat : ∃ n : ℕ, ∃ g : axisStabilizer hloc v, 0 < τ g ∧ ⌊τ g / δ⌋₊ = n :=
    ⟨⌊ℓ₀ / δ⌋₊, g₀, hτ_g₀.symm ▸ haxis.1, by rw [hτ_g₀]⟩
  set nmin := Nat.find hex_nat; obtain ⟨g, hg_pos, hg_fl⟩ := Nat.find_spec hex_nat
  have hg_min x (hx : 0 < τ x) : τ g ≤ τ x := by
    rcases eq_or_lt_of_le (Nat.find_min' hex_nat ⟨x, hx, rfl⟩) with heq | hlt
    · rw [hfloor_inj hg_pos hx (hg_fl.trans heq)]
    · have h2 : (nmin : ℝ) + 1 ≤ (⌊τ x / δ⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact ((div_lt_div_iff_of_pos_right hδ_pos).mp ((hg_fl ▸ Nat.lt_floor_add_one
        (τ g / δ)).trans_le (h2.trans (Nat.floor_le (div_nonneg hx.le hδ_pos.le))))).le
  have hsurj (x : axisStabilizer hloc v) : ∃ k : ℤ, g ^ k = x := by
    set k : ℤ := ⌊τ x / τ g⌋; set r := x * (g ^ k)⁻¹
    have hτr : τ r = τ x - (k : ℝ) * τ g := by rw [hτ_mul, hτ_inv, hτ_zpow, sub_eq_add_neg]
    have hr_nn : 0 ≤ τ r := by linarith [(le_div_iff₀ hg_pos).mp (Int.floor_le (τ x / τ g))]
    have hr_lt : τ r < τ g := by
      linarith [(div_lt_iff₀ hg_pos).mp (Int.lt_floor_add_one (τ x / τ g))]
    exact ⟨k, (mul_inv_eq_one.mp (hτ_inj <| ((eq_or_lt_of_le hr_nn).elim Eq.symm fun hp ↦ by
      linarith [hg_min r hp]).trans hτ_one.symm)).symm⟩
  let φ : Multiplicative ℤ →* axisStabilizer hloc v :=
    { toFun := fun k ↦ g ^ (Multiplicative.toAdd k), map_one' := by simp,
      map_mul' := fun a b ↦ by simp [zpow_add] }
  exact ⟨(MulEquiv.ofBijective φ ⟨fun a b hab ↦ Multiplicative.toAdd.injective
      (Int.cast_injective (mul_right_cancel₀ hg_pos.ne' (by
        simpa [φ, hτ_zpow] using congrArg τ hab))),
    fun x ↦ let ⟨k, hk⟩ := hsurj x; ⟨Multiplicative.ofAdd k, by simpa [φ] using hk⟩⟩).symm⟩

/-- **Preissmann's theorem (cyclicity)**: `axisStabilizer hloc v` is cyclic. -/
theorem isCyclic_axisStabilizer [SimplyConnectedSpace X] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ₀ : deck pr} {v : UnitTangentBundle I X} {ℓ₀ : ℝ} (haxis : IsDeckAxis hloc γ₀ v ℓ₀) :
    IsCyclic (axisStabilizer hloc v) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_multiplicative_int_axisStabilizer hdim hcov hloc hK₁ hκ₁ haxis
  refine ⟨⟨e.symm (Multiplicative.ofAdd (1 : ℤ)), fun x ↦ ⟨Multiplicative.toAdd (e x), ?_⟩⟩⟩
  apply e.injective
  rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]; rfl

/-- **Preissmann's theorem (infinitude)**: `axisStabilizer hloc v` is infinite. -/
theorem infinite_axisStabilizer [SimplyConnectedSpace X] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {γ₀ : deck pr} {v : UnitTangentBundle I X} {ℓ₀ : ℝ} (haxis : IsDeckAxis hloc γ₀ v ℓ₀) :
    Infinite (axisStabilizer hloc v) :=
  let ⟨e⟩ := nonempty_mulEquiv_multiplicative_int_axisStabilizer hdim hcov hloc hK₁ hκ₁ haxis
  Equiv.infinite_iff e.toEquiv |>.mpr inferInstance

end AxialGeodesicsMetric

/-! ### 3. Visual Caps (`futureCap`, `pastCap`) and Brouwer Fixed-Point Axis Criterion -/

section VisualCaps

variable [IsRiemannianManifold I X] [SimplyConnectedSpace X] [CompleteSpace X]

/-- Closed future visual cap of angular radius `θ` centered at `v₀`: the ideal boundary points
whose initial ray direction from `v₀.1.proj` makes angle `≤ θ` with `v₀.1.2`. -/
def futureCap (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X) (θ : ℝ) :
    Set (VisualBoundary I X) :=
  {ξ | InnerProductGeometry.angle (visualRayDir hK v₀.1.proj ξ) v₀.1.2 ≤ θ}

/-- Definitional formula for `futureCap`. -/
theorem futureCap_def (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    (θ : ℝ) : futureCap hK v₀ θ =
      {ξ | InnerProductGeometry.angle (visualRayDir hK v₀.1.proj ξ) v₀.1.2 ≤ θ} := by rfl

/-- Closed past visual cap of angular radius `θ` centered at `v₀`, defined as the future cap of
`flipUnitTangent I X v₀`. -/
def pastCap (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X) (θ : ℝ) :
    Set (VisualBoundary I X) :=
  futureCap hK (flipUnitTangent I X v₀) θ

/-- Definitional formula for `pastCap`. -/
theorem pastCap_def (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X) (θ : ℝ) :
    pastCap hK v₀ θ = futureCap hK (flipUnitTangent I X v₀) θ := by rfl

@[simp]
theorem mem_futureCap_iff (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    (θ : ℝ) (ξ : VisualBoundary I X) :
    ξ ∈ futureCap hK v₀ θ ↔
      InnerProductGeometry.angle (visualRayDir hK v₀.1.proj ξ) v₀.1.2 ≤ θ := Iff.rfl

@[simp]
theorem mem_pastCap_iff (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    (θ : ℝ) (ξ : VisualBoundary I X) :
    ξ ∈ pastCap hK v₀ θ ↔
      InnerProductGeometry.angle (visualRayDir hK v₀.1.proj ξ) (-v₀.1.2) ≤ θ := by
  rw [pastCap_def, mem_futureCap_iff]; have hfl := flipUnitTangent_val v₀
  revert hfl; generalize (flipUnitTangent I X v₀).1 = z; rintro rfl; rfl

/-- Characterization of `futureCap` via unit tangent vectors at `v₀.1.proj`. -/
theorem mem_futureCap_iff_exists_unitTangentAt (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) (θ : ℝ) (ξ : VisualBoundary I X) :
    ξ ∈ futureCap hK v₀ θ ↔ ∃ w : UnitTangentBundle I X, ∃ _ : w.1.proj = v₀.1.proj,
      InnerProductGeometry.angle (tangentSpaceCast I w.1.proj v₀.1.proj w.1.2) v₀.1.2 ≤ θ ∧
        futureEndpoint I X w = ξ := by
  constructor
  · refine fun hξ ↦ ⟨visualRayUnitTangent hK v₀.1.proj ξ, visualRayUnitTangent_proj hK _ _, ?_,
      futureEndpoint_visualRayUnitTangent hK v₀.1.proj ξ⟩
    have h1 := TauCeti.heq_tangentSpaceCast (visualRayUnitTangent_proj hK v₀.1.proj ξ)
      (visualRayUnitTangent hK v₀.1.proj ξ).1.2
    rwa [eq_of_heq (h1.trans (heq_of_eq (visualRayUnitTangent_snd hK v₀.1.proj ξ)))]
  · rintro ⟨w, hp, hang, rfl⟩
    rwa [mem_futureCap_iff, visualRayDir_futureEndpoint_of_proj_eq hK hp]

/-- Characterization of `pastCap` via unit tangent vectors at `v₀.1.proj`. -/
theorem mem_pastCap_iff_exists_unitTangentAt (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) (θ : ℝ) (ξ : VisualBoundary I X) :
    ξ ∈ pastCap hK v₀ θ ↔ ∃ w : UnitTangentBundle I X, ∃ _ : w.1.proj = v₀.1.proj,
      InnerProductGeometry.angle (tangentSpaceCast I w.1.proj v₀.1.proj w.1.2) v₀.1.2 ≤ θ ∧
        pastEndpoint I X w = ξ := by
  constructor
  · intro hξ; let u := visualRayUnitTangent hK v₀.1.proj ξ
    have hu : (flipUnitTangent I X u).1 = TotalSpace.mk' E v₀.1.proj
        (-visualRayDir hK v₀.1.proj ξ) := by
      rw [flipUnitTangent_val, congrArg Subtype.val (visualRayUnitTangent_def hK v₀.1.proj ξ)]
    refine ⟨flipUnitTangent I X u, by rw [hu], ?_,
      by rw [pastEndpoint_flipUnitTangent, futureEndpoint_visualRayUnitTangent]⟩
    rw [eq_of_heq ((TauCeti.heq_tangentSpaceCast (by rw [hu]) _).trans (by rw [hu])),
      InnerProductGeometry.angle_neg_left, ← InnerProductGeometry.angle_neg_right]
    exact (mem_pastCap_iff hK v₀ θ ξ).mp hξ
  · rintro ⟨⟨⟨q, u⟩, hw⟩, hp, hang, rfl⟩; dsimp only at hp hang ⊢; subst hp
    have hz : (flipUnitTangent I X ⟨⟨_, u⟩, hw⟩).1 = TotalSpace.mk' E v₀.1.proj (-u) :=
      flipUnitTangent_val _
    rw [mem_pastCap_iff, pastEndpoint_def, visualRayDir_futureEndpoint_of_proj_eq hK (by rw [hz]),
      eq_of_heq ((TauCeti.heq_tangentSpaceCast (by rw [hz]) _).trans (by rw [hz])),
      InnerProductGeometry.angle_neg_neg]
    rwa [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u)] at hang

/-- The center `futureEndpoint I X v₀` belongs to `futureCap hK v₀ θ` whenever `0 ≤ θ`. -/
theorem futureEndpoint_mem_futureCap (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ : 0 ≤ θ) :
    futureEndpoint I X v₀ ∈ futureCap hK v₀ θ := by
  rw [mem_futureCap_iff, visualRayDir_futureEndpoint_of_proj_eq hK rfl,
    eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v₀.1.2), InnerProductGeometry.angle_self
      fun h ↦ by have := (mem_unitTangentSet_iff I X).mp v₀.2; simp [h] at this]
  exact hθ

/-- The center `pastEndpoint I X v₀` belongs to `pastCap hK v₀ θ` whenever `0 ≤ θ`. -/
theorem pastEndpoint_mem_pastCap (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ : 0 ≤ θ) :
    pastEndpoint I X v₀ ∈ pastCap hK v₀ θ := by
  rw [pastCap_def, ← futureEndpoint_flipUnitTangent]
  exact futureEndpoint_mem_futureCap hK (flipUnitTangent I X v₀) hθ

/-- `futureCap` is monotone in the angular radius `θ`. -/
theorem futureCap_mono (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) : futureCap hK v₀ θ₁ ⊆ futureCap hK v₀ θ₂ :=
  fun _ hξ ↦ hξ.trans hθ

/-- `pastCap` is monotone in the angular radius `θ`. -/
theorem pastCap_mono (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) : pastCap hK v₀ θ₁ ⊆ pastCap hK v₀ θ₂ :=
  futureCap_mono hK (flipUnitTangent I X v₀) hθ

/-- At angular radius `0`, `futureCap hK v₀ 0` reduces to `{futureEndpoint I X v₀}`. -/
theorem futureCap_zero_eq_singleton (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) : futureCap hK v₀ 0 = {futureEndpoint I X v₀} := by
  ext ξ; rw [mem_futureCap_iff, mem_singleton_iff]
  refine ⟨fun hle ↦ ?_, by rintro rfl; exact futureEndpoint_mem_futureCap hK v₀ le_rfl⟩
  have hdir : visualRayDir hK v₀.1.proj ξ = v₀.1.2 := (eq_of_angle_eq_zero_unit
    (norm_visualRayDir hK v₀.1.proj ξ) ((mem_unitTangentSet_iff I X).mp v₀.2)
    (le_antisymm hle (InnerProductGeometry.angle_nonneg _ _))).symm
  rw [← futureEndpoint_visualRayUnitTangent hK v₀.1.proj ξ, show visualRayUnitTangent hK
    v₀.1.proj ξ = v₀ from Subtype.ext (TotalSpace.ext (visualRayUnitTangent_proj hK _ _) (by
      rw [visualRayUnitTangent_snd]; exact heq_of_eq hdir))]

/-- Every future visual cap is closed in `VisualBoundary I X`. -/
theorem isClosed_futureCap (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    (θ : ℝ) : IsClosed (futureCap hK v₀ θ) := by
  have hv : ‖v₀.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v₀.2
  refine isClosed_le ?_ continuous_const
  rw [show (fun ξ ↦ InnerProductGeometry.angle (visualRayDir hK v₀.1.proj ξ) v₀.1.2) =
      fun ξ ↦ Real.arccos ⟪visualRayDir hK v₀.1.proj ξ, v₀.1.2⟫_ℝ from funext fun ξ ↦ by
    rw [angle_eq_arccos_inner_div, norm_visualRayDir hK v₀.1.proj ξ, hv, mul_one, div_one]]
  exact Real.continuous_arccos.comp
    ((continuous_visualRayDir hK v₀.1.proj).inner continuous_const)

/-- Every past visual cap is closed in `VisualBoundary I X`. -/
theorem isClosed_pastCap (hK : HasNonposSectionalCurvature I X) (v₀ : UnitTangentBundle I X)
    (θ : ℝ) : IsClosed (pastCap hK v₀ θ) :=
  isClosed_futureCap hK (flipUnitTangent I X v₀) θ

/-- For `θ < π / 2`, the closed future and past visual caps around `v₀` are disjoint. -/
theorem disjoint_futureCap_pastCap (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ : θ < Real.pi / 2) :
    Disjoint (futureCap hK v₀ θ) (pastCap hK v₀ θ) := by
  rw [Set.disjoint_left]; intro ξ hfut hpast; rw [mem_futureCap_iff] at hfut
  rw [mem_pastCap_iff, InnerProductGeometry.angle_neg_right] at hpast; linarith

private def capProj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u₀ : V)
    (hu₀ : ‖u₀‖ = 1) (u : V) : (ℝ ∙ u₀)ᗮ :=
  ⟨u - ⟪u, u₀⟫_ℝ • u₀, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀]; simp⟩

private def capLift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u₀ : V)
    (y : (ℝ ∙ u₀)ᗮ) : V := Real.sqrt (1 - ‖y‖ ^ 2) • u₀ + (y : V)

/-- **Orthogonal-projection homeomorphism of a visual cap to a closed ball.** For `0 ≤ θ ≤ π / 2`,
the closed visual cap `futureCap hK v₀ θ` is homeomorphic to the closed ball of radius `sin θ` in
the orthogonal complement `(ℝ ∙ v₀.1.2)ᗮ ⊆ TangentSpace I v₀.1.proj`. -/
def futureCapHomeomorphClosedBall (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    futureCap hK v₀ θ ≃ₜ Metric.closedBall (0 : (ℝ ∙ v₀.1.2)ᗮ) (Real.sin θ) := by
  let B := Metric.closedBall (0 : (ℝ ∙ v₀.1.2)ᗮ) (Real.sin θ)
  have hu₀ : ‖v₀.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v₀.2
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
  have hproj_sq {u} (hu : ‖u‖ = 1) : ‖capProj v₀.1.2 hu₀ u‖ ^ 2 = 1 - ⟪u, v₀.1.2⟫_ℝ ^ 2 := by
    change ‖u - ⟪u, v₀.1.2⟫_ℝ • v₀.1.2‖ ^ 2 = _; rw [norm_sub_sq_real, hu, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, hu₀, mul_one, sq_abs]; ring
  have hcos_mem (ξ : futureCap hK v₀ θ) :
      Real.cos θ ≤ ⟪visualRayDir hK v₀.1.proj ξ.1, v₀.1.2⟫_ℝ := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (by linarith [Real.pi_pos]) ξ.2
    rwa [InnerProductGeometry.cos_angle, norm_visualRayDir hK _ _, hu₀, mul_one, div_one] at h1
  have h1my (y : B) : Real.cos θ ^ 2 ≤ 1 - ‖y.1‖ ^ 2 := by
    have hy := Metric.mem_closedBall.mp y.2; rw [dist_zero_right] at hy
    rw [Real.cos_sq']; nlinarith [norm_nonneg y.1]
  have hlift_norm (y : B) : ‖capLift v₀.1.2 y.1‖ = 1 := by
    have hsq : ‖capLift v₀.1.2 y.1‖ ^ 2 = 1 := by
      dsimp only [capLift]; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu₀, mul_one,
        sq_abs, Real.sq_sqrt (le_trans (sq_nonneg _) (h1my y)), real_inner_smul_left,
        real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.1.2]
      change (1 - ‖y.1‖ ^ 2) + 2 * (Real.sqrt (1 - ‖y.1‖ ^ 2) * 0) + ‖y.1‖ ^ 2 = 1; ring
    nlinarith [norm_nonneg (capLift v₀.1.2 y.1)]
  have hlift_in (y : (ℝ ∙ v₀.1.2)ᗮ) :
      ⟪capLift v₀.1.2 y, v₀.1.2⟫_ℝ = Real.sqrt (1 - ‖y‖ ^ 2) := by
    dsimp only [capLift]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu₀, one_pow, mul_one, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, add_zero]
  have hleft {u : TangentSpace I v₀.1.proj} (hu : ‖u‖ = 1) (hnn : 0 ≤ ⟪u, v₀.1.2⟫_ℝ) :
      capLift v₀.1.2 (capProj v₀.1.2 hu₀ u) = u := by
    dsimp only [capLift]; rw [hproj_sq hu,
      show 1 - (1 - ⟪u, v₀.1.2⟫_ℝ ^ 2) = ⟪u, v₀.1.2⟫_ℝ ^ 2 by ring, Real.sqrt_sq hnn]
    change ⟪u, v₀.1.2⟫_ℝ • v₀.1.2 + (u - ⟪u, v₀.1.2⟫_ℝ • v₀.1.2) = u; abel
  have hto_mem (ξ : futureCap hK v₀ θ) :
      capProj v₀.1.2 hu₀ (visualRayDir hK v₀.1.proj ξ.1) ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖capProj v₀.1.2 hu₀ (visualRayDir hK v₀.1.proj ξ.1)‖ ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [hproj_sq (norm_visualRayDir hK v₀.1.proj ξ.1), Real.sin_sq]; nlinarith [hcos_mem ξ]
    nlinarith [norm_nonneg (capProj v₀.1.2 hu₀ (visualRayDir hK v₀.1.proj ξ.1)),
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])]
  have hinv_mem (y : B) : visualSphereHomeomorph hK v₀.1.proj ⟨capLift v₀.1.2 y.1,
      mem_sphere_zero_iff_norm.mpr (hlift_norm y)⟩ ∈ futureCap hK v₀ θ := by
    change InnerProductGeometry.angle (visualRayDir hK v₀.1.proj _) v₀.1.2 ≤ θ
    rw [← visualSphereHomeomorph_symm_apply hK v₀.1.proj, Homeomorph.symm_apply_apply]
    dsimp only; rw [angle_eq_arccos_inner_div, hlift_norm y, hu₀, mul_one, div_one, hlift_in y.1]
    exact (Real.arccos_le_arccos ((Real.sqrt_sq hcos_nn).symm ▸
      Real.sqrt_le_sqrt (h1my y))).trans_eq (Real.arccos_cos hθ0 (by linarith [Real.pi_pos]))
  exact {
    toFun := fun ξ ↦ ⟨capProj v₀.1.2 hu₀ (visualRayDir hK v₀.1.proj ξ.1), hto_mem ξ⟩
    invFun := fun y ↦ ⟨visualSphereHomeomorph hK v₀.1.proj ⟨capLift v₀.1.2 y.1,
      mem_sphere_zero_iff_norm.mpr (hlift_norm y)⟩, hinv_mem y⟩
    left_inv := fun ξ ↦ Subtype.ext <| (visualSphereHomeomorph hK v₀.1.proj).symm.injective <| by
      rw [Homeomorph.symm_apply_apply]; apply Subtype.ext; dsimp only
      rw [visualSphereHomeomorph_symm_apply hK v₀.1.proj ξ.1]
      exact hleft (norm_visualRayDir hK v₀.1.proj ξ.1) (hcos_nn.trans (hcos_mem ξ))
    right_inv := fun y ↦ Subtype.ext <| by
      dsimp only; rw [← visualSphereHomeomorph_symm_apply hK v₀.1.proj,
        Homeomorph.symm_apply_apply]; apply Subtype.ext
      change capLift v₀.1.2 y.1 - ⟪capLift v₀.1.2 y.1, v₀.1.2⟫_ℝ • v₀.1.2 = y.1
      rw [hlift_in y.1]; dsimp only [capLift]; abel
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
      (((continuous_visualRayDir hK v₀.1.proj).comp continuous_subtype_val).sub
        ((((continuous_visualRayDir hK v₀.1.proj).comp continuous_subtype_val).inner
          continuous_const).smul continuous_const)) _) hto_mem
    continuous_invFun := Continuous.subtype_mk
      ((visualSphereHomeomorph hK v₀.1.proj).continuous.comp (Continuous.subtype_mk
        (((Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_norm.comp continuous_subtype_val).pow 2))).smul
            continuous_const).add (continuous_subtype_val.comp continuous_subtype_val)) _))
      hinv_mem }

/-- **Brouwer fixed-point theorem on closed future visual caps**: for `0 ≤ θ ≤ π / 2`, every
continuous map `f : VisualBoundary I X → VisualBoundary I X` mapping `futureCap hK v₀ θ` into
itself has a fixed point in `futureCap hK v₀ θ`. -/
theorem exists_fixedPt_futureCap (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2)
    {f : VisualBoundary I X → VisualBoundary I X} (hf : Continuous f)
    (hmaps : MapsTo f (futureCap hK v₀ θ) (futureCap hK v₀ θ)) :
    ∃ ξ ∈ futureCap hK v₀ θ, f ξ = ξ := by
  let e := futureCapHomeomorphClosedBall hK v₀ hθ0 hθ
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  obtain ⟨ξ, hξ⟩ := (e.symm.forall_exists_isFixedPt_iff.mp (fun g ↦
    TauCeti.brouwerFixedPoint_closedBall (0 : (ℝ ∙ v₀.1.2)ᗮ) hsin g))
    ⟨fun ξ ↦ ⟨f ξ.1, hmaps ξ.2⟩, Continuous.subtype_mk (hf.comp continuous_subtype_val) _⟩
  exact ⟨ξ.1, ξ.2, congrArg Subtype.val hξ⟩

/-- **Brouwer fixed-point theorem on closed past visual caps**: for `0 ≤ θ ≤ π / 2`, every
continuous map mapping `pastCap hK v₀ θ` into itself has a fixed point in `pastCap hK v₀ θ`. -/
theorem exists_fixedPt_pastCap (hK : HasNonposSectionalCurvature I X)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2)
    {f : VisualBoundary I X → VisualBoundary I X} (hf : Continuous f)
    (hmaps : MapsTo f (pastCap hK v₀ θ) (pastCap hK v₀ θ)) :
    ∃ ξ ∈ pastCap hK v₀ θ, f ξ = ξ :=
  exists_fixedPt_futureCap hK (flipUnitTangent I X v₀) hθ0 hθ hf hmaps

/-- **Brouwer fixed-point axis criterion.** Under `K ≤ -κ₁² < 0` on a Hadamard cover of a compact
manifold `M` of dimension `≥ 2`, if `0 < θ < π / 2` and a nontrivial deck transformation `γ ≠ 1`
maps `futureCap hK v₀ θ` into itself while `γ⁻¹` maps `pastCap hK v₀ θ` into itself, then `γ`
admits a geodesic axis `v` of length `deckTranslationLength pr γ` with
`futureEndpoint I X v ∈ futureCap hK v₀ θ` and `pastEndpoint I X v ∈ pastCap hK v₀ θ`. -/
theorem exists_isDeckAxis_of_mapsTo_caps
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M] [CompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    (v₀ : UnitTangentBundle I X) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2)
    {γ : deck pr} (hγ : γ ≠ 1)
    (hf : MapsTo (deckVisualBoundaryHomeomorph hloc γ)
      (futureCap (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) v₀ θ)
      (futureCap (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) v₀ θ))
    (hp : MapsTo (deckVisualBoundaryHomeomorph hloc γ⁻¹)
      (pastCap (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) v₀ θ)
      (pastCap (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) v₀ θ)) :
    ∃ v : UnitTangentBundle I X,
      IsDeckAxis hloc γ v (deckTranslationLength pr γ) ∧
      futureEndpoint I X v ∈ futureCap (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) v₀ θ ∧
      pastEndpoint I X v ∈ pastCap (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) v₀ θ := by
  let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
  obtain ⟨v, haxis⟩ := IsDeckAxis.exists_of_ne_one (by omega) hcov hloc hK hγ
  obtain ⟨η, hη_mem, hη_fix_inv⟩ := exists_fixedPt_pastCap hK v₀ hθ0.le hθ.le
    (deckVisualBoundaryHomeomorph hloc γ⁻¹).continuous hp
  have hη_fix : deckVisualBoundaryHomeomorph hloc γ η = η := by
    have h1 := congrArg (deckVisualBoundaryHomeomorph hloc γ) hη_fix_inv
    rwa [← deckVisualBoundaryHomeomorph_mul, mul_inv_cancel, deckVisualBoundaryHomeomorph_one,
      Homeomorph.refl_apply, eq_comm] at h1
  have hv₀_ne : v₀.1.2 ≠ 0 := fun h ↦ by simpa [h] using (mem_unitTangentSet_iff I X).mp v₀.2
  have _ : Nontrivial ((ℝ ∙ v₀.1.2)ᗮ) := (Module.finrank_pos_iff (R := ℝ)).mp (by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀.1.2)
    rw [finrank_span_singleton hv₀_ne] at hsum
    have hfull : Module.finrank ℝ (TangentSpace I v₀.1.proj) = Module.finrank ℝ E := rfl; omega)
  obtain ⟨e, he_ne⟩ := exists_ne (0 : (ℝ ∙ v₀.1.2)ᗮ)
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  let B := Metric.closedBall (0 : (ℝ ∙ v₀.1.2)ᗮ) (Real.sin θ)
  let y₀ : B := ⟨0, Metric.mem_closedBall_self hsin_pos.le⟩
  let y₁ : B := ⟨(Real.sin θ / ‖e‖) • e, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos
      (div_pos hsin_pos (norm_pos_iff.mpr he_ne)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he_ne)]⟩
  let ecap := futureCapHomeomorphClosedBall hK v₀ hθ0.le hθ.le
  obtain ⟨ζ, hζ_mem, hζ_ne⟩ : ∃ ζ ∈ futureCap hK v₀ θ, ζ ≠ pastEndpoint I X v := by
    by_cases h0 : (ecap.symm y₀).1 = pastEndpoint I X v
    · refine ⟨(ecap.symm y₁).1, (ecap.symm y₁).2, fun h1 ↦ he_ne ?_⟩
      have hval := congrArg Subtype.val (ecap.symm.injective (Subtype.ext (h0.trans h1.symm)))
      exact (smul_eq_zero.mp hval.symm).resolve_left
        (div_pos hsin_pos (norm_pos_iff.mpr he_ne)).ne'
    · exact ⟨(ecap.symm y₀).1, (ecap.symm y₀).2, h0⟩
  have hv_fut : futureEndpoint I X v ∈ futureCap hK v₀ θ :=
    (isClosed_futureCap hK v₀ θ).mem_of_tendsto (haxis.tendsto_deckVisualBoundary_pow hK₁ hκ₁
      hζ_ne) (Eventually.of_forall fun n ↦ by
        rw [deckVisualBoundaryHomeomorph_pow]; exact hf.iterate n hζ_mem)
  refine ⟨v, haxis, hv_fut, ?_⟩
  rcases haxis.fixed_eq_endpoints hK₁ hκ₁ hη_fix with rfl | rfl
  · exact ((Set.disjoint_left.mp (disjoint_futureCap_pastCap hK v₀ hθ)) hv_fut hη_mem).elim
  · exact hη_mem

end VisualCaps

end

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- **Sharpness of `θ < π / 2` in `disjoint_futureCap_pastCap`.** On `EuclideanSpace ℝ (Fin 2)`
with `v₀ = (0, e₀)`, the orthogonal boundary point `(0, e₁)⁺` lies in both
`futureCap hK v₀ (π / 2)` and `pastCap hK v₀ (π / 2)`. -/
theorem futureCap_pastCap_not_disjoint_pi_div_two :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I₂ := 𝓘(ℝ, E₂)
    let _ : SimplyConnectedSpace E₂ :=
      let _ : SimplyConnectedSpace (Set.univ : Set E₂) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set E₂)).contractibleSpace ⟨0, trivial⟩)
      (Homeomorph.Set.univ E₂).symm.toHomotopyEquiv.simplyConnectedSpace
    let hK : HasNonposSectionalCurvature I₂ E₂ := hasNonposSectionalCurvature_model_space
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let v₀ : UnitTangentBundle I₂ E₂ := ⟨TotalSpace.mk' E₂ 0
      ((NormedSpace.fromTangentSpace (0 : E₂)).symm e₀), by
        rw [mem_unitTangentSet_iff, norm_tangentSpace_vectorSpace,
          ContinuousLinearEquiv.apply_symm_apply]; exact EuclideanSpace.orthonormal_single.1 0⟩
    ¬ Disjoint (futureCap hK v₀ (Real.pi / 2)) (pastCap hK v₀ (Real.pi / 2)) := by
  intro E₂ I₂ instSC hK e₀ v₀ hdisj
  let w : UnitTangentBundle I₂ E₂ := ⟨TotalSpace.mk' E₂ 0
    ((NormedSpace.fromTangentSpace (0 : E₂)).symm (EuclideanSpace.single 1 1)), by
      rw [mem_unitTangentSet_iff, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply]; exact EuclideanSpace.orthonormal_single.1 1⟩
  have hinner : ⟪w.1.2, v₀.1.2⟫_ℝ = 0 := by
    dsimp only [w, v₀, I₂, e₀]; rw [inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact EuclideanSpace.orthonormal_single.2 (by decide)
  have hdir : visualRayDir hK v₀.1.proj (futureEndpoint I₂ E₂ w) = w.1.2 := by
    have h := visualRayDir_futureEndpoint_of_proj_eq hK (p := v₀.1.proj) (v := w) rfl
    rwa [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w.1.2)] at h
  exact Set.disjoint_left.mp hdisj
    (by rw [mem_futureCap_iff, hdir, angle_eq_arccos_inner_div, hinner, zero_div,
      Real.arccos_zero])
    (by rw [mem_pastCap_iff, hdir, angle_eq_arccos_inner_div, inner_neg_right, hinner, neg_zero,
      zero_div, Real.arccos_zero])

/-- **Concrete axis witness on the unit circle `S¹`**: the universal Riemannian cover of
`Metric.sphere (0 : ℂ) 1` admits a nontrivial deck transformation `γ ≠ 1` with a geodesic axis
`IsDeckAxis` whose translation length equals `deckTranslationLength` and fixes both ideal
endpoints. -/
theorem circle_isDeckAxis_witness :
    let S1 := Metric.sphere (0 : ℂ) 1
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ConnectedSpace S1 := connectedSpace_sphere 1
    let _ : MetricSpace S1 := MetricSpace.ofRiemannianMetric (𝓡 1) S1
    let p₀ : S1 := ⟨1, by rw [mem_sphere_zero_iff_norm]; simp⟩
    let X := RiemannianUniversalCover (𝓡 1) p₀
    let hloc := RiemannianUniversalCover.isLocalRiemannianIsometry_proj (𝓡 1) p₀
    ∃ (γ : deck (RiemannianUniversalCover.proj (𝓡 1) p₀)) (v : UnitTangentBundle (𝓡 1) X),
      γ ≠ 1 ∧
      IsDeckAxis hloc γ v (deckTranslationLength (RiemannianUniversalCover.proj (𝓡 1) p₀) γ) ∧
      deckVisualBoundaryHomeomorph hloc γ (futureEndpoint (𝓡 1) X v) = futureEndpoint (𝓡 1) X v ∧
      deckVisualBoundaryHomeomorph hloc γ (pastEndpoint (𝓡 1) X v) = pastEndpoint (𝓡 1) X v := by
  intro S1 instFact instConn instMS p₀ X hloc
  obtain ⟨_, hKX, _, γ, hγ⟩ := circle_universalCover_witness
  obtain ⟨v, haxis⟩ := IsDeckAxis.exists_of_ne_one (by rw [finrank_euclideanSpace_fin])
    (RiemannianUniversalCover.isCoveringMap_proj (𝓡 1) p₀) hloc hKX hγ
  exact ⟨γ, v, hγ, haxis, haxis.fixes_futureEndpoint, haxis.fixes_pastEndpoint⟩

end Witnesses

end Riemannian

end
