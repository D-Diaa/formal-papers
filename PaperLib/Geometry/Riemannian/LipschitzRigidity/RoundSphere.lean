/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.DeRham.Integration.Pullback
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Sard.EqualDimension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Sphere.Connected

/-!
# Intrinsic Round Spheres and Universe-Polymorphic Smooth Mapping Degree

Canonical `TauCeti.WithMetric` copies of `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`
carrying the intrinsic round Riemannian metric and induced geodesic `MetricSpace` (`n ≥ 1`), plus a
universe-polymorphic smooth mapping degree:

1. **Intrinsic unit round `n`-sphere (`RiemannianGeometry.RoundSphere n`)**: `T2Space`,
   `SecondCountableTopology`, `Nonempty`, and for `[NeZero n]` `ConnectedSpace`, geodesic
   `MetricSpace`, `IsRiemannianManifold`, `CompleteSpace`, `ProperSpace`,
   `RiemannianGeometry.roundSphereVal`, `RiemannianGeometry.roundSphereUnitIso`, geodesic distance
   `arccos ⟪x, y⟫`, curvature/volume formulas, and `RiemannianGeometry.roundSphereOrientation`.
2. **Intrinsic radius-`δ` round `n`-sphere (`RiemannianGeometry.RoundSphereOfRadius n δ hδ`)**:
   topological and geodesic metric instances, `RiemannianGeometry.toRoundSphere`, sectional
   curvature `1 / δ²`, Ricci `(n - 1) / δ²`, scalar curvature `n (n - 1) / δ²`, and rescaled
   geodesic distance.
3. **Universe-polymorphic smooth mapping degree (`RiemannianGeometry.smoothDegree`)**: integer
   degree of smooth maps `f : M → N` between closed boundaryless oriented `n`-manifolds with `N`
   connected, proving regular-value independence, `∫_M f^* φ = deg(f) ∫_N φ`, surjectivity from
   nonzero degree, sign/functoriality laws, and compatibility with
   `TauCeti.HomologicalOrientation.degree`.

## Main declarations

* `RiemannianGeometry.roundSphereMetric`, `RiemannianGeometry.RoundSphere`,
  `RiemannianGeometry.roundSphereVal`, `RiemannianGeometry.roundSphereUnitIso`,
  `RiemannianGeometry.dist_roundSphere_eq_arccos`,
  `RiemannianGeometry.hasConstantSectionalCurvature_roundSphere`,
  `RiemannianGeometry.ricciTensor_roundSphere_self`,
  `RiemannianGeometry.scalarCurvature_roundSphere`,
  `RiemannianGeometry.riemannianVolume_roundSphere_univ_real`,
  `RiemannianGeometry.roundSphereOrientation`.
* `RiemannianGeometry.roundSphereOfRadiusMetric`, `RiemannianGeometry.RoundSphereOfRadius`,
  `RiemannianGeometry.toRoundSphere`,
  `RiemannianGeometry.hasConstantSectionalCurvature_roundSphereOfRadius`,
  `RiemannianGeometry.scalarCurvature_roundSphereOfRadius`,
  `RiemannianGeometry.dist_roundSphereOfRadius`.
* `RiemannianGeometry.smoothDegree`, `RiemannianGeometry.smoothDegree_eq_degreeAtRegularValue`,
  `RiemannianGeometry.integralTopForm_mpullback_eq_smoothDegree_mul`,
  `RiemannianGeometry.surjective_of_smoothDegree_ne_zero`, `RiemannianGeometry.smoothDegree_id`,
  `RiemannianGeometry.smoothDegree_const`, `RiemannianGeometry.smoothDegree_neg_left`,
  `RiemannianGeometry.smoothDegree_neg_right`,
  `RiemannianGeometry.smoothDegree_eq_homologicalDegree`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace RiemannianGeometry

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Intrinsic Unit Round `n`-Sphere `RoundSphere n` -/

section UnitRoundSphere

/-- The smooth (`C^∞`) round Riemannian metric on the Euclidean unit `n`-sphere. -/
def roundSphereMetric (n : ℕ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
  (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE le_top

theorem roundSphereMetric_def (n : ℕ) : roundSphereMetric n =
    (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).ofLE le_top := rfl

@[simp, grind =] theorem roundSphereMetric_inner (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v w : TangentSpace (𝓡 n) x) :
    (roundSphereMetric n).inner x v w = inner ℝ
      (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x v)
      (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x w) := by
  rw [roundSphereMetric_def, ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner]

/-- The intrinsic unit round `n`-sphere `TauCeti.WithMetric (roundSphereMetric n)`, carrying the
intrinsic Riemannian geodesic `MetricSpace` for `[NeZero n]`. -/
abbrev RoundSphere (n : ℕ) : Type := WithMetric (roundSphereMetric n)

/-- `RoundSphere n` is Hausdorff. -/
instance instT2SpaceRoundSphere (n : ℕ) : T2Space (RoundSphere n) :=
  (WithMetric.homeomorph (roundSphereMetric n)).isEmbedding.t2Space

/-- `RoundSphere n` has a second-countable topology. -/
instance instSecondCountableTopologyRoundSphere (n : ℕ) :
    SecondCountableTopology (RoundSphere n) :=
  (WithMetric.homeomorph (roundSphereMetric n)).isEmbedding.secondCountableTopology

/-- `RoundSphere n` is nonempty for every `n : ℕ`. -/
instance instNonemptyRoundSphere (n : ℕ) : Nonempty (RoundSphere n) :=
  ⟨WithMetric.toWithMetric (roundSphereMetric n) ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := _)).1 0)⟩⟩

/-- For `n ≥ 1`, `RoundSphere n` is connected. -/
instance instConnectedSpaceRoundSphere (n : ℕ) [NeZero n] : ConnectedSpace (RoundSphere n) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    connectedSpace_euclideanSphere (by have := NeZero.pos n; omega)
  exact (WithMetric.homeomorph (roundSphereMetric n)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (roundSphereMetric n)).symm.continuous

/-- For `n ≥ 1`, `RoundSphere n` carries its intrinsic geodesic `MetricSpace`. -/
@[reducible] instance instMetricSpaceRoundSphere (n : ℕ) [NeZero n] : MetricSpace (RoundSphere n) :=
  MetricSpace.ofRiemannianMetric (𝓡 n) (RoundSphere n)

/-- For `n ≥ 1`, the distance on `RoundSphere n` is compatible with its round Riemannian metric. -/
instance instIsRiemannianManifoldRoundSphere (n : ℕ) [NeZero n] :
    IsRiemannianManifold (𝓡 n) (RoundSphere n) := ⟨fun _ _ ↦ rfl⟩

/-- For `n ≥ 1`, `RoundSphere n` is a proper metric space. -/
instance instProperSpaceRoundSphere (n : ℕ) [NeZero n] : ProperSpace (RoundSphere n) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (RoundSphere n))
  exact ((Manifold.tfae_expDomain_eq_univ (I := 𝓡 n) p).out 1 2).mp
    (Manifold.expDomain_eq_univ_of_compactSpace p)

/-- Ambient coordinate vector in `ℝ^{n+1}` of a point of `RoundSphere n`. -/
def roundSphereVal {n : ℕ} (x : RoundSphere n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (x.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))

theorem roundSphereVal_def {n : ℕ} (x : RoundSphere n) :
    roundSphereVal x = (x.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) := rfl

@[simp, grind =] theorem roundSphereVal_toWithMetric {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    roundSphereVal (WithMetric.toWithMetric (roundSphereMetric n) x) =
      (x : EuclideanSpace ℝ (Fin (n + 1))) := rfl

theorem roundSphereVal_injective {n : ℕ} : Injective (roundSphereVal (n := n)) :=
  fun _ _ h ↦ WithMetric.ofWithMetric_injective (Subtype.ext h)

@[simp, grind =] theorem roundSphereVal_inj {n : ℕ} {x y : RoundSphere n} :
    roundSphereVal x = roundSphereVal y ↔ x = y := roundSphereVal_injective.eq_iff

@[simp, grind =] theorem norm_roundSphereVal {n : ℕ} (x : RoundSphere n) :
    ‖roundSphereVal x‖ = 1 := mem_sphere_zero_iff_norm.mp x.ofWithMetric.2

@[grind =] theorem inner_roundSphereVal_self {n : ℕ} (x : RoundSphere n) :
    ⟪roundSphereVal x, roundSphereVal x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_roundSphereVal, one_pow]

/-- Smoothness of the ambient coordinate inclusion `roundSphereVal : RoundSphere n → ℝ^{n+1}`. -/
theorem contMDiff_roundSphereVal (n : ℕ) {k : ℕ∞ω} :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k (roundSphereVal (n := n)) :=
  contMDiff_coe_sphere.comp WithMetric.contMDiff_ofWithMetric

/-- Antipodal involution on `RoundSphere n`. -/
instance instNegRoundSphere (n : ℕ) : Neg (RoundSphere n) where
  neg x := WithMetric.toWithMetric (roundSphereMetric n) (-x.ofWithMetric)

@[simp, grind =] theorem ofWithMetric_neg_roundSphere {n : ℕ} (x : RoundSphere n) :
    (-x).ofWithMetric = -x.ofWithMetric := rfl

@[simp, grind =] theorem roundSphereVal_neg {n : ℕ} (x : RoundSphere n) :
    roundSphereVal (-x) = -roundSphereVal x := rfl

/-- The tautological smooth `RiemannianIsometry` between `RoundSphere n` and
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` carrying its round `RiemannianBundle`. -/
def roundSphereUnitIso (n : ℕ) : RiemannianIsometry (𝓡 n) (𝓡 n) (RoundSphere n)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toDiffeomorph := WithMetric.diffeomorph (roundSphereMetric n) ∞
  inner_mfderiv' x v w := by
    rw [WithMetric.coe_diffeomorph, WithMetric.inner_def, roundSphereMetric_inner,
      inner_tangentSpace_sphere]

theorem roundSphereUnitIso_def (n : ℕ) :
    (roundSphereUnitIso n).toDiffeomorph = WithMetric.diffeomorph (roundSphereMetric n) ∞ := rfl

@[simp, grind =] theorem roundSphereUnitIso_apply (n : ℕ) (x : RoundSphere n) :
    roundSphereUnitIso n x = x.ofWithMetric := by
  change (WithMetric.diffeomorph (roundSphereMetric n) ∞) x = x.ofWithMetric
  rw [WithMetric.coe_diffeomorph]

@[simp, grind =] theorem roundSphereUnitIso_symm_apply (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (roundSphereUnitIso n).symm x = WithMetric.toWithMetric (roundSphereMetric n) x := by
  apply EquivLike.injective (roundSphereUnitIso n)
  rw [RiemannianIsometry.apply_symm_apply, roundSphereUnitIso_apply,
    WithMetric.ofWithMetric_toWithMetric]

/-- Extended Riemannian distance formula on `RoundSphere n` for `1 ≤ n`. -/
theorem riemannianEDist_roundSphere_eq_arccos {n : ℕ} (hn : 1 ≤ n) (x y : RoundSphere n) :
    Manifold.riemannianEDist (𝓡 n) x y =
      ENNReal.ofReal (Real.arccos ⟪roundSphereVal x, roundSphereVal y⟫_ℝ) := by
  rw [← (roundSphereUnitIso n).riemannianEDist_eq x y, roundSphereUnitIso_apply,
    roundSphereUnitIso_apply, Manifold.riemannianEDist_sphere_eq_arccos hn, roundSphereVal_def,
    roundSphereVal_def]

/-- **Intrinsic geodesic distance on `RoundSphere n`** (`n ≥ 1`):
`dist x y = arccos ⟪roundSphereVal x, roundSphereVal y⟫_ℝ`. -/
theorem dist_roundSphere_eq_arccos {n : ℕ} [NeZero n] (x y : RoundSphere n) :
    dist x y = Real.arccos ⟪roundSphereVal x, roundSphereVal y⟫_ℝ := by
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓡 n),
    riemannianEDist_roundSphere_eq_arccos (NeZero.one_le (n := n)),
    ENNReal.toReal_ofReal (Real.arccos_nonneg _)]

/-- Every pair of points on `RoundSphere n` (`n ≥ 1`) is at intrinsic distance at most `π`. -/
theorem dist_roundSphere_le_pi {n : ℕ} [NeZero n] (x y : RoundSphere n) : dist x y ≤ Real.pi := by
  rw [dist_roundSphere_eq_arccos]; exact Real.arccos_le_pi _

/-- Antipodal points on `RoundSphere n` (`n ≥ 1`) are at intrinsic geodesic distance `π`. -/
@[simp, grind =] theorem dist_roundSphere_neg_right {n : ℕ} [NeZero n] (x : RoundSphere n) :
    dist x (-x) = Real.pi := by
  rw [dist_roundSphere_eq_arccos, roundSphereVal_neg, inner_neg_right, inner_roundSphereVal_self,
    Real.arccos_neg_one]

/-- Extrinsic chordal distance is at most the intrinsic geodesic distance on `RoundSphere n`. -/
theorem norm_roundSphereVal_sub_le_dist {n : ℕ} [NeZero n] (x y : RoundSphere n) :
    ‖roundSphereVal x - roundSphereVal y‖ ≤ dist x y := by
  have hed := edist_le_riemannianEDist_sphere (n := n) x.ofWithMetric y.ofWithMetric
  rw [← roundSphereUnitIso_apply n x, ← roundSphereUnitIso_apply n y,
    (roundSphereUnitIso n).riemannianEDist_eq, ← IsRiemannianManifold.out (I := 𝓡 n) x y,
    edist_dist x y, roundSphereUnitIso_apply, roundSphereUnitIso_apply, Subtype.edist_eq,
    edist_dist, dist_eq_norm, ← roundSphereVal_def, ← roundSphereVal_def] at hed
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed

/-- The Riemann curvature tensor of `RoundSphere n`: `R(u, v) w = ⟪v, w⟫ u - ⟪u, w⟫ v`. -/
@[simp] theorem curvatureTensor_roundSphere {n : ℕ} (x : RoundSphere n)
    (u v w : TangentSpace (𝓡 n) x) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).curvatureTensor x u v w =
      inner ℝ v w • u - inner ℝ u w • v := by
  have hiso := (roundSphereUnitIso n).isLocalRiemannianIsometry
  apply hiso.mfderiv_injective x
  rw [hiso.mfderiv_curvatureTensor, curvatureTensor_sphere, map_sub, map_smul, map_smul,
    hiso.inner_mfderiv, hiso.inner_mfderiv]

/-- **Sectional curvature of `RoundSphere n`**: constant sectional curvature `1`. -/
theorem hasConstantSectionalCurvature_roundSphere (n : ℕ) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) 1 :=
  ((roundSphereUnitIso n).hasConstantSectionalCurvature_iff 1).mp
    hasConstantSectionalCurvature_sphere

/-- Sectional curvature on any linearly independent tangent pair on `RoundSphere n` equals `1`. -/
theorem sectionalCurvature_roundSphere {n : ℕ} (x : RoundSphere n)
    {u v : TangentSpace (𝓡 n) x} (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) x u v = 1 :=
  ((hasConstantSectionalCurvature_roundSphere n).hasSectionalCurvatureAt x).sectionalCurvature_eq
    u v huv

/-- **Ricci tensor of `RoundSphere n`**: `Ric(u, v) = (n - 1) ⟪u, v⟫`. -/
theorem ricciTensor_roundSphere {n : ℕ} (x : RoundSphere n) (u v : TangentSpace (𝓡 n) x) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).ricciTensor x u v =
      ((n : ℝ) - 1) * inner ℝ u v := by
  have hiso := (roundSphereUnitIso n).isLocalRiemannianIsometry
  rw [← hiso.ricciTensor_mfderiv x u v, ricciTensor_sphere, hiso.inner_mfderiv]

/-- Quadratic form of the Ricci tensor on `RoundSphere n`: `Ric(v, v) = (n - 1) ‖v‖²`. -/
theorem ricciTensor_roundSphere_self {n : ℕ} (x : RoundSphere n) (v : TangentSpace (𝓡 n) x) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).ricciTensor x v v = ((n : ℝ) - 1) * ‖v‖ ^ 2 := by
  rw [ricciTensor_roundSphere, real_inner_self_eq_norm_sq]

/-- **Scalar curvature of `RoundSphere n`**: `Scal = n (n - 1)`. -/
@[simp] theorem scalarCurvature_roundSphere {n : ℕ} (x : RoundSphere n) :
    (leviCivitaConnection (𝓡 n) (RoundSphere n)).scalarCurvature x = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [← (roundSphereUnitIso n).isLocalRiemannianIsometry.scalarCurvature_map x,
    scalarCurvature_sphere]

/-- Scalar curvature of `roundSphereMetric n` on the Euclidean unit sphere. -/
@[simp] theorem scalarCurvature_roundSphereMetric {n : ℕ}
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (roundSphereMetric n).scalarCurvature p = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [roundSphereMetric_def, scalarCurvature_sphereRoundMetric_ofLE]

/-- Total Riemannian volume of `RoundSphere n`, equal to `TauCeti.roundSphereVolume n`. -/
@[simp] theorem riemannianTotalVolume_roundSphere (n : ℕ) :
    riemannianTotalVolume (𝓡 n) (RoundSphere n) = roundSphereVolume n := by
  rw [(roundSphereUnitIso n).riemannianTotalVolume_eq,
    riemannianTotalVolume_sphere_eq_roundSphereVolume]

/-- Real Riemannian measure of `Set.univ` on `RoundSphere n`, equal to `roundSphereVolume n`. -/
@[simp] theorem riemannianVolume_roundSphere_univ_real (n : ℕ) :
    (riemannianVolume (𝓡 n) (RoundSphere n)).real Set.univ = roundSphereVolume n := by
  rw [← riemannianTotalVolume_def, riemannianTotalVolume_roundSphere]

private theorem unitSphereVolume_eq_roundSphereVolume_aux {n : ℕ} (hn : 1 ≤ n) :
    Manifold.unitSphereVolume n = roundSphereVolume (n - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hzero := Manifold.modelBallVolume_zero_curvature hn zero_le_one
  rw [Manifold.modelBallVolume_def, Manifold.modelBallRadius_of_nonpos le_rfl zero_le_one] at hzero
  simp_rw [Manifold.modelSine_zero_left] at hzero
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [integral_pow, zero_pow (by omega), sub_zero, one_pow, hn1, one_div,
    mul_inv_eq_iff_eq_mul₀ (by positivity)] at hzero
  have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere_real_apply_univ
  rw [Measure.real, toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace_fin, Measure.real] at h1
  rw [roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hn1]; linarith

/-- For `1 ≤ n`, the real Riemannian volume of `RoundSphere n` equals the Bishop–Gromov model ball
volume `Manifold.modelBallVolume n 1 π`. -/
theorem riemannianVolume_roundSphere_univ_real_eq_modelBallVolume {n : ℕ} (hn : 1 ≤ n) :
    (riemannianVolume (𝓡 n) (RoundSphere n)).real Set.univ =
      Manifold.modelBallVolume n 1 Real.pi := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let z₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0)⟩
  have hpol := integral_comp_sphereDist_riemannianVolume (E := E) hn z₀ (fun _ ↦ (1 : ℝ))
  have hlhs : ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ)
      ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1) = roundSphereVolume n := by
    rw [integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def,
      riemannianTotalVolume_sphere_eq_roundSphereVolume]
  rw [riemannianVolume_roundSphere_univ_real, Manifold.modelBallVolume_def,
    Manifold.modelBallRadius_of_pos zero_lt_one Real.pi_pos.le, Real.sqrt_one, div_one, min_self,
    show (fun r ↦ (Manifold.modelSine 1 r) ^ (n - 1)) = fun r ↦ Real.sin r ^ (n - 1)
      from funext fun r ↦ by simp [Manifold.modelSine_of_pos zero_lt_one],
    unitSphereVolume_eq_roundSphereVolume_aux hn]
  simp only [smul_eq_mul, mul_one] at hpol
  rw [hlhs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    at hpol; exact hpol

/-- Typeclass-driven variant of `riemannianVolume_roundSphere_univ_real_eq_modelBallVolume`. -/
theorem riemannianVolume_roundSphere_univ_real_eq_modelBallVolume_of_neZero (n : ℕ) [NeZero n] :
    (riemannianVolume (𝓡 n) (RoundSphere n)).real Set.univ =
      Manifold.modelBallVolume n 1 Real.pi :=
  riemannianVolume_roundSphere_univ_real_eq_modelBallVolume (NeZero.one_le (n := n))

/-- The canonical outward-normal smooth orientation on `RoundSphere n`, transported along
`roundSphereUnitIso n` from the standard orientation of `ℝ^{n+1}`. -/
def roundSphereOrientation (n : ℕ) : Manifold.Orientation (𝓡 n) (RoundSphere n) (Fin n) :=
  ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.sphereOrientation).pullback
    ((roundSphereUnitIso n).toDiffeomorph.contMDiff.of_le (by simp))
    (fun _ ↦ (roundSphereUnitIso n).toDiffeomorph.isInvertible_mfderiv (by simp)) (by simp)

theorem roundSphereOrientation_def (n : ℕ) : roundSphereOrientation n =
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.sphereOrientation).pullback
      ((roundSphereUnitIso n).toDiffeomorph.contMDiff.of_le (by simp))
      (fun _ ↦ (roundSphereUnitIso n).toDiffeomorph.isInvertible_mfderiv (by simp)) (by simp) := rfl

/-- `roundSphereUnitIso n` preserves the canonical outward-normal orientation everywhere. -/
theorem isOrientationPreservingAt_roundSphereUnitIso (n : ℕ) (x : RoundSphere n) :
    Manifold.Orientation.IsOrientationPreservingAt (roundSphereOrientation n)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.sphereOrientation
      (roundSphereUnitIso n) x :=
  Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

end UnitRoundSphere

/-! ### 2. Intrinsic Radius-`δ` Round `n`-Sphere `RoundSphereOfRadius n δ hδ` -/

section RadiusRoundSphere

/-- The smooth (`C^∞`) round Riemannian metric of radius `δ > 0` on the Euclidean unit `n`-sphere,
equal to `δ²` times the unit round metric. -/
def roundSphereOfRadiusMetric (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
  sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) δ hδ

theorem roundSphereOfRadiusMetric_def (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    roundSphereOfRadiusMetric n δ hδ =
      sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) δ hδ := rfl

@[simp, grind =] theorem roundSphereOfRadiusMetric_inner (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (v w : TangentSpace (𝓡 n) x) :
    (roundSphereOfRadiusMetric n δ hδ).inner x v w = δ ^ 2 * inner ℝ
      (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x v)
      (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x w) := by
  rw [roundSphereOfRadiusMetric_def, sphereRoundMetricOfRadius_inner, inner_tangentSpace_sphere]

/-- The intrinsic round `n`-sphere of radius `δ > 0`. -/
abbrev RoundSphereOfRadius (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : Type :=
  WithMetric (roundSphereOfRadiusMetric n δ hδ)

/-- `RoundSphereOfRadius n δ hδ` is Hausdorff. -/
instance instT2SpaceRoundSphereOfRadius (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    T2Space (RoundSphereOfRadius n δ hδ) :=
  (WithMetric.homeomorph (roundSphereOfRadiusMetric n δ hδ)).isEmbedding.t2Space

/-- `RoundSphereOfRadius n δ hδ` has a second-countable topology. -/
instance instSecondCountableTopologyRoundSphereOfRadius (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    SecondCountableTopology (RoundSphereOfRadius n δ hδ) :=
  (WithMetric.homeomorph (roundSphereOfRadiusMetric n δ hδ)).isEmbedding.secondCountableTopology

/-- `RoundSphereOfRadius n δ hδ` is nonempty for every `n : ℕ`. -/
instance instNonemptyRoundSphereOfRadius (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (RoundSphereOfRadius n δ hδ) :=
  ⟨WithMetric.toWithMetric (roundSphereOfRadiusMetric n δ hδ) ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := _)).1 0)⟩⟩

/-- For `n ≥ 1`, `RoundSphereOfRadius n δ hδ` is connected. -/
instance instConnectedSpaceRoundSphereOfRadius (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 < δ) :
    ConnectedSpace (RoundSphereOfRadius n δ hδ) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    connectedSpace_euclideanSphere (by have := NeZero.pos n; omega)
  exact (WithMetric.homeomorph (roundSphereOfRadiusMetric n δ hδ)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (roundSphereOfRadiusMetric n δ hδ)).symm.continuous

/-- For `n ≥ 1`, `RoundSphereOfRadius n δ hδ` carries its intrinsic geodesic `MetricSpace`. -/
@[reducible] instance instMetricSpaceRoundSphereOfRadius (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 < δ) :
    MetricSpace (RoundSphereOfRadius n δ hδ) :=
  MetricSpace.ofRiemannianMetric (𝓡 n) (RoundSphereOfRadius n δ hδ)

/-- For `n ≥ 1`, the distance on `RoundSphereOfRadius n δ hδ` is compatible with its metric. -/
instance instIsRiemannianManifoldRoundSphereOfRadius (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 < δ) :
    IsRiemannianManifold (𝓡 n) (RoundSphereOfRadius n δ hδ) := ⟨fun _ _ ↦ rfl⟩

/-- For `n ≥ 1`, `RoundSphereOfRadius n δ hδ` is a proper metric space. -/
instance instProperSpaceRoundSphereOfRadius (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 < δ) :
    ProperSpace (RoundSphereOfRadius n δ hδ) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (RoundSphereOfRadius n δ hδ))
  exact ((Manifold.tfae_expDomain_eq_univ (I := 𝓡 n) p).out 1 2).mp
    (Manifold.expDomain_eq_univ_of_compactSpace p)

/-- The canonical identity diffeomorphism from `RoundSphereOfRadius n δ hδ` to `RoundSphere n`. -/
def toRoundSphere {n : ℕ} {δ : ℝ} {hδ : 0 < δ} :
    RoundSphereOfRadius n δ hδ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ RoundSphere n :=
  WithMetric.diffeomorphWithMetric (roundSphereOfRadiusMetric n δ hδ) (roundSphereMetric n) ∞

theorem toRoundSphere_def {n : ℕ} {δ : ℝ} {hδ : 0 < δ} :
    toRoundSphere (n := n) (δ := δ) (hδ := hδ) = WithMetric.diffeomorphWithMetric
      (roundSphereOfRadiusMetric n δ hδ) (roundSphereMetric n) ∞ := rfl

@[simp, grind =] theorem toRoundSphere_apply {n : ℕ} {δ : ℝ} {hδ : 0 < δ}
    (x : RoundSphereOfRadius n δ hδ) :
    toRoundSphere x = WithMetric.toWithMetric (roundSphereMetric n) x.ofWithMetric :=
  WithMetric.diffeomorphWithMetric_apply _ ∞ x

@[simp, grind =] theorem toRoundSphere_symm_apply {n : ℕ} {δ : ℝ} {hδ : 0 < δ} (x : RoundSphere n) :
    (toRoundSphere (n := n) (δ := δ) (hδ := hδ)).symm x =
      WithMetric.toWithMetric (roundSphereOfRadiusMetric n δ hδ) x.ofWithMetric := by
  rw [toRoundSphere_def, WithMetric.diffeomorphWithMetric_symm,
    WithMetric.diffeomorphWithMetric_apply]

@[grind =] theorem ofWithMetric_toRoundSphere {n : ℕ} {δ : ℝ} {hδ : 0 < δ}
    (x : RoundSphereOfRadius n δ hδ) : (toRoundSphere x).ofWithMetric = x.ofWithMetric := by
  rw [toRoundSphere_apply, WithMetric.ofWithMetric_toWithMetric]

/-- The inner product on `RoundSphereOfRadius n δ hδ` is `δ²` times the unit-sphere inner product.
-/
theorem inner_roundSphereOfRadius_eq {n : ℕ} {δ : ℝ} {hδ : 0 < δ}
    (x : RoundSphereOfRadius n δ hδ) (v w : TangentSpace (𝓡 n) x) :
    inner ℝ v w = δ ^ 2 * inner ℝ (mfderiv (𝓡 n) (𝓡 n) toRoundSphere x v)
      (mfderiv (𝓡 n) (𝓡 n) toRoundSphere x w) := by
  rw [WithMetric.inner_def x v w, WithMetric.inner_def (toRoundSphere x),
    roundSphereOfRadiusMetric_inner, roundSphereMetric_inner]
  let F : RoundSphereOfRadius n δ hδ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    WithMetric.ofWithMetric ∘ ⇑toRoundSphere
  have hF : F = WithMetric.ofWithMetric := funext ofWithMetric_toRoundSphere
  have h1 := mfderiv_comp_apply x
    (WithMetric.contMDiff_ofWithMetric (k := 1).mdifferentiable one_ne_zero (toRoundSphere x))
    (toRoundSphere.mdifferentiable (by simp) x) v
  have h2 := mfderiv_comp_apply x
    (WithMetric.contMDiff_ofWithMetric (k := 1).mdifferentiable one_ne_zero (toRoundSphere x))
    (toRoundSphere.mdifferentiable (by simp) x) w
  change δ ^ 2 * _ = δ ^ 2 * inner ℝ (mvfderiv (𝓡 n) Subtype.val (F x)
      (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric (toRoundSphere x)
        (mfderiv (𝓡 n) (𝓡 n) toRoundSphere x v)))
    (mvfderiv (𝓡 n) Subtype.val (F x)
      (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric (toRoundSphere x)
        (mfderiv (𝓡 n) (𝓡 n) toRoundSphere x w)))
  rw [← h1, ← h2]
  change δ ^ 2 * _ = δ ^ 2 * inner ℝ (mvfderiv (𝓡 n) Subtype.val (F x) (mfderiv (𝓡 n) (𝓡 n) F x v))
    (mvfderiv (𝓡 n) Subtype.val (F x) (mfderiv (𝓡 n) (𝓡 n) F x w))
  rw [hF]

/-- Tangent-vector norm rescaling between `RoundSphereOfRadius n δ hδ` and `RoundSphere n`. -/
theorem norm_roundSphereOfRadius_eq {n : ℕ} {δ : ℝ} {hδ : 0 < δ}
    (x : RoundSphereOfRadius n δ hδ) (v : TangentSpace (𝓡 n) x) :
    ‖v‖ = δ * ‖mfderiv (𝓡 n) (𝓡 n) toRoundSphere x v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_roundSphereOfRadius_eq,
    Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]

/-- Scalar curvature of `roundSphereOfRadiusMetric n δ hδ`: `n (n - 1) / δ²`. -/
@[simp] theorem scalarCurvature_roundSphereOfRadiusMetric {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (roundSphereOfRadiusMetric n δ hδ).scalarCurvature p = (n : ℝ) * ((n : ℝ) - 1) / δ ^ 2 := by
  rw [roundSphereOfRadiusMetric_def, scalarCurvature_sphereRoundMetricOfRadius]

private theorem curvatureTensor_roundSphereOfRadius {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : RoundSphereOfRadius n δ hδ) (w u v : TangentSpace (𝓡 n) x) :
    (leviCivitaConnection (𝓡 n) (RoundSphereOfRadius n δ hδ)).curvatureTensor x w u v =
      (δ ^ 2)⁻¹ • (inner ℝ u v • w - inner ℝ w v • u) := by
  let g := roundSphereOfRadiusMetric n δ hδ
  let Rb : RiemannianBundle
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) y) :=
    ⟨g.toRiemannianMetric⟩
  let Rcb : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let Φ : @RiemannianIsometry _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) (RoundSphereOfRadius n δ hδ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) _ _ _ _ _ Rb :=
    { toDiffeomorph := WithMetric.diffeomorph g ∞
      inner_mfderiv' := fun p a b ↦ by rw [WithMetric.coe_diffeomorph, WithMetric.inner_def]; rfl }
  have hiso : @IsLocalRiemannianIsometry _ _ _ _ _ (𝓡 n) _ _ _ _ _ _ _ _ _ (𝓡 n) _ _ _ Rb Φ :=
    @RiemannianIsometry.isLocalRiemannianIsometry _ _ _ _ _ (𝓡 n) _ _ _ _ _ _ _ _ _ (𝓡 n) _ _ _ Rb Φ
  have hcurv := ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq g (δ ^ 2)⁻¹
    (isConstantCurvatureTensor_sphereRoundMetricOfRadius hδ)
  apply (@IsLocalRiemannianIsometry.mfderiv_injective _ _ _ _ _ (𝓡 n) _ _ _ _ _ _ _ _ _ (𝓡 n)
    _ _ _ Rb _ hiso x)
  rw [@IsLocalRiemannianIsometry.mfderiv_curvatureTensor _ _ _ _ _ _ (𝓡 n) _ _ _ _ _ _
    _ _ _ _ _ _ (𝓡 n) _ _ _ _ Rb Rcb _ _ _ hiso x w u v, hcurv]
  simp only [map_smul, map_sub, @IsLocalRiemannianIsometry.inner_mfderiv _ _ _ _ _ (𝓡 n) _ _ _ _
    _ _ _ _ _ (𝓡 n) _ _ _ Rb _ hiso]

/-- **Sectional curvature of `RoundSphereOfRadius n δ hδ`**: constant sectional curvature `1 / δ²`.
-/
theorem hasConstantSectionalCurvature_roundSphereOfRadius (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (leviCivitaConnection (𝓡 n) (RoundSphereOfRadius n δ hδ)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) (δ ^ 2)⁻¹ :=
  (leviCivitaConnection (𝓡 n)
    (RoundSphereOfRadius n δ hδ)).hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
      (isMetricCompatible_leviCivitaConnection (𝓡 n)) (δ ^ 2)⁻¹
      (curvatureTensor_roundSphereOfRadius hδ)

/-- **Scalar curvature of `RoundSphereOfRadius n δ hδ`**: `Scal = n (n - 1) / δ²`. -/
@[simp] theorem scalarCurvature_roundSphereOfRadius {n : ℕ} {δ : ℝ} {hδ : 0 < δ}
    (x : RoundSphereOfRadius n δ hδ) :
    (leviCivitaConnection (𝓡 n) (RoundSphereOfRadius n δ hδ)).scalarCurvature x =
      (n : ℝ) * ((n : ℝ) - 1) / δ ^ 2 := by
  have hdim : finrank ℝ (TangentSpace (𝓡 n) x) = n := by
    rw [finrank_tangentSpace, finrank_euclideanSpace_fin]
  rw [(leviCivitaConnection (𝓡 n)
    (RoundSphereOfRadius n δ hδ)).scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub
      x (δ ^ 2)⁻¹ (curvatureTensor_roundSphereOfRadius hδ x), hdim, div_eq_mul_inv]

/-- Quadratic form of the Ricci tensor on `RoundSphereOfRadius n δ hδ`:
`Ric(v, v) = ((n - 1) / δ²) ‖v‖²`. -/
theorem ricciTensor_roundSphereOfRadius_self {n : ℕ} {δ : ℝ} {hδ : 0 < δ}
    (x : RoundSphereOfRadius n δ hδ) (v : TangentSpace (𝓡 n) x) :
    (leviCivitaConnection (𝓡 n) (RoundSphereOfRadius n δ hδ)).ricciTensor x v v =
      ((n : ℝ) - 1) / δ ^ 2 * ‖v‖ ^ 2 := by
  have hdim : finrank ℝ (TangentSpace (𝓡 n) x) = n := by
    rw [finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hric := (leviCivitaConnection (𝓡 n)
    (RoundSphereOfRadius n δ hδ)).ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub
      x (δ ^ 2)⁻¹ (curvatureTensor_roundSphereOfRadius hδ x)
  have hv := LinearMap.congr_fun (LinearMap.congr_fun hric v) v
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
    hdim] at hv; rw [hv, div_eq_mul_inv]

private theorem pathELength_roundSphereOfRadius {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (γ : ℝ → RoundSphereOfRadius n δ hδ) (a b : ℝ) :
    Manifold.pathELength (𝓡 n) γ a b =
      ENNReal.ofReal δ * Manifold.pathELength (𝓡 n) (toRoundSphere ∘ γ) a b := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
  · have hder := mfderiv_comp_apply t (toRoundSphere.mdifferentiable (by simp) (γ t)) hγ 1
    rw [← ofReal_norm, ← ofReal_norm, hder, ← ENNReal.ofReal_mul hδ.le,
      ← norm_roundSphereOfRadius_eq]
  · have hcomp : ¬MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (toRoundSphere ∘ γ) t :=
      mt (toRoundSphere.mdifferentiableAt_comp_iff (by simp)).1 hγ
    rw [mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hcomp]; simp

/-- Extended Riemannian distance on `RoundSphereOfRadius n δ hδ` scales by `δ`. -/
theorem riemannianEDist_roundSphereOfRadius {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x y : RoundSphereOfRadius n δ hδ) :
    Manifold.riemannianEDist (𝓡 n) x y =
      ENNReal.ofReal δ * Manifold.riemannianEDist (𝓡 n) (toRoundSphere x) (toRoundSphere y) := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
    have hd_lt : Manifold.riemannianEDist (𝓡 n) (toRoundSphere x) (toRoundSphere y) < ⊤ :=
      ENNReal.lt_top_of_mul_ne_top_right hfin.ne (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt
      (ENNReal.lt_add_right hd_lt.ne (ENNReal.ofReal_pos.mpr
        (div_pos (by exact_mod_cast hε) hδ)).ne')
    let σ : ℝ → RoundSphereOfRadius n δ hδ := toRoundSphere.symm ∘ γ
    have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 σ (Icc 0 1) :=
      ContMDiff.comp_contMDiffOn (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓡 n)
        (toRoundSphere.symm.contMDiff.of_le (by simp)) hγ
    calc Manifold.riemannianEDist (𝓡 n) x y
        ≤ Manifold.pathELength (𝓡 n) σ 0 1 :=
          Manifold.riemannianEDist_le_pathELength hσ (by simp [σ, h0]) (by simp [σ, h1]) zero_le_one
      _ = ENNReal.ofReal δ * Manifold.pathELength (𝓡 n) γ 0 1 := by
          rw [pathELength_roundSphereOfRadius hδ,
            show toRoundSphere ∘ σ = γ from funext fun t ↦ toRoundSphere.apply_symm_apply (γ t)]
      _ ≤ ENNReal.ofReal δ * (Manifold.riemannianEDist (𝓡 n) (toRoundSphere x) (toRoundSphere y) +
            ENNReal.ofReal ((ε : ℝ) / δ)) := mul_le_mul_of_nonneg_left hlen.le bot_le
      _ = ENNReal.ofReal δ * Manifold.riemannianEDist (𝓡 n) (toRoundSphere x) (toRoundSphere y) +
            ε := by
          rw [mul_add, ← ENNReal.ofReal_mul hδ.le, mul_div_cancel₀ _ hδ.ne',
            ENNReal.ofReal_coe_nnreal]
  · refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    rw [pathELength_roundSphereOfRadius hδ]
    exact mul_le_mul_of_nonneg_left (Manifold.riemannianEDist_le_pathELength
      (ContMDiff.comp_contMDiffOn (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓡 n)
        (toRoundSphere.contMDiff.of_le (by simp)) hγ)
      (by simp [h0]) (by simp [h1]) zero_le_one) bot_le

/-- **Intrinsic geodesic distance on `RoundSphereOfRadius n δ hδ`** (`n ≥ 1`):
`dist x y = δ * dist (toRoundSphere x) (toRoundSphere y)`. -/
theorem dist_roundSphereOfRadius {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (x y : RoundSphereOfRadius n δ hδ) :
    dist x y = δ * dist (toRoundSphere x) (toRoundSphere y) := by
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓡 n),
    IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := 𝓡 n),
    riemannianEDist_roundSphereOfRadius hδ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]

/-- Explicit inner-product formula for the geodesic distance on `RoundSphereOfRadius n δ hδ`. -/
theorem dist_roundSphereOfRadius_eq_mul_arccos {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (x y : RoundSphereOfRadius n δ hδ) :
    dist x y = δ * Real.arccos ⟪(x.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))),
      (y.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ := by
  rw [dist_roundSphereOfRadius hδ, dist_roundSphere_eq_arccos, roundSphereVal_def,
    roundSphereVal_def, ofWithMetric_toRoundSphere, ofWithMetric_toRoundSphere]

/-- Canonical outward-normal smooth orientation on `RoundSphereOfRadius n δ hδ`. -/
def roundSphereOfRadiusOrientation (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Manifold.Orientation (𝓡 n) (RoundSphereOfRadius n δ hδ) (Fin n) :=
  (roundSphereOrientation n).pullback (toRoundSphere.contMDiff.of_le (by simp))
    (fun _ ↦ toRoundSphere.isInvertible_mfderiv (by simp)) (by simp)

end RadiusRoundSphere

/-! ### 3. Universe-Polymorphic Smooth Mapping Degree `smoothDegree` -/

section SmoothDegree
section GeneralStackOfRecords

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ}

private theorem integrableTopForm_and_integralTopForm_sheet_gen [T2Space M]
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n)) {f : M → N}
    (hf : ContMDiff I J 1 f) (e : OpenPartialHomeomorph M N) (hfe : EqOn f e e.source) {x : M}
    (hx : IsRegularPoint I J f x) (hsgn : ∀ z ∈ e.source,
      Manifold.Orientation.orientationSign o o' f z = Manifold.Orientation.orientationSign o o' f x)
    {φ : RoughForm J N ℝ n} {ψ : RoughForm I M ℝ n} (hφ : IntegrableTopForm φ)
    (hφt : _root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) φ ⊆ e.target)
    (hψ0 : ∀ z ∉ e.source, ψ z = 0) (hψφ : ∀ z ∈ e.source, ψ z = mpullback I J f φ z) :
    IntegrableTopForm ψ ∧ integralTopForm o ψ =
      Manifold.Orientation.orientationSign o o' f x * integralTopForm o' φ := by
  have hdim : finrank ℝ E = finrank ℝ E' := o.card_eq.symm.trans o'.card_eq
  set K := _root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) φ
  have hK : IsCompact (e.symm '' K) :=
    hφ.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hφt)
  have hψs : _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) ψ ⊆ e.source := by
    refine (closure_minimal (fun z hz ↦ ?_) hK.isClosed).trans
      (image_subset_iff.mpr fun q hq ↦ e.map_target (hφt hq))
    have hzs : z ∈ e.source := by_contra fun h ↦ hz (hψ0 z h)
    have hfz : f z ∈ K := by_contra fun h ↦ hz ((hψφ z hzs).trans
      (mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport h)))
    exact ⟨f z, hfz, by rw [hfe hzs, e.left_inv hzs]⟩
  refine ⟨e.integrableTopForm_of_eq_mpullback hfe
    (fun z _ ↦ hf.mdifferentiable one_ne_zero z) hdim hφ hφt hψs hψφ, ?_⟩
  rcases Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one_of_isRegularPoint
      (o := o) (o' := o') hx with h | h
  · rw [h, Int.cast_one, one_mul]
    exact e.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt hfe
      (fun z hz ↦ Manifold.Orientation.orientationSign_eq_one_iff.mp ((hsgn z hz).trans h))
      hφ hφt hψs hψφ
  · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact e.integralTopForm_of_eq_mpullback_of_isOrientationReversingAt hfe
      (fun z hz ↦ Manifold.Orientation.orientationSign_eq_neg_one_iff.mp ((hsgn z hz).trans h))
      hφ hφt hψs hψφ

private theorem exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul_gen
    [CompactSpace M] [T2Space M] [T2Space N] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J 1 f) {y : N} (hy : IsRegularValue I J f y) :
    ∃ V ∈ 𝓝 y, ∀ φ : RoughForm J N ℝ n, IntegrableTopForm φ →
      _root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) φ ⊆ V →
        integralTopForm o (mpullback I J f φ) =
          degreeAtRegularValue o o' f y * integralTopForm o' φ := by
  classical
  have hdim : finrank ℝ E = finrank ℝ E' := o.card_eq.symm.trans o'.card_eq
  set s := (hy.finite_preimage hdim hf.continuous).toFinset
  have hs (x : M) : x ∈ s ↔ f x = y := by simp [s]
  obtain ⟨U, hU, hUd⟩ := s.finite_toSet.t2_separation
  have key (x : s) : ∃ e : OpenPartialHomeomorph M N, (x : M) ∈ e.source ∧ EqOn f e e.source ∧
      e.source ⊆ U x ∧ ∀ z ∈ e.source, Manifold.Orientation.orientationSign o o' f z =
        Manifold.Orientation.orientationSign o o' f x := by
    obtain ⟨D, hD⟩ := (isRegularPoint_iff_isInvertible_mfderiv hdim).mp
      (hy.isRegularPoint ((hs x).mp x.2))
    have hld : IsLocalDiffeomorphAt I J 1 f x := isLocalDiffeomorphAt_of_mfderiv_eq
      hf.contMDiffOn isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint le_rfl hD
    have hlh : IsLocalHomeomorphOn f {(x : M)} := ((isLocalDiffeomorphOn_iff _).mpr fun z ↦
      (mem_singleton_iff.mp z.2) ▸ hld).isLocalHomeomorphOn
    obtain ⟨Φ, hxΦ, hfΦ⟩ := hlh x rfl
    obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp (inter_mem ((hU x).2.mem_nhds (hU x).1)
      (Manifold.Orientation.eventually_orientationSign_eq (o := o) (o' := o')
        hf.contMDiffAt ⟨D, hD⟩))
    exact ⟨Φ.restrOpen W hWo, ⟨hxΦ, hxW⟩, fun z _ ↦ congrFun hfΦ z,
      fun z hz ↦ (hWsub hz.2).1, fun z hz ↦ (hWsub hz.2).2⟩
  choose e hxe hfe hU' hsgn using key
  have hdisj : Pairwise fun x x' ↦ Disjoint (e x).source (e x').source :=
    fun x x' hxx' ↦ (hUd x.2 x'.2 (Subtype.coe_injective.ne hxx')).mono (hU' x) (hU' x')
  have hE := hf.continuous.isClosedMap.eventually_nhds_fiber (p := (· ∈ ⋃ x, (e x).source)) y
    fun z hz ↦ (isOpen_iUnion fun x ↦ (e x).open_source).mem_nhds
      (mem_iUnion.mpr ⟨⟨z, (hs z).mpr hz⟩, hxe _⟩)
  set V := (⋂ x, (e x).target) ∩ {y' | ∀ z ∈ f ⁻¹' {y'}, z ∈ ⋃ x, (e x).source}
  have hV : V ∈ 𝓝 y := inter_mem (Filter.iInter_mem.mpr fun x ↦ (e x).open_target.mem_nhds <| by
    rw [← (hs x).mp x.2, hfe x (hxe x)]; exact (e x).map_source (hxe x)) hE
  refine ⟨V, hV, fun φ hφ hφV ↦ ?_⟩
  let ψ (x : s) : RoughForm I M ℝ n := fun z ↦
    (e x).source.indicator (fun _ ↦ (1 : ℝ)) z • mpullback I J f φ z
  have hψ_eq (x : s) (z : M) (hz : z ∈ (e x).source) : ψ x z = mpullback I J f φ z := by
    simp only [ψ, indicator_of_mem hz, one_smul]
  have hψ_zero (x : s) (z : M) (hz : z ∉ (e x).source) : ψ x z = 0 := by
    simp only [ψ, indicator_of_notMem hz, zero_smul]
  have hsheet (x : s) := integrableTopForm_and_integralTopForm_sheet_gen o o' hf (e x) (hfe x)
    (hy.isRegularPoint ((hs x).mp x.2)) (hsgn x) hφ
    (hφV.trans (inter_subset_left.trans (iInter_subset _ x))) (hψ_zero x) (hψ_eq x)
  have hsum : mpullback I J f φ = ∑ x, ψ x := by
    funext z; rw [Finset.sum_apply]
    by_cases hz : ∃ x, z ∈ (e x).source
    · obtain ⟨x, hx⟩ := hz
      rw [Finset.sum_eq_single x (fun x' _ hx' ↦ hψ_zero x' z fun h ↦
        (hdisj hx').le_bot ⟨h, hx⟩) (by simp), hψ_eq x z hx]
    · simp only [not_exists] at hz
      rw [Finset.sum_eq_zero fun x _ ↦ hψ_zero x z (hz x)]
      refine mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport fun hfz ↦ ?_)
      obtain ⟨x, hx⟩ := mem_iUnion.mp ((hφV hfz).2 z rfl); exact hz x hx
  rw [hsum, integralTopForm_sum o ψ Finset.univ fun x _ ↦ (hsheet x).1,
    degreeAtRegularValue_eq_sum hs, Int.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun x _ ↦ (hsheet x).2

end GeneralStackOfRecords

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [ConnectedSpace N]
  {n : ℕ}

/-- **Universe-polymorphic smooth mapping degree** of a smooth map `f : M → N` between closed
oriented smooth `n`-manifolds with connected target `N`. Both `M` and `N` may live in arbitrary
universes and be modeled on distinct `n`-dimensional real normed spaces `E` and `E'`. -/
def smoothDegree (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f) : ℤ :=
  degreeAtRegularValue o o' f (dense_isRegularValue (o.card_eq.symm.trans o'.card_eq)
    (hf.mdifferentiable (by simp))).nonempty.some

omit [BoundarylessManifold I M] [T2Space M] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
theorem smoothDegree_def (o : Manifold.Orientation I M (Fin n))
    (o' : Manifold.Orientation J N (Fin n)) {f : M → N} (hf : ContMDiff I J ∞ f) :
    smoothDegree o o' hf = degreeAtRegularValue o o' f
      (dense_isRegularValue (o.card_eq.symm.trans o'.card_eq)
        (hf.mdifferentiable (by simp))).nonempty.some := rfl

omit [BoundarylessManifold I M] [T2Space M] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
private theorem isRegularValue_smoothDegreeChoice
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f) :
    IsRegularValue I J f (dense_isRegularValue (o.card_eq.symm.trans o'.card_eq)
      (hf.mdifferentiable (by simp))).nonempty.some :=
  (dense_isRegularValue (o.card_eq.symm.trans o'.card_eq)
    (hf.mdifferentiable (by simp))).nonempty.some_mem

private theorem integralTopForm_mpullback_eq_ratio_mul
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f)
    {θ : compactlySupportedClosedForms J N n} (hθ : integralTopForm o' θ.1.1 = 1)
    (φ : SmoothForm J N ℝ n) :
    integralTopForm o (SmoothForm.mpullback f hf φ).1 =
      integralTopForm o (SmoothForm.mpullback f hf θ.1).1 * integralTopForm o' φ.1 := by
  have hφc : φ ∈ compactlySupportedForms J N n :=
    (mem_compactlySupportedForms J).mpr (isClosed_tsupport _).isCompact
  have hθc : θ.1 ∈ compactlySupportedForms J N n :=
    ((mem_compactlySupportedClosedForms J).mp θ.2).1
  set c := integralTopForm o' φ.1
  have hex : φ + (-c) • θ.1 ∈ exactCompactlySupportedForms J N n := by
    refine (mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero o'
      (add_mem hφc (Submodule.smul_mem _ _ hθc))).2 ?_
    rw [Submodule.coe_add, Submodule.coe_smul, integralTopForm_add o'
      (φ.isSmoothForm.of_le (by simp)) ((θ.1.isSmoothForm.smul (-c)).of_le (by simp))
      ((mem_compactlySupportedForms J).mp hφc)
      (((mem_compactlySupportedForms J).mp hθc).of_isClosed_subset (isClosed_tsupport _)
        (RoughForm.tsupport_smul_subset _ _)), integralTopForm_smul, hθ]; ring
  have hzero : integralTopForm o (SmoothForm.mpullback f hf (φ + (-c) • θ.1)).1 = 0 :=
    integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o
      (SmoothForm.mpullback_mem_exactCompactlySupportedForms f hf hf.continuous.isProperMap hex)
  rw [map_add, map_smul, Submodule.coe_add, integralTopForm_add o
      ((SmoothForm.mpullback f hf φ).isSmoothForm.of_le (by simp))
      (((-c) • SmoothForm.mpullback f hf θ.1).isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact,
    Submodule.coe_smul, integralTopForm_smul] at hzero; linarith

private theorem integralTopForm_mpullback_normalized_eq_degreeAtRegularValue
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f)
    {θ : compactlySupportedClosedForms J N n} (hθ : integralTopForm o' θ.1.1 = 1)
    {y : N} (hy : IsRegularValue I J f y) :
    integralTopForm o (SmoothForm.mpullback f hf θ.1).1 = degreeAtRegularValue o o' f y := by
  obtain ⟨V, hV, hdeg⟩ := exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul_gen
    o o' (hf.of_le (by simp)) hy
  obtain ⟨ψ, hψV, hψ1⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y hV
  have hψ_int : IntegrableTopForm ψ.1.1 := by
    let : MeasurableSpace E' := borel E'; have : BorelSpace E' := ⟨rfl⟩
    exact (ψ.1.isSmoothForm.of_le zero_le).integrableTopForm (isClosed_tsupport _).isCompact
      (finBasisOfFinrankEq ℝ E' (by simpa using o'.card_eq.symm))
  have h1 := integralTopForm_mpullback_eq_ratio_mul o o' hf hθ ψ.1
  have h2 := hdeg ψ.1.1 hψ_int hψV
  rw [SmoothForm.coe_mpullback, hψ1, mul_one] at h1; rw [hψ1, mul_one] at h2; exact h1.symm.trans h2

/-- **`smoothDegree` equals `degreeAtRegularValue` at every regular value**. -/
theorem smoothDegree_eq_degreeAtRegularValue
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f) {y : N} (hy : IsRegularValue I J f y) :
    smoothDegree o o' hf = degreeAtRegularValue o o' f y := by
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  obtain ⟨θ, -, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y₀ univ_mem
  apply Int.cast_injective (α := ℝ)
  rw [smoothDegree_def, ← integralTopForm_mpullback_normalized_eq_degreeAtRegularValue o o' hf hθ
      (isRegularValue_smoothDegreeChoice o o' hf),
    ← integralTopForm_mpullback_normalized_eq_degreeAtRegularValue o o' hf hθ hy]

/-- **Top-form pullback integration formula for `smoothDegree`**:
`∫_M f^* φ = smoothDegree o o' hf * ∫_N φ`. -/
theorem integralTopForm_mpullback_eq_smoothDegree_mul
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f) (φ : SmoothForm J N ℝ n) :
    integralTopForm o (SmoothForm.mpullback f hf φ).1 =
      smoothDegree o o' hf * integralTopForm o' φ.1 := by
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  obtain ⟨θ, -, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y₀ univ_mem
  rw [integralTopForm_mpullback_eq_ratio_mul o o' hf hθ φ,
    integralTopForm_mpullback_normalized_eq_degreeAtRegularValue o o' hf hθ
      (isRegularValue_smoothDegreeChoice o o' hf), ← smoothDegree_def]

/-- **Nonzero smooth degree implies surjectivity**: `smoothDegree o o' hf ≠ 0 → Surjective f`. -/
theorem surjective_of_smoothDegree_ne_zero
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f) (hdeg : smoothDegree o o' hf ≠ 0) : Surjective f := by
  by_contra hsurj
  obtain ⟨y, hy⟩ : ∃ y, y ∉ range f := by simpa only [Surjective, mem_range, not_forall] using hsurj
  have hreg : IsRegularValue I J f y := isRegularValue_iff.mpr fun x hx ↦ (hy ⟨x, hx⟩).elim
  exact hdeg ((smoothDegree_eq_degreeAtRegularValue o o' hf hreg).trans
    (degreeAtRegularValue_of_notMem_range hy))

/-- A non-surjective smooth map into a closed connected oriented manifold has smooth degree `0`. -/
theorem smoothDegree_eq_zero_of_not_surjective
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    {f : M → N} (hf : ContMDiff I J ∞ f) (h : ¬Surjective f) : smoothDegree o o' hf = 0 :=
  by_contra fun hdeg ↦ h (surjective_of_smoothDegree_ne_zero o o' hf hdeg)

/-- The identity map on a closed connected oriented smooth manifold has smooth degree `1`. -/
@[simp, grind =] theorem smoothDegree_id [ConnectedSpace M] (o : Manifold.Orientation I M (Fin n)) :
    smoothDegree o o (contMDiff_id (I := I) (M := M)) = 1 := by
  obtain ⟨x⟩ := (inferInstance : ConnectedSpace M).toNonempty
  have hreg : IsRegularValue I I (id : M → M) x := isRegularValue_iff.mpr fun z _ ↦
    isRegularPoint_iff.mpr (by rw [mfderiv_id]; exact surjective_id)
  rw [smoothDegree_eq_degreeAtRegularValue o o contMDiff_id hreg, degreeAtRegularValue_id]

omit [BoundarylessManifold I M] [T2Space M] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
/-- A constant map into a closed connected oriented manifold of dimension `1 ≤ n` has degree `0`. -/
@[simp] theorem smoothDegree_const (o : Manifold.Orientation I M (Fin n))
    (o' : Manifold.Orientation J N (Fin n)) (hn : 1 ≤ n) (y₀ : N) :
    smoothDegree o o' (contMDiff_const (c := y₀) : ContMDiff I J ∞ fun _ : M ↦ y₀) = 0 := by
  have hpos : 0 < finrank ℝ E' := by have h := o'.card_eq; rw [Fintype.card_fin] at h; omega
  rw [smoothDegree_def, degreeAtRegularValue_const hpos]

/-- Reversing the orientation of the source negates `smoothDegree`. -/
@[simp, grind =] theorem smoothDegree_neg_left (o : Manifold.Orientation I M (Fin n))
    (o' : Manifold.Orientation J N (Fin n)) {f : M → N} (hf : ContMDiff I J ∞ f) :
    smoothDegree (-o) o' hf = -smoothDegree o o' hf := by
  have hy := isRegularValue_smoothDegreeChoice o o' hf
  rw [smoothDegree_eq_degreeAtRegularValue (-o) o' hf hy,
    smoothDegree_eq_degreeAtRegularValue o o' hf hy, degreeAtRegularValue_neg_left]

/-- Reversing the orientation of the target negates `smoothDegree`. -/
@[simp, grind =] theorem smoothDegree_neg_right (o : Manifold.Orientation I M (Fin n))
    (o' : Manifold.Orientation J N (Fin n)) {f : M → N} (hf : ContMDiff I J ∞ f) :
    smoothDegree o (-o') hf = -smoothDegree o o' hf := by
  have hy := isRegularValue_smoothDegreeChoice o o' hf
  rw [smoothDegree_eq_degreeAtRegularValue o (-o') hf hy,
    smoothDegree_eq_degreeAtRegularValue o o' hf hy, degreeAtRegularValue_neg_right]

/-- Nonvanishing of `smoothDegree` is independent of reversing the source orientation. -/
theorem smoothDegree_neg_left_ne_zero_iff (o : Manifold.Orientation I M (Fin n))
    (o' : Manifold.Orientation J N (Fin n)) {f : M → N} (hf : ContMDiff I J ∞ f) :
    smoothDegree (-o) o' hf ≠ 0 ↔ smoothDegree o o' hf ≠ 0 := by
  rw [smoothDegree_neg_left, neg_ne_zero]

/-- Nonvanishing of `smoothDegree` is independent of reversing the target orientation. -/
theorem smoothDegree_neg_right_ne_zero_iff (o : Manifold.Orientation I M (Fin n))
    (o' : Manifold.Orientation J N (Fin n)) {f : M → N} (hf : ContMDiff I J ∞ f) :
    smoothDegree o (-o') hf ≠ 0 ↔ smoothDegree o o' hf ≠ 0 := by
  rw [smoothDegree_neg_right, neg_ne_zero]

/-- Multiplicativity of `smoothDegree` under composition of smooth maps. -/
theorem smoothDegree_comp
    {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    [BoundarylessManifold K P] [CompactSpace P] [T2Space P] [ConnectedSpace P]
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    (o'' : Manifold.Orientation K P (Fin n))
    {f : M → N} {g : N → P} (hf : ContMDiff I J ∞ f) (hg : ContMDiff J K ∞ g) :
    smoothDegree o o'' (hg.comp hf) = smoothDegree o o' hf * smoothDegree o' o'' hg := by
  obtain ⟨z₀⟩ := (inferInstance : ConnectedSpace P).toNonempty
  obtain ⟨θ, -, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o'' z₀ univ_mem
  have hcomp_form : SmoothForm.mpullback (g ∘ f) (hg.comp hf) θ.1 =
      SmoothForm.mpullback f hf (SmoothForm.mpullback g hg θ.1) :=
    Subtype.ext (by simpa only [SmoothForm.coe_mpullback] using
      mpullback_comp (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) θ.1.1)
  have h1 := integralTopForm_mpullback_eq_smoothDegree_mul o o'' (hg.comp hf) θ.1
  rw [hcomp_form, integralTopForm_mpullback_eq_smoothDegree_mul o o' hf,
    integralTopForm_mpullback_eq_smoothDegree_mul o' o'' hg, hθ, mul_one, mul_one,
    ← Int.cast_mul] at h1
  exact Int.cast_injective h1.symm

end SmoothDegree

section HomologicalDegreeBridge

variable {M N E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N]
  [ConnectedSpace N] {m : ℕ}

/-- **Compatibility of `smoothDegree` with `HomologicalOrientation.degree`**: for closed smooth
manifolds `M, N : Type` modeled on `𝓘(ℝ, E)` of positive dimension `finrank ℝ E = m + 1` with `N`
connected, the smooth degree agrees with the singular-homological degree. -/
theorem smoothDegree_eq_homologicalDegree (hE : finrank ℝ E = m + 1)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (m + 1)))
    (o' : Manifold.Orientation 𝓘(ℝ, E) N (Fin (m + 1)))
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) :
    smoothDegree o o' hf =
      (o.toHomologicalOrientation hE).degree (o'.toHomologicalOrientation hE) hE
        ⟨f, hf.continuous⟩ := by
  have hy := isRegularValue_smoothDegreeChoice o o' hf
  rw [smoothDegree_eq_degreeAtRegularValue o o' hf hy]
  exact (Manifold.Orientation.degree_toHomologicalOrientation hE hE o o'
    (f := ⟨f, hf.continuous⟩) hf.continuous.isProperMap hy).symm

end HomologicalDegreeBridge

end RiemannianGeometry
