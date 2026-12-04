module

public import PaperLib.Geometry.Manifold.StatisticalManifold.Curvature

import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Explicit Euclidean Statistical Curvature Witnesses

This module constructs two explicit smooth Riemannian statistical connection models on
`EuclideanSpace ℝ (Fin 2)`:

1. `PaperLib.StatisticalManifold.rankOneStatisticalConnection`: a smooth statistical connection
   with nonzero rank-one difference tensor
   $K_1(u, v) = \langle u, e_0 \rangle \langle v, e_0 \rangle e_0$ whose difference-bracket
   $[K_1, K_1]$, statistical curvature tensor, and sectional $K$-curvature all vanish identically.
2. `PaperLib.StatisticalManifold.harmonicCubicStatisticalConnection`: a smooth statistical
   connection with harmonic-cubic difference tensor $K_2$ realizing constant negative sectional
   $K$-curvature and statistical sectional curvature equal to $-1$ on every linearly independent
   tangent pair.

## Main declarations

- `PaperLib.StatisticalManifold.rankOneDifferenceField`
- `PaperLib.StatisticalManifold.rankOneStatisticalConnection`
- `PaperLib.StatisticalManifold.isStatisticalConnection_rankOneStatisticalConnection`
- `PaperLib.StatisticalManifold.differenceTensor_rankOneStatisticalConnection_ne_zero`
- `PaperLib.StatisticalManifold.differenceBracket_rankOneStatisticalConnection_eq_zero`
- `PaperLib.StatisticalManifold.statisticalCurvatureTensor_rankOneStatisticalConnection_eq_zero`
- `PaperLib.StatisticalManifold.differenceSectionalCurvature_rankOneStatisticalConnection_eq_zero`
- `PaperLib.StatisticalManifold.statisticalSectionalCurvature_rankOneStatisticalConnection_eq_zero`
- `PaperLib.StatisticalManifold.harmonicCubicDifferenceField`
- `PaperLib.StatisticalManifold.harmonicCubicStatisticalConnection`
- `PaperLib.StatisticalManifold.isStatisticalConnection_harmonicCubicStatisticalConnection`
- `PaperLib.StatisticalManifold.differenceSectionalCurvature_harmonicCubicStatisticalConnection`
- `PaperLib.StatisticalManifold.statisticalSectionalCurvature_harmonicCubicStatisticalConnection`
-/

public section

noncomputable section

open Bundle FiberBundle Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace PaperLib.StatisticalManifold

section Witnesses

/-! ### Explicit smooth Riemannian statistical witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Constant rank-one symmetric difference field `K₁(u, v) = ⟪u, e₀⟫ ⟪v, e₀⟫ • e₀` on
`EuclideanSpace ℝ (Fin 2)`. -/
def rankOneDifferenceField (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ (tangentSpaceCastModel (𝓡 2) x).symm
      ((tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    (fun _ _ _ ↦ by
      rw [← map_add, ← add_smul]; congr 2; simp only [map_add, PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul, smul_smul]; congr 2; simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      rw [← map_add, ← add_smul]; congr 2; simp only [map_add, PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul, smul_smul]; congr 2; simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring)

/-- Definitional equality for `rankOneDifferenceField`. -/
theorem rankOneDifferenceField_def (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace (𝓡 2) x) :
    rankOneDifferenceField x u v =
      (tangentSpaceCastModel (𝓡 2) x).symm
        ((tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [rankOneDifferenceField, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]

@[simp, grind =]
theorem rankOneDifferenceField_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace (𝓡 2) x) :
    tangentSpaceCastModel (𝓡 2) x (rankOneDifferenceField x u v) =
      (tangentSpaceCastModel (𝓡 2) x u 0 * tangentSpaceCastModel (𝓡 2) x v 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [rankOneDifferenceField_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Inner-product form of `rankOneDifferenceField`: `K₁(u, v) = (⟪u, e₀⟫ * ⟪v, e₀⟫) • e₀`. -/
theorem rankOneDifferenceField_eq_inner (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace (𝓡 2) x) :
    let e₀ : TangentSpace (𝓡 2) x :=
      (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rankOneDifferenceField x u v = (inner ℝ u e₀ * inner ℝ v e₀) • e₀ := by
  intro e₀
  apply (tangentSpaceCastModel (𝓡 2) x).injective
  have hinner (a : TangentSpace (𝓡 2) x) :
      inner ℝ a e₀ = tangentSpaceCastModel (𝓡 2) x a 0 := by
    change inner ℝ (tangentSpaceCastModel (𝓡 2) x a)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = _
    simp [EuclideanSpace.inner_single_right]
  rw [rankOneDifferenceField_apply, map_smul, hinner u, hinner v]
  simp [e₀]

/-- `rankOneDifferenceField` is a symmetric difference field for the standard Riemannian metric on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymmetricDifferenceField_rankOneDifferenceField :
    IsSymmetricDifferenceField
      (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      rankOneDifferenceField := by
  refine (isSymmetricDifferenceField_iff _ _).mpr
    ⟨fun x u v ↦ ?_, fun x u v w ↦ ?_⟩
  · apply (tangentSpaceCastModel (𝓡 2) x).injective
    rw [rankOneDifferenceField_apply, rankOneDifferenceField_apply]; congr 1; ring
  · rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    change inner ℝ (tangentSpaceCastModel (𝓡 2) x u)
        (tangentSpaceCastModel (𝓡 2) x (rankOneDifferenceField x v w)) =
      inner ℝ (tangentSpaceCastModel (𝓡 2) x v)
        (tangentSpaceCastModel (𝓡 2) x (rankOneDifferenceField x u w))
    rw [rankOneDifferenceField_apply, rankOneDifferenceField_apply, real_inner_smul_right,
      real_inner_smul_right]
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]; ring

/-- Smooth Riemannian statistical connection `∇^{LC} + rankOneDifferenceField` on
`EuclideanSpace ℝ (Fin 2)`. -/
def rankOneStatisticalConnection :
    CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).addOneForm
    rankOneDifferenceField

/-- Definitional equality for `rankOneStatisticalConnection`. -/
theorem rankOneStatisticalConnection_def :
    rankOneStatisticalConnection =
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).addOneForm
        rankOneDifferenceField := by
  rw [rankOneStatisticalConnection]

@[simp, grind =]
theorem rankOneStatisticalConnection_apply
    (Z : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    rankOneStatisticalConnection Z x v =
      CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Z x v +
        rankOneDifferenceField x (Z x) v := by
  rw [rankOneStatisticalConnection_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- `rankOneStatisticalConnection` is a `C^∞` covariant derivative on `EuclideanSpace ℝ (Fin 2)`. -/
instance instContMDiffCovariantDerivativeRankOneStatisticalConnection :
    CovariantDerivative.ContMDiffCovariantDerivative rankOneStatisticalConnection ∞ := by
  rw [rankOneStatisticalConnection_def]
  refine PaperLib.Manifold.contMDiffCovariantDerivative_addOneForm
    (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) fun X Y hX hY ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
  have hX0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      tangentSpaceCastModel (𝓡 2) x (X x) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hX
  have hY0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      tangentSpaceCastModel (𝓡 2) x (Y x) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hY
  exact (hX0.mul hY0).smul contDiff_const

/-- `rankOneStatisticalConnection` is statistical for the standard Riemannian metric on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isStatisticalConnection_rankOneStatisticalConnection :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).IsStatisticalConnection rankOneStatisticalConnection := by
  rw [rankOneStatisticalConnection_def]
  exact (isStatisticalConnection_addOneForm_iff
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (𝓡 2) (EuclideanSpace ℝ (Fin 2))) rankOneDifferenceField).mpr
    isSymmetricDifferenceField_rankOneDifferenceField

/-- The difference tensor of `rankOneStatisticalConnection` equals `rankOneDifferenceField`. -/
@[simp]
theorem differenceTensor_rankOneStatisticalConnection (x : EuclideanSpace ℝ (Fin 2)) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).differenceTensor rankOneStatisticalConnection x =
      rankOneDifferenceField x := by
  rw [rankOneStatisticalConnection_def]
  exact differenceTensor_addOneForm
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (𝓡 2) (EuclideanSpace ℝ (Fin 2))).isMetricCompatible
    isSymmetricDifferenceField_rankOneDifferenceField x

/-- The difference tensor of `rankOneStatisticalConnection` is nonzero at every point `x : ℝ²`. -/
theorem differenceTensor_rankOneStatisticalConnection_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).differenceTensor rankOneStatisticalConnection x ≠ 0 := by
  intro h0
  rw [differenceTensor_rankOneStatisticalConnection] at h0
  let e₀ : TangentSpace (𝓡 2) x :=
    (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hev := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 2) x w 0) (congr($h0 e₀ e₀))
  simp [rankOneDifferenceField_apply, e₀, EuclideanSpace.single] at hev

/-- Despite having a nonzero difference tensor, `rankOneStatisticalConnection` has identically
vanishing `differenceBracket`. -/
@[simp]
theorem differenceBracket_rankOneStatisticalConnection_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    differenceBracket
      (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      rankOneStatisticalConnection x = 0 := by
  ext u v z
  apply (tangentSpaceCastModel (𝓡 2) x).injective
  simp only [differenceBracket_apply,
    differenceTensor_rankOneStatisticalConnection, map_sub, rankOneDifferenceField_apply,
    PiLp.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply]
  rw [sub_eq_zero]; congr 1; ring

/-- `rankOneStatisticalConnection` has identically zero `differenceSectionalCurvature`. -/
theorem differenceSectionalCurvature_rankOneStatisticalConnection_eq_zero
    (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x) :
    differenceSectionalCurvature rankOneStatisticalConnection x u v = 0 := by
  simp [differenceSectionalCurvature_apply]

/-- `rankOneStatisticalConnection` has identically zero `statisticalCurvatureTensor`. -/
@[simp]
theorem statisticalCurvatureTensor_rankOneStatisticalConnection_eq_zero
    (x : EuclideanSpace ℝ (Fin 2)) :
    statisticalCurvatureTensor
      (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      rankOneStatisticalConnection x = 0 := by
  have hstat := isStatisticalConnection_rankOneStatisticalConnection
  rw [IsStatisticalConnection.statisticalCurvatureTensor_ofRiemannianBundle_eq hstat,
    curvatureTensor_leviCivitaConnection_model_space x,
    differenceBracket_rankOneStatisticalConnection_eq_zero x, add_zero]

/-- `rankOneStatisticalConnection` has identically zero `statisticalSectionalCurvature`. -/
theorem statisticalSectionalCurvature_rankOneStatisticalConnection_eq_zero
    (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x) :
    statisticalSectionalCurvature rankOneStatisticalConnection x u v = 0 := by
  simp [statisticalSectionalCurvature_apply]

/-! ### Harmonic-cubic witness on `EuclideanSpace ℝ (Fin 2)` with sectional `K`-curvature `-1` -/

private def harmonicCubicModel (u' v' : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * (-u' 0 * v' 0 + u' 0 * v' 1 + u' 1 * v' 0 + u' 1 * v' 1)) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    ((1 / 2 : ℝ) * (u' 0 * v' 0 + u' 0 * v' 1 + u' 1 * v' 0 - u' 1 * v' 1)) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Constant harmonic-cubic symmetric difference field `K₂` on `EuclideanSpace ℝ (Fin 2)`, taking
basis values `K₂(e₀, e₀) = -(1/2) e₀ + (1/2) e₁`, `K₂(e₀, e₁) = K₂(e₁, e₀) = (1/2) e₀ + (1/2) e₁`,
and `K₂(e₁, e₁) = (1/2) e₀ - (1/2) e₁`. -/
def harmonicCubicDifferenceField (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ (tangentSpaceCastModel (𝓡 2) x).symm
      (harmonicCubicModel (tangentSpaceCastModel (𝓡 2) x u) (tangentSpaceCastModel (𝓡 2) x v)))
    (fun _ _ _ ↦ by
      rw [← map_add]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [harmonicCubicModel, EuclideanSpace.single] <;> ring))
    (fun _ _ _ ↦ by
      rw [← map_smul]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [harmonicCubicModel, EuclideanSpace.single] <;> ring))
    (fun _ _ _ ↦ by
      rw [← map_add]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [harmonicCubicModel, EuclideanSpace.single] <;> ring))
    (fun _ _ _ ↦ by
      rw [← map_smul]; refine congrArg _ (by ext i; fin_cases i <;>
        simp [harmonicCubicModel, EuclideanSpace.single] <;> ring))

/-- Definitional equality for `harmonicCubicDifferenceField`. -/
theorem harmonicCubicDifferenceField_def (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace (𝓡 2) x) :
    harmonicCubicDifferenceField x u v =
      let u' := tangentSpaceCastModel (𝓡 2) x u
      let v' := tangentSpaceCastModel (𝓡 2) x v
      (tangentSpaceCastModel (𝓡 2) x).symm
        (((1 / 2 : ℝ) * (-u' 0 * v' 0 + u' 0 * v' 1 + u' 1 * v' 0 + u' 1 * v' 1)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((1 / 2 : ℝ) * (u' 0 * v' 0 + u' 0 * v' 1 + u' 1 * v' 0 - u' 1 * v' 1)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [harmonicCubicDifferenceField, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
    harmonicCubicModel]

@[simp, grind =]
theorem harmonicCubicDifferenceField_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace (𝓡 2) x) :
    tangentSpaceCastModel (𝓡 2) x (harmonicCubicDifferenceField x u v) =
      let u' := tangentSpaceCastModel (𝓡 2) x u
      let v' := tangentSpaceCastModel (𝓡 2) x v
      ((1 / 2 : ℝ) * (-u' 0 * v' 0 + u' 0 * v' 1 + u' 1 * v' 0 + u' 1 * v' 1)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * (u' 0 * v' 0 + u' 0 * v' 1 + u' 1 * v' 0 - u' 1 * v' 1)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [harmonicCubicDifferenceField_def]; dsimp only; rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Evaluation of `harmonicCubicDifferenceField` on the standard basis vectors `(e₀, e₁)` at `x`. -/
theorem harmonicCubicDifferenceField_basis_values (x : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : TangentSpace (𝓡 2) x :=
      (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    let e₁ : TangentSpace (𝓡 2) x :=
      (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    harmonicCubicDifferenceField x e₀ e₀ = -(1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∧
      harmonicCubicDifferenceField x e₀ e₁ = (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∧
      harmonicCubicDifferenceField x e₁ e₀ = (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∧
      harmonicCubicDifferenceField x e₁ e₁ = (1 / 2 : ℝ) • e₀ - (1 / 2 : ℝ) • e₁ := by
  intro e₀ e₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply (tangentSpaceCastModel (𝓡 2) x).injective
      simp only [map_add, map_sub, map_smul, harmonicCubicDifferenceField_apply, e₀, e₁,
        ContinuousLinearEquiv.apply_symm_apply]
      ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- `harmonicCubicDifferenceField` is a symmetric difference field for the standard Riemannian
metric on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymmetricDifferenceField_harmonicCubicDifferenceField :
    IsSymmetricDifferenceField
      (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      harmonicCubicDifferenceField := by
  refine (isSymmetricDifferenceField_iff _ _).mpr
    ⟨fun x u v ↦ ?_, fun x u v w ↦ ?_⟩
  · apply (tangentSpaceCastModel (𝓡 2) x).injective
    ext i; fin_cases i <;>
      simp [harmonicCubicDifferenceField_apply, EuclideanSpace.single] <;> ring
  · rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    change inner ℝ (tangentSpaceCastModel (𝓡 2) x u)
        (tangentSpaceCastModel (𝓡 2) x (harmonicCubicDifferenceField x v w)) =
      inner ℝ (tangentSpaceCastModel (𝓡 2) x v)
        (tangentSpaceCastModel (𝓡 2) x (harmonicCubicDifferenceField x u w))
    rw [harmonicCubicDifferenceField_apply, harmonicCubicDifferenceField_apply]
    simp only [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul]
    ring

/-- Smooth Riemannian statistical connection `∇^{LC} + harmonicCubicDifferenceField` on
`EuclideanSpace ℝ (Fin 2)`. -/
def harmonicCubicStatisticalConnection :
    CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).addOneForm
    harmonicCubicDifferenceField

/-- Definitional equality for `harmonicCubicStatisticalConnection`. -/
theorem harmonicCubicStatisticalConnection_def :
    harmonicCubicStatisticalConnection =
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).addOneForm
        harmonicCubicDifferenceField := by
  rw [harmonicCubicStatisticalConnection]

@[simp, grind =]
theorem harmonicCubicStatisticalConnection_apply
    (Z : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    harmonicCubicStatisticalConnection Z x v =
      CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Z x v +
        harmonicCubicDifferenceField x (Z x) v := by
  rw [harmonicCubicStatisticalConnection_def, CovariantDerivative.addOneForm_apply, add_apply]

/-- `harmonicCubicStatisticalConnection` is a `C^∞` covariant derivative on
`EuclideanSpace ℝ (Fin 2)`. -/
instance instContMDiffCovariantDerivativeHarmonicCubicStatisticalConnection :
    CovariantDerivative.ContMDiffCovariantDerivative harmonicCubicStatisticalConnection ∞ := by
  rw [harmonicCubicStatisticalConnection_def]
  refine PaperLib.Manifold.contMDiffCovariantDerivative_addOneForm
    (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) fun X Y hX hY ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
  have hX' (i : Fin 2) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      tangentSpaceCastModel (𝓡 2) x (X x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX
  have hY' (i : Fin 2) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      tangentSpaceCastModel (𝓡 2) x (Y x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hY
  have hc0 := (contDiff_const (c := (1 / 2 : ℝ))).mul
    (((((hX' 0).neg.mul (hY' 0)).add ((hX' 0).mul (hY' 1))).add ((hX' 1).mul (hY' 0))).add
      ((hX' 1).mul (hY' 1)))
  have hc1 := (contDiff_const (c := (1 / 2 : ℝ))).mul
    (((((hX' 0).mul (hY' 0)).add ((hX' 0).mul (hY' 1))).add ((hX' 1).mul (hY' 0))).sub
      ((hX' 1).mul (hY' 1)))
  exact (hc0.smul contDiff_const).add (hc1.smul contDiff_const)

/-- `harmonicCubicStatisticalConnection` is statistical for the standard Riemannian metric on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isStatisticalConnection_harmonicCubicStatisticalConnection :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).IsStatisticalConnection harmonicCubicStatisticalConnection := by
  rw [harmonicCubicStatisticalConnection_def]
  exact (isStatisticalConnection_addOneForm_iff
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (𝓡 2) (EuclideanSpace ℝ (Fin 2))) harmonicCubicDifferenceField).mpr
    isSymmetricDifferenceField_harmonicCubicDifferenceField

/-- The difference tensor of `harmonicCubicStatisticalConnection` equals
`harmonicCubicDifferenceField`. -/
@[simp]
theorem differenceTensor_harmonicCubicStatisticalConnection (x : EuclideanSpace ℝ (Fin 2)) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).differenceTensor harmonicCubicStatisticalConnection x =
      harmonicCubicDifferenceField x := by
  rw [harmonicCubicStatisticalConnection_def]
  exact differenceTensor_addOneForm
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (𝓡 2) (EuclideanSpace ℝ (Fin 2))).isMetricCompatible
    isSymmetricDifferenceField_harmonicCubicDifferenceField x

/-- On `EuclideanSpace ℝ (Fin 2)`, `harmonicCubicStatisticalConnection` has constant sectional
`K`-curvature `-1` on every linearly independent tangent pair `(u, v)`. -/
theorem differenceSectionalCurvature_harmonicCubicStatisticalConnection
    (x : EuclideanSpace ℝ (Fin 2)) {u v : TangentSpace (𝓡 2) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    differenceSectionalCurvature harmonicCubicStatisticalConnection x u v = -1 := by
  let e₀ : TangentSpace (𝓡 2) x :=
    (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let e₁ : TangentSpace (𝓡 2) x :=
    (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have horth : Orthonormal ℝ ![e₀, e₁] := by
    refine (Matrix.gram_eq_one_iff_orthonormal (𝕜 := ℝ) (v := ![e₀, e₁])).mp ?_
    ext i j
    fin_cases i <;> fin_cases j
    · change inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1
      simp
    · change inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0
      simp [EuclideanSpace.inner_single_right, EuclideanSpace.single]
    · change inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0
      simp [EuclideanSpace.inner_single_right, EuclideanSpace.single]
    · change inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1
      simp
  have he₀₁ : LinearIndependent ℝ ![e₀, e₁] := horth.linearIndependent
  have hspan_top {a b : TangentSpace (𝓡 2) x} (hab : LinearIndependent ℝ ![a, b]) :
      Submodule.span ℝ {a, b} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hcard : Submodule.span ℝ (Set.range ![a, b]) = Submodule.span ℝ {a, b} := by
      congr 1; ext w; simp [or_comm]
    rw [← hcard, finrank_span_eq_card hab, Fintype.card_fin]
    exact (LinearEquiv.finrank_eq (tangentSpaceCastModel (𝓡 2) x).toLinearEquiv).trans
      finrank_euclideanSpace_fin |>.symm
  rw [differenceSectionalCurvature_eq_of_span_eq
    isStatisticalConnection_harmonicCubicStatisticalConnection.isCodazziPair he₀₁ huv
    ((hspan_top he₀₁).trans (hspan_top huv).symm),
    differenceSectionalCurvature_eq_of_orthonormal
      harmonicCubicStatisticalConnection x e₀ e₁ horth]
  obtain ⟨h00, h01, h10, h11⟩ := harmonicCubicDifferenceField_basis_values x
  simp only [differenceBracket_apply,
    differenceTensor_harmonicCubicStatisticalConnection]
  change inner ℝ (harmonicCubicDifferenceField x e₀ (harmonicCubicDifferenceField x e₁ e₁) -
    harmonicCubicDifferenceField x e₁ (harmonicCubicDifferenceField x e₀ e₁)) e₀ = -1
  rw [h11, h01, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, h00, h01, h10, h11]
  have h00_in : inner ℝ ((tangentSpaceCastModel (𝓡 2) x).symm
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) e₀ = 1 := by
    change inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1
    simp
  have h10_in : inner ℝ ((tangentSpaceCastModel (𝓡 2) x).symm
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) e₀ = 0 := by
    change inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0
    simp [EuclideanSpace.inner_single_right, EuclideanSpace.single]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h00_in, h10_in]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 2)`, `harmonicCubicStatisticalConnection` has constant statistical
sectional curvature `-1` on every linearly independent tangent pair `(u, v)`. -/
theorem statisticalSectionalCurvature_harmonicCubicStatisticalConnection
    (x : EuclideanSpace ℝ (Fin 2)) {u v : TangentSpace (𝓡 2) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    statisticalSectionalCurvature harmonicCubicStatisticalConnection x u v = -1 := by
  rw [statisticalSectionalCurvature_eq_add
    isStatisticalConnection_harmonicCubicStatisticalConnection x u v,
    differenceSectionalCurvature_harmonicCubicStatisticalConnection x huv,
    CovariantDerivative.sectionalCurvature_apply,
    curvatureTensor_leviCivitaConnection_model_space x]
  simp

end Witnesses

end PaperLib.StatisticalManifold
