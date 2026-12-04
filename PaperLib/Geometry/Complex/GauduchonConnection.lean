/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.LichnerowiczCurvature

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gauduchon's Family of Hermitian Connections

Theory of Gauduchon's canonical one-parameter family of Hermitian connections `∇^t` (`t ∈ ℝ`) on
smooth almost Hermitian manifolds `(M, g, J)` under standard Lean axioms:

1. **Gauduchon connections and Hermitian compatibility**: `AlmostHermitian.gauduchonSlopeOneForm`,
   `AlmostHermitian.gauduchonDiffOneForm`, `AlmostHermitian.gauduchonConnection`,
   `AlmostHermitian.inner_gauduchonConnection_apply`, metric compatibility
   `AlmostHermitian.isMetricCompatible_gauduchonConnection` (`∇^t g = 0`), almost-complex
   parallelness `AlmostHermitian.gauduchonConnection_hom_toEndomorphism_eq_zero` (`∇^t J = 0`),
   smoothness `AlmostHermitian.instContMDiffCovariantDerivativeGauduchonConnection`, and the
   Lichnerowicz (`t = 0`), Chern (`t = 1`), and Bismut (`t = -1`) specializations.
2. **Slope one-form contractions**: orthonormal-basis trace and quadratic identities for
   `AlmostHermitian.gauduchonSlopeOneForm` used in the Hermitian scalar curvature calculations.

## Main declarations

- `AlmostHermitian.gauduchonSlopeOneForm`, `AlmostHermitian.gauduchonDiffOneForm`,
  `AlmostHermitian.gauduchonConnection`, `AlmostHermitian.gauduchonConnection_def`,
  `AlmostHermitian.gauduchonConnection_apply`,
  `AlmostHermitian.gauduchonConnection_eq_lichnerowicz_addOneForm`,
  `AlmostHermitian.inner_gauduchonConnection_apply`.
- `AlmostHermitian.isMetricCompatible_gauduchonConnection`,
  `AlmostHermitian.gauduchonConnection_hom_toEndomorphism_eq_zero`,
  `AlmostHermitian.gauduchonConnection_zero_apply`,
  `AlmostHermitian.gauduchonConnection_one_apply`,
  `AlmostHermitian.gauduchonConnection_neg_one_apply`,
  `AlmostHermitian.instContMDiffCovariantDerivativeGauduchonConnection`.
- `AlmostHermitian.contMDiff_gauduchonSlopeOneForm_section`,
  `AlmostHermitian.contMDiff_gauduchonSlopeOneForm`,
  `AlmostHermitian.inner_gauduchonSlopeOneForm_skew`,
  `AlmostHermitian.sum_inner_gauduchonSlopeOneForm_J`,
  `AlmostHermitian.sum_gauduchonSlopeOneForm_self`,
  `AlmostHermitian.sum_inner_gauduchonSlopeOneForm_diag`,
  `AlmostHermitian.sum_inner_gauduchonSlopeOneForm_comp_J_eq_zero`,
  `AlmostHermitian.sum_inner_gauduchonSlopeOneForm_swap_eq`,
  `AlmostHermitian.sum_inner_gauduchonSlopeOneForm_lichnerowicz_torsion_eq`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace AlmostHermitian

/-! ### 1. Gauduchon's Family of Hermitian Connections -/

section GauduchonConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma hermitian_isometry_at {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := by
  rw [J.almostComplexStructureAt_apply x, J.almostComplexStructureAt_apply x]
  exact hJ.inner_apply x u v

private def djAux (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x

private def gauduchonPsi (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (U X : TangentSpace I x) : TangentSpace I x :=
  djAux J x (J x U) X + J x (djAux J x U X)

private lemma gauduchonPsi_add_left (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (U₁ U₂ X : TangentSpace I x) :
    gauduchonPsi J x (U₁ + U₂) X = gauduchonPsi J x U₁ X + gauduchonPsi J x U₂ X := by
  dsimp only [gauduchonPsi]
  rw [map_add, map_add, add_apply, map_add, add_apply, map_add]; abel

private lemma gauduchonPsi_smul_left (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (r : ℝ) (U X : TangentSpace I x) :
    gauduchonPsi J x (r • U) X = r • gauduchonPsi J x U X := by
  dsimp only [gauduchonPsi]
  rw [map_smul, map_smul, smul_apply, map_smul, smul_apply, map_smul, smul_add]

private lemma gauduchonPsi_add_right (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (U X₁ X₂ : TangentSpace I x) :
    gauduchonPsi J x U (X₁ + X₂) = gauduchonPsi J x U X₁ + gauduchonPsi J x U X₂ := by
  dsimp only [gauduchonPsi]; rw [map_add, map_add, map_add]; abel

private lemma gauduchonPsi_smul_right (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (r : ℝ) (U X : TangentSpace I x) :
    gauduchonPsi J x U (r • X) = r • gauduchonPsi J x U X := by
  dsimp only [gauduchonPsi]; rw [map_smul, map_smul, map_smul, smul_add]

private lemma gauduchonPsi_J_left (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (U X : TangentSpace I x) :
    gauduchonPsi J x (J x U) X = J x (gauduchonPsi J x U X) := by
  have h1 : J x (J x U) = -U := J.apply_apply x U
  have h2 : J x (J x (djAux J x U X)) = -djAux J x U X := J.apply_apply x (djAux J x U X)
  have hadd : J x (gauduchonPsi J x U X) =
      J x (djAux J x (J x U) X) + J x (J x (djAux J x U X)) :=
    (J.toEndomorphism x).map_add _ _
  rw [hadd, h2]; simp only [gauduchonPsi, h1, map_neg, neg_apply]; abel

private def gauduchonPsiCovector (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (Z X : TangentSpace I x) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ ⟪gauduchonPsi J x Y X, Z⟫
      map_add' := fun Y₁ Y₂ ↦ by rw [gauduchonPsi_add_left, inner_add_left]
      map_smul' := fun r Y ↦ by simp [gauduchonPsi_smul_left, real_inner_smul_left] }

private lemma gauduchonPsiCovector_apply (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (Z X Y : TangentSpace I x) :
    gauduchonPsiCovector J x Z X Y = ⟪gauduchonPsi J x Y X, Z⟫ := rfl

/-- The slope difference one-form `B` such that `∇^t = ∇^L + t B`, defined by
`⟪B_x(Z, X), Y⟫ = (1 / 4) (⟪(D_{J Y}J + J D_Y J)X, Z⟫ - ⟪(D_{J Z}J + J D_Z J)X, Y⟫)`. -/
def gauduchonSlopeOneForm (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ LinearMap.toContinuousLinearMap
        { toFun := fun X ↦
            (4⁻¹ : ℝ) • g.sharp x (gauduchonPsiCovector J x Z X).toLinearMap -
              (4⁻¹ : ℝ) • gauduchonPsi J x Z X
          map_add' := fun X₁ X₂ ↦ by
            have hcov : (gauduchonPsiCovector J x Z (X₁ + X₂)).toLinearMap =
                (gauduchonPsiCovector J x Z X₁).toLinearMap +
                  (gauduchonPsiCovector J x Z X₂).toLinearMap := by
              ext Y; simp [gauduchonPsiCovector_apply, gauduchonPsi_add_right, inner_add_left]
            rw [hcov, map_add, gauduchonPsi_add_right, smul_add, smul_add]; abel
          map_smul' := fun r X ↦ by
            have hcov : (gauduchonPsiCovector J x Z (r • X)).toLinearMap =
                r • (gauduchonPsiCovector J x Z X).toLinearMap := by
              ext Y
              simp [gauduchonPsiCovector_apply, gauduchonPsi_smul_right, real_inner_smul_left]
            simp [hcov, map_smul, gauduchonPsi_smul_right, smul_sub, smul_comm (4⁻¹ : ℝ) r] }
      map_add' := fun Z₁ Z₂ ↦ by
        ext X
        change (4⁻¹ : ℝ) • g.sharp x (gauduchonPsiCovector J x (Z₁ + Z₂) X).toLinearMap -
            (4⁻¹ : ℝ) • gauduchonPsi J x (Z₁ + Z₂) X =
          ((4⁻¹ : ℝ) • g.sharp x (gauduchonPsiCovector J x Z₁ X).toLinearMap -
            (4⁻¹ : ℝ) • gauduchonPsi J x Z₁ X) +
          ((4⁻¹ : ℝ) • g.sharp x (gauduchonPsiCovector J x Z₂ X).toLinearMap -
            (4⁻¹ : ℝ) • gauduchonPsi J x Z₂ X)
        have hcov : (gauduchonPsiCovector J x (Z₁ + Z₂) X).toLinearMap =
            (gauduchonPsiCovector J x Z₁ X).toLinearMap +
              (gauduchonPsiCovector J x Z₂ X).toLinearMap := by
          ext Y; simp [gauduchonPsiCovector_apply, inner_add_right]
        rw [hcov, map_add, gauduchonPsi_add_left, smul_add, smul_add]; abel
      map_smul' := fun r Z ↦ by
        ext X
        change (4⁻¹ : ℝ) • g.sharp x (gauduchonPsiCovector J x (r • Z) X).toLinearMap -
            (4⁻¹ : ℝ) • gauduchonPsi J x (r • Z) X =
          r • ((4⁻¹ : ℝ) • g.sharp x (gauduchonPsiCovector J x Z X).toLinearMap -
            (4⁻¹ : ℝ) • gauduchonPsi J x Z X)
        have hcov : (gauduchonPsiCovector J x (r • Z) X).toLinearMap =
            r • (gauduchonPsiCovector J x Z X).toLinearMap := by
          ext Y; simp [gauduchonPsiCovector_apply, real_inner_smul_right]
        rw [hcov, map_smul, gauduchonPsi_smul_left, smul_sub, smul_comm (4⁻¹ : ℝ) r,
          smul_comm (4⁻¹ : ℝ) r] }

private lemma gauduchonSlopeOneForm_apply (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M)
    (Z X : TangentSpace I x) :
    gauduchonSlopeOneForm J x Z X =
      (4⁻¹ : ℝ) • (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M).sharp x
          (gauduchonPsiCovector J x Z X).toLinearMap -
        (4⁻¹ : ℝ) • gauduchonPsi J x Z X := rfl

private lemma inner_gauduchonSlopeOneForm_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (Z X Y : TangentSpace I x) :
    ⟪gauduchonSlopeOneForm J x Z X, Y⟫ =
      (4⁻¹ : ℝ) * ⟪gauduchonPsi J x Y X, Z⟫ - (4⁻¹ : ℝ) * ⟪gauduchonPsi J x Z X, Y⟫ := by
  let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  rw [gauduchonSlopeOneForm_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hsharp : ⟪g.sharp x (gauduchonPsiCovector J x Z X).toLinearMap, Y⟫ =
      ⟪gauduchonPsi J x Y X, Z⟫ := by
    rw [← TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x,
      g.apply_sharp_apply]
    rfl
  rw [hsharp]

/-- Skew-symmetry of `gauduchonSlopeOneForm J x · X` with respect to the metric:
`⟪B_x(Z, X), Y⟫ = -⟪Z, B_x(Y, X)⟫`. -/
theorem inner_gauduchonSlopeOneForm_skew (J : TauCeti.SmoothAlmostComplexStructure I M)
    (x : M) (Z X Y : TangentSpace I x) :
    ⟪gauduchonSlopeOneForm J x Z X, Y⟫ = -⟪Z, gauduchonSlopeOneForm J x Y X⟫ := by
  rw [real_inner_comm _ Z, inner_gauduchonSlopeOneForm_apply, inner_gauduchonSlopeOneForm_apply]
  ring

private lemma gauduchonSlopeOneForm_J_left {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (Z X : TangentSpace I x) :
    gauduchonSlopeOneForm J x (J x Z) X = J x (gauduchonSlopeOneForm J x Z X) := by
  apply ext_inner_right ℝ
  intro Y
  rw [hJ.inner_apply_left, inner_gauduchonSlopeOneForm_apply, inner_gauduchonSlopeOneForm_apply]
  have h1 : ⟪gauduchonPsi J x (J x Z) X, Y⟫ = -⟪gauduchonPsi J x Z X, J x Y⟫ := by
    rw [gauduchonPsi_J_left, hJ.inner_apply_left]
  have h2 : ⟪gauduchonPsi J x (J x Y) X, Z⟫ = -⟪gauduchonPsi J x Y X, J x Z⟫ := by
    rw [gauduchonPsi_J_left, hJ.inner_apply_left]
  rw [h1, h2]; ring

/-- The difference tensor `A^t = ∇^t - D` of Gauduchon's canonical one-parameter family of
Hermitian connections (`t ∈ ℝ`), characterized by
`⟪A^t_x Z X, Y⟫ = -(1/2) ⟪J_x ((D_X J) Z), Y⟫ + (t/4) ⟪(D_{J Y} J + J D_Y J) X, Z⟫`
`- (t/4) ⟪(D_{J Z} J + J D_Z J) X, Y⟫`. -/
def gauduchonDiffOneForm (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  lichnerowiczDiffOneForm J x + t • gauduchonSlopeOneForm J x

private lemma gauduchonDiffOneForm_split (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ)
    (x : M) (Z X : TangentSpace I x) :
    gauduchonDiffOneForm J t x Z X =
      lichnerowiczDiffOneForm J x Z X + t • gauduchonSlopeOneForm J x Z X := rfl

private lemma inner_gauduchonDiffOneForm_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (t : ℝ) (x : M) (Z X Y : TangentSpace I x) :
    ⟪gauduchonDiffOneForm J t x Z X, Y⟫ =
      -(2⁻¹ : ℝ) *
          ⟪J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism x X Z), Y⟫ +
        (t / 4) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x Y) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x Y X), Z⟫ -
        (t / 4) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x Z) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x Z X), Y⟫ := by
  rw [gauduchonDiffOneForm_split, inner_add_left, lichnerowiczDiffOneForm_apply,
    real_inner_smul_left, real_inner_smul_left, inner_gauduchonSlopeOneForm_apply]
  dsimp only [gauduchonPsi, djAux]
  ring

/-- Gauduchon's canonical one-parameter family of Hermitian connections `∇^t = D + A^t` (`t ∈ ℝ`)
on the tangent bundle of `(M, g, J)`. -/
def gauduchonConnection (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (gauduchonDiffOneForm J t)

/-- Definitional expansion `gauduchonConnection J t = (leviCivitaConnection I M).addOneForm
(gauduchonDiffOneForm J t)`. -/
theorem gauduchonConnection_def (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ) :
    gauduchonConnection J t =
      (leviCivitaConnection I M).addOneForm (gauduchonDiffOneForm J t) := by
  rfl

/-- Evaluation of `gauduchonConnection J t` on a section `Z` at `x` in direction `X`. -/
theorem gauduchonConnection_apply (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ)
    (Z : Π y : M, TangentSpace I y) (x : M) (X : TangentSpace I x) :
    gauduchonConnection J t Z x X =
      leviCivitaConnection I M Z x X + gauduchonDiffOneForm J t x (Z x) X := by
  rfl

private lemma gauduchonConnection_zero_eq (J : TauCeti.SmoothAlmostComplexStructure I M) :
    gauduchonConnection J 0 = lichnerowiczConnection J := by
  have h0 : gauduchonDiffOneForm J 0 = lichnerowiczDiffOneForm J := by
    funext x; ext Z X; simp [gauduchonDiffOneForm]
  rw [gauduchonConnection_def, h0, lichnerowiczConnection_def]

/-- Expression of Gauduchon's connection as `∇^t = ∇^L + t B` from the Lichnerowicz connection. -/
theorem gauduchonConnection_eq_lichnerowicz_addOneForm
    (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ) :
    gauduchonConnection J t =
      (lichnerowiczConnection J).addOneForm (fun y ↦ t • gauduchonSlopeOneForm J y) := by
  ext Z x X
  simp [gauduchonConnection_apply, lichnerowiczConnection_def, CovariantDerivative.addOneForm_apply,
    gauduchonDiffOneForm, add_assoc]

/-- Defining metric characterization of `AlmostHermitian.gauduchonConnection`. -/
theorem inner_gauduchonConnection_apply (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ)
    (Z : Π y : M, TangentSpace I y) (x : M) (X Y : TangentSpace I x) :
    ⟪gauduchonConnection J t Z x X, Y⟫ =
      ⟪leviCivitaConnection I M Z x X, Y⟫ -
        (2⁻¹ : ℝ) *
          ⟪J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism x X (Z x)), Y⟫ +
        (t / 4) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x Y) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x Y X), Z x⟫ -
        (t / 4) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x (Z x)) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (Z x) X), Y⟫ := by
  rw [gauduchonConnection_apply, inner_add_left, inner_gauduchonDiffOneForm_apply]
  ring

/-- Every Gauduchon connection `∇^t` preserves the Riemannian metric (`∇^t g = 0`). -/
theorem isMetricCompatible_gauduchonConnection {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (t : ℝ) :
    CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)
      (gauduchonConnection J t) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [gauduchonConnection_eq_lichnerowicz_addOneForm,
    (isMetricCompatible_lichnerowiczConnection hJ).addOneForm_iff]
  intro x X Z Y
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right,
    inner_gauduchonSlopeOneForm_skew]
  ring

/-- Every Gauduchon connection `∇^t` preserves the almost complex structure (`∇^t J = 0`). -/
theorem gauduchonConnection_hom_toEndomorphism_eq_zero
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (t : ℝ) :
    (gauduchonConnection J t).hom (gauduchonConnection J t) J.toEndomorphism = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  funext x
  ext X Z
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h1 := (gauduchonConnection J t).hom_apply_eq_extend (gauduchonConnection J t) hJm X Z
  have h0 := (lichnerowiczConnection J).hom_apply_eq_extend (lichnerowiczConnection J) hJm X Z
  rw [lichnerowiczConnection_hom_toEndomorphism_eq_zero J] at h0
  simp only [Pi.zero_apply, zero_apply] at h0 ⊢
  rw [h1, gauduchonConnection_eq_lichnerowicz_addOneForm]
  simp only [CovariantDerivative.addOneForm_apply, add_apply, extend_apply_self,
    smul_apply, (J.toEndomorphism x).map_add, (J.toEndomorphism x).map_smul]
  have hBJ : gauduchonSlopeOneForm J x (J.toEndomorphism x Z) X =
      J.toEndomorphism x (gauduchonSlopeOneForm J x Z X) :=
    gauduchonSlopeOneForm_J_left hJ x Z X
  rw [hBJ, show lichnerowiczConnection J (fun y ↦ J.toEndomorphism y (extend E Z y)) x X =
    J.toEndomorphism x (lichnerowiczConnection J (extend E Z) x X) from sub_eq_zero.mp h0.symm]
  abel

/-- At `t = 0`, `gauduchonConnection J 0` is the Lichnerowicz (first canonical) connection
`∇^0_X Z = D_X Z - (1/2) J((D_X J) Z)`. -/
@[simp]
theorem gauduchonConnection_zero_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (Z : Π y : M, TangentSpace I y) (x : M) (X : TangentSpace I x) :
    gauduchonConnection J 0 Z x X =
      leviCivitaConnection I M Z x X -
        (2⁻¹ : ℝ) • J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
          J.toEndomorphism x X (Z x)) := by
  rw [gauduchonConnection_zero_eq, lichnerowiczConnection_apply]

/-- At `t = 1`, `gauduchonConnection J 1` is the Chern (second canonical) connection. -/
theorem gauduchonConnection_one_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (Z : Π y : M, TangentSpace I y) (x : M) (X Y : TangentSpace I x) :
    ⟪gauduchonConnection J 1 Z x X, Y⟫ =
      ⟪leviCivitaConnection I M Z x X, Y⟫ -
        (2⁻¹ : ℝ) *
          ⟪J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism x X (Z x)), Y⟫ +
        (4⁻¹ : ℝ) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x Y) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x Y X), Z x⟫ -
        (4⁻¹ : ℝ) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x (Z x)) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (Z x) X), Y⟫ := by
  simpa [one_div] using inner_gauduchonConnection_apply J 1 Z x X Y

/-- At `t = -1`, `gauduchonConnection J (-1)` is the Bismut connection. -/
theorem gauduchonConnection_neg_one_apply (J : TauCeti.SmoothAlmostComplexStructure I M)
    (Z : Π y : M, TangentSpace I y) (x : M) (X Y : TangentSpace I x) :
    ⟪gauduchonConnection J (-1) Z x X, Y⟫ =
      ⟪leviCivitaConnection I M Z x X, Y⟫ -
        (2⁻¹ : ℝ) *
          ⟪J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
            J.toEndomorphism x X (Z x)), Y⟫ -
        (4⁻¹ : ℝ) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x Y) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x Y X), Z x⟫ +
        (4⁻¹ : ℝ) *
          ⟪(leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (J x (Z x)) X +
            J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
              J.toEndomorphism x (Z x) X), Y⟫ := by
  have h := inner_gauduchonConnection_apply J (-1) Z x X Y
  linarith

section Smoothness

variable [T2Space M]

private lemma contMDiff_djAux (J : TauCeti.SmoothAlmostComplexStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x (djAux J x)) :=
  (leviCivitaConnection I M).contMDiff_hom (leviCivitaConnection I M) J.toEndomorphism.contMDiff

private lemma contMDiff_gauduchonPsi_section (J : TauCeti.SmoothAlmostComplexStructure I M)
    {U X : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun y ↦ gauduchonPsi J y (U y) (X y))) := by
  have hDJ := contMDiff_djAux J
  have hJU : CMDiff ∞ (T% (fun y ↦ J y (U y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hU
  have h1 : CMDiff ∞ (T% (fun y ↦ djAux J y (J y (U y)) (X y))) :=
    (hDJ.clm_bundle_apply hJU).clm_bundle_apply hX
  have h2 : CMDiff ∞ (T% (fun y ↦ J y (djAux J y (U y) (X y)))) :=
    J.toEndomorphism.contMDiff.clm_bundle_apply ((hDJ.clm_bundle_apply hU).clm_bundle_apply hX)
  exact h1.add_section h2

/-- Smoothness of `fun y ↦ gauduchonSlopeOneForm J y (Z y) (X y)` along smooth sections `Z, X`. -/
theorem contMDiff_gauduchonSlopeOneForm_section (J : TauCeti.SmoothAlmostComplexStructure I M)
    {Z X : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun y ↦ gauduchonSlopeOneForm J y (Z y) (X y))) := by
  let g := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  have hcov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
        (gauduchonPsiCovector J y (Z y) (X y))) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff
      (fun y ↦ gauduchonPsiCovector J y (Z y) (X y))).2 fun Y hY ↦ ?_
    have hpsi := contMDiff_gauduchonPsi_section J hY hX
    have hinn : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪gauduchonPsi J y (Y y) (X y), Z y⟫) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hpsi hZ
    exact fun y ↦ Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, hinn y⟩
  have hsharp : CMDiff ∞
      (T% (fun y ↦ g.sharp y (gauduchonPsiCovector J y (Z y) (X y)).toLinearMap)) :=
    g.contMDiff_sharp le_rfl hcov
  have hpsiZ := contMDiff_gauduchonPsi_section J hZ hX
  exact (contMDiff_const.smul_section hsharp).sub_section (contMDiff_const.smul_section hpsiZ)

/-- Smoothness of the Gauduchon slope bundle section `y ↦ gauduchonSlopeOneForm J y`. -/
theorem contMDiff_gauduchonSlopeOneForm (J : TauCeti.SmoothAlmostComplexStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (gauduchonSlopeOneForm J y)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (gauduchonSlopeOneForm J)).2 fun Z hZ ↦ ?_
  exact (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ gauduchonSlopeOneForm J y (Z y))).2
    fun X hX ↦ contMDiff_gauduchonSlopeOneForm_section J hZ hX

/-- Smoothness of Gauduchon's connection `∇^t` for every parameter `t ∈ ℝ`. -/
instance instContMDiffCovariantDerivativeGauduchonConnection
    (J : TauCeti.SmoothAlmostComplexStructure I M) (t : ℝ) :
    ContMDiffCovariantDerivative (gauduchonConnection J t) ∞ where
  contMDiff.contMDiff {Z} hZ := by
    have hZ' : CMDiff ∞ (T% Z) := contMDiffOn_univ.mp (by simpa using hZ)
    rw [contMDiffOn_univ]
    refine (TauCeti.Manifold.contMDiff_hom_iff
      (fun x ↦ gauduchonConnection J t Z x)).2 fun X hX ↦ ?_
    have hLich : CMDiff ∞ (T% (fun y ↦ lichnerowiczConnection J Z y (X y))) :=
      (lichnerowiczConnection J).contMDiff_apply hX hZ'
    have hSlope := contMDiff_gauduchonSlopeOneForm_section J hZ' hX
    simpa [gauduchonConnection_eq_lichnerowicz_addOneForm] using
      hLich.add_section (contMDiff_const.smul_section hSlope)

end Smoothness

/-! ### 2. Slope One-Form Contractions -/

private lemma threeForm_swap_01 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![v, u, w] = -Φ ![u, v, w] := by
  have h : ![v, u, w] = ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 := by ext i; fin_cases i <;> rfl
  rw [h]; simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (0 : Fin 3) ≠ 1)

private lemma threeForm_swap_12 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![u, w, v] = -Φ ![u, v, w] := by
  have h : ![u, w, v] = ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 := by ext i; fin_cases i <;> rfl
  rw [h]; simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (1 : Fin 3) ≠ 2)

private lemma threeForm_swap_02 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v w : W) : Φ ![w, v, u] = -Φ ![u, v, w] := by
  have h : ![w, v, u] = ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 2 := by ext i; fin_cases i <;> rfl
  rw [h]; simpa using Φ.toAlternatingMap.map_swap ![u, v, w] (by decide : (0 : Fin 3) ≠ 2)

private lemma threeForm_self_12 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v : W) : Φ ![u, v, v] = 0 := by
  have h := threeForm_swap_12 Φ u v v; linarith

private lemma threeForm_self_02 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : W [⋀^Fin 3]→L[ℝ] ℝ) (u v : W) : Φ ![u, v, u] = 0 := by
  have h := threeForm_swap_02 Φ u v u; linarith

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma almostComplexStructureAt_toLinearMap_apply
    (J : TauCeti.SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (J.almostComplexStructureAt x).toLinearMap v = J x v :=
  J.almostComplexStructureAt_apply x v

private lemma nijenhuisTraceless_J_left_middle_aux
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x (J x u) ![J x v, w] = -nijenhuisTraceless J x u ![v, w] := by
  change tracelessTorsionTensor (nijenhuisTensorForm J x) (J x u) ![J x v, w] =
    -tracelessTorsionTensor (nijenhuisTensorForm J x) u ![v, w]
  simp only [tracelessTorsionTensor_apply]
  have hn : nijenhuisTensorForm J x (J x u) ![J x v, w] = -nijenhuisTensorForm J x u ![v, w] := by
    rw [nijenhuisTensorForm_apply, nijenhuisTensorForm_apply, J.nijenhuis_apply_left,
      inner_neg_right, inner_neg_right, hJ.inner_apply_left, J.apply_apply, neg_neg]
  have hb1 := three_mul_bianchi_nijenhuisTensorForm hJ x (J x u) (J x v) w
  have hb2 := three_mul_bianchi_nijenhuisTensorForm hJ x u v w
  simp only [J.apply_apply] at hb1
  have ha1 : dFundamentalMinus J x ![-u, -v, J x w] = dFundamentalMinus J x ![u, v, J x w] := by
    have h1 := (threeForm_isLinearMap_one (dFundamentalMinus J x) (-v) (J x w)).map_neg u
    have h2 := (threeForm_isLinearMap_two (dFundamentalMinus J x) u (J x w)).map_neg v
    linarith
  have ha2 : dFundamentalMinus J x ![J x u, J x v, J x w] =
      -dFundamentalMinus J x ![u, v, J x w] := by
    change threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![J x u, J x v, J x w] =
      -threeFormMinus (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![u, v, J x w]
    simpa only [almostComplexStructureAt_toLinearMap_apply] using
      threeFormMinus_apply_J_left_middle (J.almostComplexStructureAt x)
        (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) u v (J x w)
  rw [ha1] at hb1; rw [ha2] at hb2; linarith

private lemma nijenhuisTraceless_J_left_right_aux
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v w : TangentSpace I x) :
    nijenhuisTraceless J x (J x u) ![v, J x w] = -nijenhuisTraceless J x u ![v, w] := by
  have hs1 : nijenhuisTraceless J x (J x u) ![v, J x w] =
      -nijenhuisTraceless J x (J x u) ![J x w, v] := by
    have hv : ![v, J x w] = ![J x w, v] ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
    rw [hv]; simpa using (nijenhuisTraceless J x (J x u)).toAlternatingMap.map_swap ![J x w, v]
      (by decide : (0 : Fin 2) ≠ 1)
  have hs2 : nijenhuisTraceless J x u ![v, w] = -nijenhuisTraceless J x u ![w, v] := by
    have hv : ![v, w] = ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
    rw [hv]; simpa using (nijenhuisTraceless J x u).toAlternatingMap.map_swap ![w, v]
      (by decide : (0 : Fin 2) ≠ 1)
  rw [hs1, nijenhuisTraceless_J_left_middle_aux hJ, hs2, neg_neg]

private lemma inner_gauduchonPsi_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (U X W : TangentSpace I x) :
    ⟪gauduchonPsi J x U X, W⟫ =
      dFundamentalPlus J x ![J x X, U, W] + dFundamentalPlus J x ![X, U, J x W] := by
  dsimp only [gauduchonPsi, djAux]
  rw [inner_add_left, hJ.inner_apply_left, ← covDerivFundamental_apply hJ,
    ← covDerivFundamental_apply hJ, covDerivFundamental_eq hJ x (J x U) X W,
    covDerivFundamental_eq hJ x U X (J x W)]
  have hdm : dFundamentalMinus J x ![J x U, X, W] = dFundamentalMinus J x ![U, X, J x W] := by
    have h1 : dFundamentalMinus J x ![J x U, X, J x (J x W)] =
        -dFundamentalMinus J x ![U, X, J x W] := by
      change threeFormMinus (J.almostComplexStructureAt x)
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![J x U, X, J x (J x W)] =
        -threeFormMinus (J.almostComplexStructureAt x)
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) ![U, X, J x W]
      simpa only [almostComplexStructureAt_toLinearMap_apply] using
        threeFormMinus_apply_J_left_right (J.almostComplexStructureAt x)
          (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) U X (J x W)
    rw [J.apply_apply, (threeForm_isLinearMap_three (dFundamentalMinus J x) (J x U) X).map_neg W]
      at h1
    linarith
  have hn1 : nijenhuisTraceless J x (J x (J x U)) ![X, W] = -nijenhuisTraceless J x U ![X, W] := by
    rw [J.apply_apply, map_neg, ContinuousAlternatingMap.neg_apply]
  have hn2 : nijenhuisTraceless J x (J x U) ![X, J x W] = -nijenhuisTraceless J x U ![X, W] :=
    nijenhuisTraceless_J_left_right_aux hJ x U X W
  let Φp := dFundamentalPlus J x
  have hp1 : Φp ![U, J x X, J x (J x W)] = -Φp ![U, J x X, W] := by
    rw [J.apply_apply]; exact (threeForm_isLinearMap_three Φp U (J x X)).map_neg W
  have hp_sum : Φp ![J x U, X, W] - Φp ![U, J x X, W] - Φp ![U, X, J x W] +
      Φp ![J x U, J x X, J x W] = 2 * Φp ![J x U, X, W] := by
    have h := threeFormPlus_J_sum_eq_two_mul (J.almostComplexStructureAt x)
      (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) (J x U) X W
    simp only [J.almostComplexStructureAt_apply x, J.apply_apply] at h
    change Φp ![J x U, X, W] + Φp ![-U, J x X, W] + Φp ![-U, X, J x W] +
      Φp ![J x U, J x X, J x W] = 2 * Φp ![J x U, X, W] at h
    rw [(threeForm_isLinearMap_one Φp (J x X) W).map_neg U,
      (threeForm_isLinearMap_one Φp X (J x W)).map_neg U] at h
    linarith
  have hs1 : Φp ![U, J x X, W] = -Φp ![J x X, U, W] := threeForm_swap_01 Φp (J x X) U W
  have hs2 : Φp ![U, X, J x W] = -Φp ![X, U, J x W] := threeForm_swap_01 Φp X U (J x W)
  change (3⁻¹ : ℝ) * dFundamentalMinus J x ![J x U, X, W] -
      (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x (J x U)) ![X, W] +
      (2⁻¹ : ℝ) * (Φp ![J x U, X, W] - Φp ![J x U, J x X, J x W]) +
      -((3⁻¹ : ℝ) * dFundamentalMinus J x ![U, X, J x W] -
        (2⁻¹ : ℝ) * nijenhuisTraceless J x (J x U) ![X, J x W] +
        (2⁻¹ : ℝ) * (Φp ![U, X, J x W] - Φp ![U, J x X, J x (J x W)])) =
    Φp ![J x X, U, W] + Φp ![X, U, J x W]
  rw [hdm, hn1, hn2, hp1]
  linarith

private lemma inner_gauduchonSlopeOneForm_eq {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (Z X Y : TangentSpace I x) :
    ⟪gauduchonSlopeOneForm J x Z X, Y⟫ =
      (4⁻¹ : ℝ) * (dFundamentalPlus J x ![X, J x Y, Z] + dFundamentalPlus J x ![X, Y, J x Z]) +
        (2⁻¹ : ℝ) * dFundamentalPlus J x ![J x X, Y, Z] := by
  rw [inner_gauduchonSlopeOneForm_apply, inner_gauduchonPsi_eq hJ, inner_gauduchonPsi_eq hJ]
  let Φp := dFundamentalPlus J x
  have h1 : Φp ![J x X, Z, Y] = -Φp ![J x X, Y, Z] := threeForm_swap_12 Φp (J x X) Y Z
  have h2 : Φp ![X, Z, J x Y] = -Φp ![X, J x Y, Z] := threeForm_swap_12 Φp X (J x Y) Z
  change (4⁻¹ : ℝ) * (Φp ![J x X, Y, Z] + Φp ![X, Y, J x Z]) -
    (4⁻¹ : ℝ) * (Φp ![J x X, Z, Y] + Φp ![X, Z, J x Y]) = _
  rw [h1, h2]; ring

private lemma four_mul_inner_gauduchonSlopeOneForm_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (Z X Y : TangentSpace I x) :
    4 * ⟪gauduchonSlopeOneForm J x Z X, Y⟫ =
      dFundamentalPlus J x ![J x X, Y, Z] +
        dFundamentalPlus J x ![J x X, J x Y, J x Z] := by
  rw [inner_gauduchonSlopeOneForm_eq hJ]
  let Φp := dFundamentalPlus J x
  have hp := threeFormPlus_J_sum_eq_two_mul (J.almostComplexStructureAt x)
    (TauCeti.mextDeriv J.fundamentalTwoForm.1 x) (J x X) Y Z
  simp only [J.almostComplexStructureAt_apply x, J.apply_apply] at hp
  change Φp ![J x X, Y, Z] + Φp ![-X, J x Y, Z] + Φp ![-X, Y, J x Z] +
    Φp ![J x X, J x Y, J x Z] = 2 * Φp ![J x X, Y, Z] at hp
  rw [(threeForm_isLinearMap_one Φp (J x Y) Z).map_neg X,
    (threeForm_isLinearMap_one Φp Y (J x Z)).map_neg X] at hp
  change 4 * ((4⁻¹ : ℝ) * (Φp ![X, J x Y, Z] + Φp ![X, Y, J x Z]) +
    (2⁻¹ : ℝ) * Φp ![J x X, Y, Z]) = Φp ![J x X, Y, Z] + Φp ![J x X, J x Y, J x Z]
  linarith

/-- Orthonormal-basis trace `∑ b, ⟪B(J e_b, u), e_b⟫ = -⟪J α_F^♯, u⟫`. -/
theorem sum_inner_gauduchonSlopeOneForm_J {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u : TangentSpace I x) :
    ∑ i, ⟪gauduchonSlopeOneForm J x (J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) u,
        stdOrthonormalBasis ℝ (TangentSpace I x) i⟫ =
      -⟪J x (leeVectorField J x), u⟫ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hterm : ∀ i, ⟪gauduchonSlopeOneForm J x (J x (b i)) u, b i⟫ =
      (2⁻¹ : ℝ) * dFundamentalPlus J x ![J x u, b i, J x (b i)] := fun i ↦ by
    rw [inner_gauduchonSlopeOneForm_eq hJ, J.apply_apply,
      (threeForm_isLinearMap_three (dFundamentalPlus J x) u (b i)).map_neg (b i),
      threeForm_self_12 (dFundamentalPlus J x) u (J x (b i)),
      threeForm_self_12 (dFundamentalPlus J x) u (b i)]
    ring
  dsimp only [b] at hterm
  simp only [hterm, ← Finset.mul_sum]
  have hlee := inner_leeVectorField_left hJ x (J x u)
  rw [← leeCovector_dFundamentalPlus_eq hJ, leeCovector_apply] at hlee
  simp only [J.almostComplexStructureAt_apply x] at hlee
  have hJinner := hJ.inner_apply_left x (leeVectorField J x) u
  linarith

/-- Diagonal orthonormal-basis trace `∑ i, B(e_i, e_i) = (1 / 2) α_F^♯`. -/
theorem sum_gauduchonSlopeOneForm_self {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ i, gauduchonSlopeOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) =
      (2⁻¹ : ℝ) • leeVectorField J x := by
  apply ext_inner_right ℝ
  intro w
  rw [sum_inner, real_inner_smul_left]
  have hterm : ∀ i,
      ⟪gauduchonSlopeOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) i), w⟫ =
        (4⁻¹ : ℝ) * dFundamentalPlus J x
          ![w, stdOrthonormalBasis ℝ (TangentSpace I x) i,
            J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)] := fun i ↦ by
    let bi := stdOrthonormalBasis ℝ (TangentSpace I x) i
    change ⟪gauduchonSlopeOneForm J x bi bi, w⟫ = (4⁻¹ : ℝ) * dFundamentalPlus J x ![w, bi, J x bi]
    rw [inner_gauduchonSlopeOneForm_eq hJ, threeForm_self_02 (dFundamentalPlus J x) bi (J x w),
      threeForm_swap_01 (dFundamentalPlus J x) w bi (J x bi),
      threeForm_cyclic_apply (dFundamentalPlus J x) (J x bi) w bi]
    ring
  simp only [hterm, ← Finset.mul_sum]
  have hlee := inner_leeVectorField_left hJ x w
  rw [← leeCovector_dFundamentalPlus_eq hJ, leeCovector_apply] at hlee
  simp only [J.almostComplexStructureAt_apply x] at hlee
  linarith

/-- Trace identity `∑ i, ⟪B(Z, e_i), e_i⟫ = -(1 / 2) ⟪α_F^♯, Z⟫`. -/
theorem sum_inner_gauduchonSlopeOneForm_diag {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (Z : TangentSpace I x) :
    ∑ i, ⟪gauduchonSlopeOneForm J x Z (stdOrthonormalBasis ℝ (TangentSpace I x) i),
        stdOrthonormalBasis ℝ (TangentSpace I x) i⟫ =
      -(2⁻¹ : ℝ) * ⟪leeVectorField J x, Z⟫ := by
  have hskew : ∀ i,
      ⟪gauduchonSlopeOneForm J x Z (stdOrthonormalBasis ℝ (TangentSpace I x) i),
          stdOrthonormalBasis ℝ (TangentSpace I x) i⟫ =
        -⟪Z, gauduchonSlopeOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)⟫ := fun i ↦
    inner_gauduchonSlopeOneForm_skew J x Z _ _
  simp only [hskew, Finset.sum_neg_distrib]
  rw [← inner_sum, sum_gauduchonSlopeOneForm_self hJ, real_inner_smul_right, real_inner_comm]
  ring

/-- Vanishing quadratic trace `∑ b, ⟪B(B(J e_b, u), w), e_b⟫ = 0`. -/
theorem sum_inner_gauduchonSlopeOneForm_comp_J_eq_zero
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M)
    (u w : TangentSpace I x) :
    ∑ b, ⟪gauduchonSlopeOneForm J x
          (gauduchonSlopeOneForm J x (J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)) u) w,
        stdOrthonormalBasis ℝ (TangentSpace I x) b⟫ = 0 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h1 : ∀ b, ⟪gauduchonSlopeOneForm J x (gauduchonSlopeOneForm J x (J x (e b)) u) w, e b⟫ =
      -⟪J x (gauduchonSlopeOneForm J x (e b) u), gauduchonSlopeOneForm J x (e b) w⟫ := fun b ↦ by
    rw [inner_gauduchonSlopeOneForm_skew, gauduchonSlopeOneForm_J_left hJ]
  have h2 : (∑ b, ⟪J x (gauduchonSlopeOneForm J x (e b) u), gauduchonSlopeOneForm J x (e b) w⟫) =
      -(∑ c, ⟪J x (gauduchonSlopeOneForm J x (e c) u), gauduchonSlopeOneForm J x (e c) w⟫) := by
    have hparseval : ∀ b,
        ⟪J x (gauduchonSlopeOneForm J x (e b) u), gauduchonSlopeOneForm J x (e b) w⟫ =
          -∑ c, ⟪e b, J x (gauduchonSlopeOneForm J x (e c) u)⟫ *
            ⟪gauduchonSlopeOneForm J x (e c) w, e b⟫ := fun b ↦ by
      rw [← e.sum_inner_mul_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc1 : ⟪J x (gauduchonSlopeOneForm J x (e b) u), e c⟫ =
          ⟪e b, J x (gauduchonSlopeOneForm J x (e c) u)⟫ := by
        rw [hJ.inner_apply_left, inner_gauduchonSlopeOneForm_skew, neg_neg,
          gauduchonSlopeOneForm_J_left hJ]
      have hc2 : ⟪e c, gauduchonSlopeOneForm J x (e b) w⟫ =
          -⟪gauduchonSlopeOneForm J x (e c) w, e b⟫ := by
        rw [real_inner_comm, inner_gauduchonSlopeOneForm_skew, real_inner_comm]
      rw [hc1, hc2]; ring
    conv_lhs => simp only [hparseval, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine neg_inj.mpr (Finset.sum_congr rfl fun c _ ↦ ?_)
    have hcomm : ∀ b, ⟪e b, J x (gauduchonSlopeOneForm J x (e c) u)⟫ *
        ⟪gauduchonSlopeOneForm J x (e c) w, e b⟫ =
        ⟪J x (gauduchonSlopeOneForm J x (e c) u), e b⟫ *
          ⟪e b, gauduchonSlopeOneForm J x (e c) w⟫ := fun b ↦ by
      rw [real_inner_comm (e b), real_inner_comm _ (e b)]
    simp only [hcomm]
    exact e.sum_inner_mul_inner _ _
  dsimp only [e] at h1 h2 ⊢
  simp only [h1, Finset.sum_neg_distrib]
  linarith

/-- Swapped quadratic contraction `∑_{a, b} ⟪B(e_b, e_a), B(e_a, e_b)⟫ = -(1 / 2) ‖(dF)⁺‖²`. -/
theorem sum_inner_gauduchonSlopeOneForm_swap_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ a, ∑ b,
        ⟪gauduchonSlopeOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)
            (stdOrthonormalBasis ℝ (TangentSpace I x) a),
          gauduchonSlopeOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
            (stdOrthonormalBasis ℝ (TangentSpace I x) b)⟫ =
      -(2⁻¹ : ℝ) * TauCeti.alternatingFormInner (TangentSpace I x) 3
        (dFundamentalPlus J x) (dFundamentalPlus J x) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Φp := dFundamentalPlus J x
  have hJx := hermitian_isometry_at hJ x
  have h16 : 16 * (∑ a, ∑ b, ⟪gauduchonSlopeOneForm J x (e b) (e a),
      gauduchonSlopeOneForm J x (e a) (e b)⟫) =
      ∑ a, ∑ b, ∑ c,
        (Φp ![J x (e a), e b, e c] + Φp ![J x (e a), J x (e b), J x (e c)]) *
          (Φp ![J x (e b), e a, e c] + Φp ![J x (e b), J x (e a), J x (e c)]) := by
    have hp : ∀ a b, 16 * ⟪gauduchonSlopeOneForm J x (e b) (e a),
        gauduchonSlopeOneForm J x (e a) (e b)⟫ =
        ∑ c, (4 * ⟪gauduchonSlopeOneForm J x (e b) (e a), e c⟫) *
          (4 * ⟪gauduchonSlopeOneForm J x (e a) (e b), e c⟫) := fun a b ↦ by
      rw [← e.sum_inner_mul_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [real_inner_comm _ (e c)]; ring
    simp only [Finset.mul_sum, hp]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [four_mul_inner_gauduchonSlopeOneForm_eq hJ, four_mul_inner_gauduchonSlopeOneForm_eq hJ]
    have hs1 : Φp ![J x (e a), e c, e b] = -Φp ![J x (e a), e b, e c] :=
      threeForm_swap_12 Φp _ _ _
    have hs2 : Φp ![J x (e a), J x (e c), J x (e b)] = -Φp ![J x (e a), J x (e b), J x (e c)] :=
      threeForm_swap_12 Φp _ _ _
    have hs3 : Φp ![J x (e b), e c, e a] = -Φp ![J x (e b), e a, e c] :=
      threeForm_swap_12 Φp _ _ _
    have hs4 : Φp ![J x (e b), J x (e c), J x (e a)] = -Φp ![J x (e b), J x (e a), J x (e c)] :=
      threeForm_swap_12 Φp _ _ _
    dsimp only [Φp] at hs1 hs2 hs3 hs4 ⊢
    rw [hs1, hs2, hs3, hs4]; ring
  have hS12 : (∑ a, ∑ b, ∑ c, Φp ![J x (e a), e b, e c] * Φp ![J x (e b), J x (e a), J x (e c)]) =
      -2 * TauCeti.alternatingFormInner (TangentSpace I x) 3 Φp Φp := by
    have hsw : ∀ a b c, Φp ![J x (e a), e b, e c] * Φp ![J x (e b), J x (e a), J x (e c)] =
        -(Φp ![J x (e a), e b, e c] * Φp ![J x (e a), J x (e b), J x (e c)]) := fun a b c ↦ by
      rw [threeForm_swap_01 Φp (J x (e a)) (J x (e b)) (J x (e c))]; ring
    simp only [hsw, Finset.sum_neg_distrib]
    have hJsum : ∀ b c,
        (∑ a, Φp ![J x (e a), e b, e c] * Φp ![J x (e a), J x (e b), J x (e c)]) =
          ∑ a, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := fun b c ↦ by
      let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun u v ↦ Φp ![u, e b, e c] * Φp ![v, J x (e b), J x (e c)])
          (fun u₁ u₂ v ↦ by rw [(threeForm_isLinearMap_one Φp (e b) (e c)).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_one Φp (e b) (e c)).map_smul]; simp [mul_assoc])
          (fun u v₁ v₂ ↦ by
            rw [(threeForm_isLinearMap_one Φp (J x (e b)) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_one Φp (J x (e b)) (J x (e c))).map_smul]
            simp [mul_left_comm])
      simpa [B, almostComplexStructureAt_toLinearMap_apply] using
        sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have hcomm :
        (∑ a, ∑ b, ∑ c, Φp ![J x (e a), e b, e c] * Φp ![J x (e a), J x (e b), J x (e c)]) =
          ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
      calc (∑ a, ∑ b, ∑ c, Φp ![J x (e a), e b, e c] * Φp ![J x (e a), J x (e b), J x (e c)])
          = ∑ b, ∑ c, ∑ a, Φp ![J x (e a), e b, e c] * Φp ![J x (e a), J x (e b), J x (e c)] := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ a, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] :=
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ hJsum b c
        _ = ∑ c, ∑ a, ∑ b, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm]
    have hcr := sum_dFundamentalPlus_mul_J_middle_right_eq (J := J) x
    dsimp only [e, Φp] at hcr ⊢
    linarith
  have hS21 : (∑ a, ∑ b, ∑ c, Φp ![J x (e a), J x (e b), J x (e c)] * Φp ![J x (e b), e a, e c]) =
      -2 * TauCeti.alternatingFormInner (TangentSpace I x) 3 Φp Φp := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (Φp ![J x (e _), J x (e _), J x (e _)])]
    exact hS12
  have hS22 : (∑ a, ∑ b, ∑ c,
      Φp ![J x (e a), J x (e b), J x (e c)] * Φp ![J x (e b), J x (e a), J x (e c)]) =
      -6 * TauCeti.alternatingFormInner (TangentSpace I x) 3 Φp Φp := by
    have hsw : ∀ a b c,
        Φp ![J x (e a), J x (e b), J x (e c)] * Φp ![J x (e b), J x (e a), J x (e c)] =
          -Φp ![J x (e a), J x (e b), J x (e c)] ^ 2 := fun a b c ↦ by
      rw [threeForm_swap_01 Φp (J x (e a)) (J x (e b)) (J x (e c))]; ring
    simp only [hsw, Finset.sum_neg_distrib]
    have hJa : ∀ b c, (∑ a, Φp ![J x (e a), J x (e b), J x (e c)] ^ 2) =
        ∑ a, Φp ![e a, J x (e b), J x (e c)] ^ 2 := fun b c ↦ by
      let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun u v ↦ Φp ![u, J x (e b), J x (e c)] * Φp ![v, J x (e b), J x (e c)])
          (fun u₁ u₂ v ↦ by
            rw [(threeForm_isLinearMap_one Φp (J x (e b)) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_one Φp (J x (e b)) (J x (e c))).map_smul]; simp [mul_assoc])
          (fun u v₁ v₂ ↦ by
            rw [(threeForm_isLinearMap_one Φp (J x (e b)) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_one Φp (J x (e b)) (J x (e c))).map_smul]
            simp [mul_left_comm])
      simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
        sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have hJb : ∀ a c, (∑ b, Φp ![e a, J x (e b), J x (e c)] ^ 2) =
        ∑ b, Φp ![e a, e b, J x (e c)] ^ 2 := fun a c ↦ by
      let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun u v ↦ Φp ![e a, u, J x (e c)] * Φp ![e a, v, J x (e c)])
          (fun u₁ u₂ v ↦ by rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_smul]; simp [mul_assoc])
          (fun u v₁ v₂ ↦ by rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_two Φp (e a) (J x (e c))).map_smul]; simp [mul_left_comm])
      simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
        sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have hJc : ∀ a b, (∑ c, Φp ![e a, e b, J x (e c)] ^ 2) = ∑ c, Φp ![e a, e b, e c] ^ 2 :=
      fun a b ↦ by
        let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ (fun u v ↦ Φp ![e a, e b, u] * Φp ![e a, e b, v])
            (fun u₁ u₂ v ↦ by rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_add]; ring)
            (fun r u v ↦ by
              rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_smul]; simp [mul_assoc])
            (fun u v₁ v₂ ↦ by rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_add]; ring)
            (fun r u v ↦ by
              rw [(threeForm_isLinearMap_three Φp (e a) (e b)).map_smul]; simp [mul_left_comm])
        simpa [B, sq, almostComplexStructureAt_toLinearMap_apply] using
          sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have htot : (∑ a, ∑ b, ∑ c, Φp ![J x (e a), J x (e b), J x (e c)] ^ 2) =
        ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2 := by
      calc (∑ a, ∑ b, ∑ c, Φp ![J x (e a), J x (e b), J x (e c)] ^ 2)
          = ∑ b, ∑ c, ∑ a, Φp ![J x (e a), J x (e b), J x (e c)] ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ a, Φp ![e a, J x (e b), J x (e c)] ^ 2 :=
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ hJa b c
        _ = ∑ c, ∑ a, ∑ b, Φp ![e a, J x (e b), J x (e c)] ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, Φp ![e a, e b, J x (e c)] ^ 2 :=
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ hJb a c
        _ = ∑ a, ∑ b, ∑ c, Φp ![e a, e b, J x (e c)] ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hJc a b
    rw [htot]
    have hnrm := alternatingFormInner_three_self_eq_sum e Φp
    linarith
  have hS11 : (∑ a, ∑ b, ∑ c, Φp ![J x (e a), e b, e c] * Φp ![J x (e b), e a, e c]) =
      2 * TauCeti.alternatingFormInner (TangentSpace I x) 3 Φp Φp := by
    have hJa : ∀ b c, (∑ a, Φp ![J x (e a), e b, e c] * Φp ![J x (e b), e a, e c]) =
        ∑ a, Φp ![e a, e b, e c] * Φp ![J x (e b), -J x (e a), e c] := fun b c ↦ by
      let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
        LinearMap.mk₂ ℝ (fun u v ↦ Φp ![u, e b, e c] * Φp ![J x (e b), -J x v, e c])
          (fun u₁ u₂ v ↦ by rw [(threeForm_isLinearMap_one Φp (e b) (e c)).map_add]; ring)
          (fun r u v ↦ by
            rw [(threeForm_isLinearMap_one Φp (e b) (e c)).map_smul]; simp [mul_assoc])
          (fun u v₁ v₂ ↦ by
            change _ * Φp ![J x (e b), -(J.toEndomorphism x (v₁ + v₂)), e c] = _
            rw [map_add, neg_add, (threeForm_isLinearMap_two Φp (J x (e b)) (e c)).map_add]; ring)
          (fun r u v ↦ by
            change _ * Φp ![J x (e b), -(J.toEndomorphism x (r • v)), e c] = _
            rw [map_smul, ← smul_neg,
              (threeForm_isLinearMap_two Φp (J x (e b)) (e c)).map_smul]
            simp [mul_left_comm])
      have hinv := sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
      simpa [B, almostComplexStructureAt_toLinearMap_apply, J.apply_apply] using hinv
    have hrew : ∀ a b c, Φp ![e a, e b, e c] * Φp ![J x (e b), -J x (e a), e c] =
        Φp ![e c, e b, e a] * Φp ![e c, J x (e b), J x (e a)] := fun a b c ↦ by
      rw [(threeForm_isLinearMap_two Φp (J x (e b)) (e c)).map_neg (J x (e a)),
        threeForm_swap_02 Φp (e c) (e b) (e a),
        ← threeForm_cyclic_apply Φp (e c) (J x (e b)) (J x (e a))]
      ring
    calc (∑ a, ∑ b, ∑ c, Φp ![J x (e a), e b, e c] * Φp ![J x (e b), e a, e c])
        = ∑ b, ∑ c, ∑ a, Φp ![J x (e a), e b, e c] * Φp ![J x (e b), e a, e c] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ a, Φp ![e a, e b, e c] * Φp ![J x (e b), -J x (e a), e c] :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ hJa b c
      _ = ∑ b, ∑ c, ∑ a, Φp ![e c, e b, e a] * Φp ![e c, J x (e b), J x (e a)] := by
          simp_rw [hrew]
      _ = ∑ c, ∑ b, ∑ a, Φp ![e c, e b, e a] * Φp ![e c, J x (e b), J x (e a)] := Finset.sum_comm
      _ = 2 * TauCeti.alternatingFormInner (TangentSpace I x) 3 Φp Φp :=
          sum_dFundamentalPlus_mul_J_middle_right_eq x
  have hexp : ∀ a b c,
      (Φp ![J x (e a), e b, e c] + Φp ![J x (e a), J x (e b), J x (e c)]) *
        (Φp ![J x (e b), e a, e c] + Φp ![J x (e b), J x (e a), J x (e c)]) =
      Φp ![J x (e a), e b, e c] * Φp ![J x (e b), e a, e c] +
        Φp ![J x (e a), e b, e c] * Φp ![J x (e b), J x (e a), J x (e c)] +
        Φp ![J x (e a), J x (e b), J x (e c)] * Φp ![J x (e b), e a, e c] +
        Φp ![J x (e a), J x (e b), J x (e c)] * Φp ![J x (e b), J x (e a), J x (e c)] :=
    fun _ _ _ ↦ by ring
  simp only [hexp, Finset.sum_add_distrib] at h16
  rw [hS11, hS12, hS21, hS22] at h16
  dsimp only [e, Φp] at h16 ⊢
  linarith

/-- Torsion contraction `∑_{a, b} ⟪B(e_b, A^0(e_b, e_a) - A^0(e_a, e_b)), e_a⟫ = ‖(dF)⁺‖²`. -/
theorem sum_inner_gauduchonSlopeOneForm_lichnerowicz_torsion_eq
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    ∑ a, ∑ b,
        ⟪gauduchonSlopeOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)
            (lichnerowiczDiffOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) b)
              (stdOrthonormalBasis ℝ (TangentSpace I x) a) -
              lichnerowiczDiffOneForm J x (stdOrthonormalBasis ℝ (TangentSpace I x) a)
                (stdOrthonormalBasis ℝ (TangentSpace I x) b)),
          stdOrthonormalBasis ℝ (TangentSpace I x) a⟫ =
      TauCeti.alternatingFormInner (TangentSpace I x) 3
        (dFundamentalPlus J x) (dFundamentalPlus J x) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Φp := dFundamentalPlus J x
  have hJx := hermitian_isometry_at hJ x
  have h8 : ∀ a b,
      8 * ⟪gauduchonSlopeOneForm J x (e b)
          (lichnerowiczDiffOneForm J x (e b) (e a) - lichnerowiczDiffOneForm J x (e a) (e b)),
        e a⟫ =
        Φp ![djAux J x (e a) (e b), e a, e b] - Φp ![djAux J x (e b) (e a), e a, e b] +
          (Φp ![djAux J x (e a) (e b), J x (e a), J x (e b)] -
            Φp ![djAux J x (e b) (e a), J x (e a), J x (e b)]) := fun a b ↦ by
    have hJu : J x (lichnerowiczDiffOneForm J x (e b) (e a) -
        lichnerowiczDiffOneForm J x (e a) (e b)) =
        (2⁻¹ : ℝ) • (djAux J x (e a) (e b) - djAux J x (e b) (e a)) := by
      rw [lichnerowiczDiffOneForm_apply, lichnerowiczDiffOneForm_apply]
      change (J.toEndomorphism x)
        (-(2⁻¹ : ℝ) • J x (djAux J x (e a) (e b)) -
          -(2⁻¹ : ℝ) • J x (djAux J x (e b) (e a))) = _
      rw [map_sub, map_smul, map_smul]
      change -(2⁻¹ : ℝ) • J x (J x (djAux J x (e a) (e b))) -
        -(2⁻¹ : ℝ) • J x (J x (djAux J x (e b) (e a))) = _
      rw [J.apply_apply, J.apply_apply]
      module
    have h4 := four_mul_inner_gauduchonSlopeOneForm_eq hJ x (e b)
      (lichnerowiczDiffOneForm J x (e b) (e a) - lichnerowiczDiffOneForm J x (e a) (e b)) (e a)
    rw [hJu, (threeForm_isLinearMap_one Φp (e a) (e b)).map_smul,
      (threeForm_isLinearMap_one Φp (e a) (e b)).map_sub,
      (threeForm_isLinearMap_one Φp (J x (e a)) (J x (e b))).map_smul,
      (threeForm_isLinearMap_one Φp (J x (e a)) (J x (e b))).map_sub] at h4
    dsimp only [Φp] at h4 ⊢
    simp only [smul_eq_mul] at h4
    linarith
  have hsym1 : (∑ a, ∑ b, Φp ![djAux J x (e b) (e a), e a, e b]) =
      -(∑ a, ∑ b, Φp ![djAux J x (e a) (e b), e a, e b]) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦
      threeForm_swap_12 Φp (djAux J x (e a) (e b)) (e a) (e b)
  have hsym2 : (∑ a, ∑ b, Φp ![djAux J x (e b) (e a), J x (e a), J x (e b)]) =
      -(∑ a, ∑ b, Φp ![djAux J x (e a) (e b), J x (e a), J x (e b)]) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦
      threeForm_swap_12 Φp (djAux J x (e a) (e b)) (J x (e a)) (J x (e b))
  have hd_expand : ∀ a b (u v : TangentSpace I x),
      Φp ![djAux J x (e a) (e b), u, v] =
        ∑ c, covDerivFundamental J x (e a) ![e b, e c] * Φp ![u, v, e c] := fun a b u v ↦ by
    have hv : djAux J x (e a) (e b) = ∑ c, ⟪djAux J x (e a) (e b), e c⟫ • e c := by
      simpa only [e.repr_apply_apply, real_inner_comm] using
        (e.sum_repr (djAux J x (e a) (e b))).symm
    let L := (threeForm_isLinearMap_one Φp u v).mk'
    change L (djAux J x (e a) (e b)) = _
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change Φp ![(⟪djAux J x (e a) (e b), e c⟫ • e c), u, v] = _
    dsimp only [djAux]
    rw [(threeForm_isLinearMap_one Φp u v).map_smul, smul_eq_mul,
      ← covDerivFundamental_apply hJ, threeForm_cyclic_apply Φp (e c) u v]
  have hexp1 : (∑ a, ∑ b, Φp ![djAux J x (e a) (e b), e a, e b]) =
      ∑ a, ∑ b, ∑ c, covDerivFundamental J x (e a) ![e b, e c] * Φp ![e a, e b, e c] :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hd_expand a b (e a) (e b)
  have hexp2 : (∑ a, ∑ b, Φp ![djAux J x (e a) (e b), J x (e a), J x (e b)]) =
      ∑ a, ∑ b, ∑ c, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
        Φp ![e a, e b, e c] := by
    have hstep1 : (∑ a, ∑ b, Φp ![djAux J x (e a) (e b), J x (e a), J x (e b)]) =
        ∑ a, ∑ b, ∑ c, covDerivFundamental J x (e a) ![e b, e c] *
          Φp ![J x (e a), J x (e b), e c] :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        hd_expand a b (J x (e a)) (J x (e b))
    rw [hstep1]
    have hJa : ∀ b c,
        (∑ a, covDerivFundamental J x (e a) ![e b, e c] * Φp ![J x (e a), J x (e b), e c]) =
          ∑ a, covDerivFundamental J x (-J x (e a)) ![e b, e c] * Φp ![e a, J x (e b), e c] :=
      fun b c ↦ by
        let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ
            (fun u v ↦ covDerivFundamental J x (-J x u) ![e b, e c] * Φp ![v, J x (e b), e c])
            (fun u₁ u₂ v ↦ by
              change covDerivFundamental J x (-(J.toEndomorphism x (u₁ + u₂))) ![e b, e c] * _ = _
              rw [map_add, neg_add, map_add, ContinuousAlternatingMap.add_apply]; ring)
            (fun r u v ↦ by
              change covDerivFundamental J x (-(J.toEndomorphism x (r • u))) ![e b, e c] * _ = _
              rw [map_smul, ← smul_neg, map_smul]; simp [mul_assoc])
            (fun u v₁ v₂ ↦ by rw [(threeForm_isLinearMap_one Φp (J x (e b)) (e c)).map_add]; ring)
            (fun r u v ↦ by
              rw [(threeForm_isLinearMap_one Φp (J x (e b)) (e c)).map_smul]; simp [mul_left_comm])
        simpa [B, almostComplexStructureAt_toLinearMap_apply, J.apply_apply] using
          sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
    have hJb : ∀ a c,
        (∑ b, covDerivFundamental J x (-J x (e a)) ![e b, e c] * Φp ![e a, J x (e b), e c]) =
          ∑ b, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] * Φp ![e a, e b, e c] :=
      fun a c ↦ by
        let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
          LinearMap.mk₂ ℝ
            (fun u v ↦ covDerivFundamental J x (-J x (e a)) ![-J x u, e c] * Φp ![e a, v, e c])
            (fun u₁ u₂ v ↦ by
              change covDerivFundamental J x (-J x (e a))
                ![-(J.toEndomorphism x (u₁ + u₂)), e c] * _ = _
              rw [map_add, neg_add,
                (twoForm_isLinearMap_one (covDerivFundamental J x (-J x (e a))) (e c)).map_add]
              ring)
            (fun r u v ↦ by
              change covDerivFundamental J x (-J x (e a))
                ![-(J.toEndomorphism x (r • u)), e c] * _ = _
              rw [map_smul, ← smul_neg,
                (twoForm_isLinearMap_one (covDerivFundamental J x (-J x (e a))) (e c)).map_smul]
              simp [mul_assoc])
            (fun u v₁ v₂ ↦ by rw [(threeForm_isLinearMap_two Φp (e a) (e c)).map_add]; ring)
            (fun r u v ↦ by
              rw [(threeForm_isLinearMap_two Φp (e a) (e c)).map_smul]; simp [mul_left_comm])
        have hinv := sum_orthonormalBasis_bilin_J e (J.almostComplexStructureAt x) hJx B
        simp only [B, LinearMap.mk₂_apply, almostComplexStructureAt_toLinearMap_apply,
          J.apply_apply, neg_neg] at hinv
        dsimp only at hinv ⊢
        rw [hinv]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_neg, ContinuousAlternatingMap.neg_apply,
          (twoForm_isLinearMap_one (covDerivFundamental J x (J x (e a))) (e c)).map_neg]
        ring
    calc (∑ a, ∑ b, ∑ c,
          covDerivFundamental J x (e a) ![e b, e c] * Φp ![J x (e a), J x (e b), e c])
        = ∑ b, ∑ c, ∑ a, covDerivFundamental J x (e a) ![e b, e c] *
            Φp ![J x (e a), J x (e b), e c] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ a, covDerivFundamental J x (-J x (e a)) ![e b, e c] *
            Φp ![e a, J x (e b), e c] :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ hJa b c
      _ = ∑ c, ∑ a, ∑ b, covDerivFundamental J x (-J x (e a)) ![e b, e c] *
            Φp ![e a, J x (e b), e c] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
            Φp ![e a, e b, e c] :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ hJb a c
      _ = ∑ a, ∑ b, ∑ c, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
            Φp ![e a, e b, e c] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsum_all : 8 * (∑ a, ∑ b,
      ⟪gauduchonSlopeOneForm J x (e b)
          (lichnerowiczDiffOneForm J x (e b) (e a) - lichnerowiczDiffOneForm J x (e a) (e b)),
        e a⟫) =
      2 * ((∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2) -
        ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)]) := by
    simp only [Finset.mul_sum, h8, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    dsimp only at hsym1 hsym2 hexp1 hexp2 ⊢
    rw [hsym1, hsym2, hexp1, hexp2]
    have hcomb : (∑ a, ∑ b, ∑ c, covDerivFundamental J x (e a) ![e b, e c] * Φp ![e a, e b, e c]) +
        (∑ a, ∑ b, ∑ c, covDerivFundamental J x (J x (e a)) ![J x (e b), e c] *
          Φp ![e a, e b, e c]) =
        (∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] ^ 2) -
          ∑ a, ∑ b, ∑ c, Φp ![e a, e b, e c] * Φp ![e a, J x (e b), J x (e c)] := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← add_mul, covDerivFundamental_add_J_left_middle_eq hJ]
      dsimp only [Φp]; ring
    dsimp only at hcomb
    linarith
  have hnrm := alternatingFormInner_three_self_eq_sum e Φp
  have hcr := sum_dFundamentalPlus_mul_J_middle_right_eq (J := J) x
  dsimp only [e, Φp] at hsum_all hnrm hcr ⊢
  linarith

end GauduchonConnection

end AlmostHermitian
