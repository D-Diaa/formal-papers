/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.Instances.Stiefel.Homogeneous
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Canonical Riemannian Metric on Stiefel Manifolds and Small-Variance Projected Normal Asymptotics

This module constructs the canonical Riemannian metric `Manifold.stiefelCanonicalMetric` on the
real Stiefel manifold `TauCeti.stiefel E k` for any finite-dimensional real inner product space `E`
and rank `k : ℕ`, proves its left `O(E)`-equivariance and isometric identification with the round
unit sphere when `k = 1`, and defines the small-variance projected normal intrinsic scalar variance
conjecture `ProbabilityTheory.SmallVarianceForStiefelConjecture` on `St_{n,k}(ℝ)`.

## Main declarations

* `Manifold.stiefelCanonicalMetric`, `Manifold.stiefelCanonicalMetric_def`,
  `Manifold.stiefelCanonicalMetric_inner`, `Manifold.stiefelCanonicalMetric_inner_eq_trace`:
  canonical smooth Riemannian metric
  `g_c(X)(V, W) = ∑ j, ⟪dι_X V j, dι_X W j⟫ - (1 / 2) ∑ i j, ⟪X_i, dι_X V j⟫ ⟪X_i, dι_X W j⟫`
  on `TauCeti.stiefel E k`, together with skew-symmetry and matrix trace formulas.
* `Manifold.stiefelCanonicalIsometry`, `Manifold.riemannianEDist_stiefelCanonicalIsometry`,
  `Manifold.measurePreserving_stiefelCanonicalIsometry_riemannianVolume`: left `O(E)`-equivariance
  of `WithMetric (Manifold.stiefelCanonicalMetric E k)`.
* `Manifold.stiefelCanonicalOneIsometrySphere`,
  `Manifold.riemannianEDist_stiefelCanonicalOne_eq_sphere`,
  `Manifold.riemannianEDist_stiefelCanonicalOne_eq_sphereDist`: exact Riemannian isometry from
  `WithMetric (Manifold.stiefelCanonicalMetric E 1)` onto the round unit sphere `S(E)`.
* `ProbabilityTheory.stiefelToMatrix`, `ProbabilityTheory.euclToMatrix`,
  `ProbabilityTheory.stiefelPolarOfMatrix`: matrix and Frobenius identifications and polar factor
  projection onto `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) k`.
* `ProbabilityTheory.SmallVarianceForStiefelConjectureAt`,
  `ProbabilityTheory.SmallVarianceForStiefelConjecture`: canonical open-conjecture predicate for
  small-variance intrinsic scalar variance of projected normal random variables on `St_{n,k}(ℝ)`.
-/

public section

open Bundle Manifold MeasureTheory Metric Module Set Filter
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Manifold

open TauCeti

/-! ### Section 1: Canonical Riemannian Metric on `TauCeti.stiefel E k` -/

section CanonicalMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

variable (E) in
private def realInnerBilin : E →L[ℝ] E →L[ℝ] ℝ where
  toFun v := innerSL ℝ (E := E) v
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp
  cont := (innerSL ℝ (E := E)).continuous

@[simp]
private lemma realInnerBilin_apply (v w : E) : realInnerBilin E v w = inner ℝ v w :=
  rfl

private def stiefelProjCLM (k : ℕ) (j : Fin k) : (Fin k → E) →L[ℝ] E :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j

variable (E) in
private def stiefelFrobBilin (k : ℕ) : (Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ :=
  ∑ j : Fin k, (realInnerBilin E).bilinearComp (stiefelProjCLM k j) (stiefelProjCLM k j)

variable (E) in
private def stiefelPairLin (i j : Fin k) : (Fin k → E) →L[ℝ] ((Fin k → E) →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Fin k → E) E ℝ).flip (stiefelProjCLM k j)).comp
    ((realInnerBilin E).comp (stiefelProjCLM k i))

private def stiefelAmbientBilin (x : Fin k → E) :
    (Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ :=
  stiefelFrobBilin E k -
    (1 / 2 : ℝ) • ∑ i : Fin k, ∑ j : Fin k,
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (stiefelPairLin E i j x) (stiefelPairLin E i j x)

@[simp]
private lemma stiefelAmbientBilin_apply (x u w : Fin k → E) :
    stiefelAmbientBilin x u w =
      (∑ j : Fin k, inner ℝ (u j) (w j)) -
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x i) (u j) * inner ℝ (x i) (w j) := by
  simp only [stiefelAmbientBilin, stiefelFrobBilin, stiefelPairLin, stiefelProjCLM, sub_apply,
    smul_apply, sum_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, realInnerBilin_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]

private lemma contDiff_stiefelAmbientBilin :
    ContDiff ℝ ∞ (stiefelAmbientBilin (E := E) (k := k)) := by
  refine contDiff_const.sub (((contDiff_const (c := (1 / 2 : ℝ))).smul (ContDiff.sum fun i _ ↦
    ContDiff.sum fun j _ ↦ ?_)))
  rw [← contDiffOn_univ]
  exact ContDiffOn.clm_bilinearComp contDiffOn_const
    (stiefelPairLin E i j).contDiff.contDiffOn
    (stiefelPairLin E i j).contDiff.contDiffOn

private lemma sum_inner_sq_le_norm_sq_of_orthonormal {x : Fin k → E} (hx : Orthonormal ℝ x)
    (v : E) :
    ∑ i : Fin k, inner ℝ (x i) v ^ 2 ≤ ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖v - ∑ i : Fin k, inner ℝ (x i) v • x i‖ ^ 2 := sq_nonneg _
  have hsum :
      inner ℝ v (∑ i : Fin k, inner ℝ (x i) v • x i) = ∑ i : Fin k, inner ℝ (x i) v ^ 2 := by
    simp only [inner_sum, real_inner_smul_right, real_inner_comm v]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hnorm :
      ‖∑ i : Fin k, inner ℝ (x i) v • x i‖ ^ 2 = ∑ i : Fin k, inner ℝ (x i) v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    simp [real_inner_smul_right, orthonormal_iff_ite.1 hx i, sq]
  rw [norm_sub_sq_real, hsum, hnorm] at h0
  linarith

private lemma half_sum_norm_sq_le_stiefelAmbientBilin {x : Fin k → E}
    (hx : x ∈ stiefel E k) (u : Fin k → E) :
    (1 / 2 : ℝ) * ∑ j : Fin k, ‖u j‖ ^ 2 ≤ stiefelAmbientBilin x u u := by
  have hle : ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x i) (u j) * inner ℝ (x i) (u j) ≤
      ∑ j : Fin k, ‖u j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [sq] using sum_inner_sq_le_norm_sq_of_orthonormal (mem_stiefel_iff.1 hx) (u j)
  rw [stiefelAmbientBilin_apply]
  have hnorm : ∑ j : Fin k, inner ℝ (u j) (u j) = ∑ j : Fin k, ‖u j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ real_inner_self_eq_norm_sq (u j)
  linarith

omit [InnerProductSpace ℝ E] in
private lemma norm_sq_le_sum_norm_sq_pi (u : Fin k → E) :
    ‖u‖ ^ 2 ≤ ∑ j : Fin k, ‖u j‖ ^ 2 := by
  have hsqrt : ‖u‖ ≤ √(∑ j : Fin k, ‖u j‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ j))
  calc ‖u‖ ^ 2 ≤ (√(∑ j : Fin k, ‖u j‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsqrt 2
    _ = ∑ j : Fin k, ‖u j‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

variable [FiniteDimensional ℝ E]

local instance instStiefelCanonicalTangentNormable (x : stiefel E k) :
    IsNormableSpace ℝ
      (TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) :=
  instIsNormableSpaceTangentSpace
    𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x

local instance instStiefelAmbientTangentNormable (x : Fin k → E) :
    IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, Fin k → E) x) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, Fin k → E) x

variable (E k) in
/-- The canonical Riemannian metric on `TauCeti.stiefel E k`, given at `X` on tangent vectors
`V, W` with ambient differentials `dι_X V, dι_X W : Fin k → E` by
`g_c(X)(V, W) = ∑ j, ⟪dι_X V j, dι_X W j⟫ - (1 / 2) ∑ i j, ⟪X_i, dι_X V j⟫ * ⟪X_i, dι_X W j⟫`. -/
def stiefelCanonicalMetric :
    ContMDiffRiemannianMetric
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) ∞
      (Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      (fun x : stiefel E k ↦
        TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) where
  inner x :=
    let dι := mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      ((↑) : stiefel E k → Fin k → E) x
    (stiefelAmbientBilin x.1).bilinearComp dι dι
  symm x v w := by
    simp only [ContinuousLinearMap.bilinearComp_apply, stiefelAmbientBilin_apply]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  pos x v hv := by
    set dι := mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      ((↑) : stiefel E k → Fin k → E) x
    have hdv : dι v ≠ 0 :=
      (map_ne_zero_iff (dι : _ →L[ℝ] Fin k → E) (injective_mfderiv_coe_stiefel x)).2 hv
    have hpos : 0 < (1 / 2 : ℝ) * ‖dι v‖ ^ 2 := by positivity
    have hle : (1 / 2 : ℝ) * ‖dι v‖ ^ 2 ≤ stiefelAmbientBilin x.1 (dι v) (dι v) :=
      (mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq_pi (dι v)) (by positivity)).trans
        (half_sum_norm_sq_le_stiefelAmbientBilin x.2 (dι v))
    exact lt_of_lt_of_le hpos hle
  isVonNBounded x := by
    let F := Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ
    let A : F →L[ℝ] Fin k → E :=
      mvfderiv 𝓘(ℝ, F) ((↑) : stiefel E k → Fin k → E) x
    have hAinj : Function.Injective A := injective_mfderiv_coe_stiefel x
    obtain ⟨K, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hAinj)
    refine NormedSpace.isVonNBounded_of_isBounded ℝ (E := F)
      ((hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : Fin k → E)) (r := √2))).subset ?_)
    intro v hv
    have hlt1 : stiefelAmbientBilin x.1 (A v) (A v) < 1 := hv
    have hle := (mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq_pi (A v)) (by positivity)).trans
      (half_sum_norm_sq_le_stiefelAmbientBilin x.2 (A v))
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    change ‖A v‖ < √2
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  contMDiff x := by
    let b (y : Fin k → E) :
        TangentSpace 𝓘(ℝ, Fin k → E) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin k → E) y →L[ℝ] ℝ :=
      stiefelAmbientBilin y
    have hb : ∀ y₀ : Fin k → E,
        ContMDiffAt 𝓘(ℝ, Fin k → E)
          (𝓘(ℝ, Fin k → E).prod 𝓘(ℝ, (Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ)) ∞
          (fun y : Fin k → E ↦
            TotalSpace.mk' ((Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ)
              (E := fun z : Fin k → E ↦
                TangentSpace 𝓘(ℝ, Fin k → E) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin k → E) z →L[ℝ] ℝ)
              y (b y)) y₀ := by
      intro y₀
      rw [contMDiffAt_section_iff]
      have htriv :
          (fun y : Fin k → E ↦
            (trivializationAt ((Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ)
              (fun z : Fin k → E ↦
                TangentSpace 𝓘(ℝ, Fin k → E) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin k → E) z →L[ℝ] ℝ)
              y₀ (TotalSpace.mk' ((Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ) y (b y))).2) =
            stiefelAmbientBilin := by
        funext y
        ext u w
        rw [Bundle.trivializationAt_bilinearForm_apply (mem_univ y)]
        have htcc : tangentCoordChange 𝓘(ℝ, Fin k → E) y₀ y y =
            ContinuousLinearMap.id ℝ (Fin k → E) := by
          rw [tangentCoordChange_def]
          simp
        rw [htcc]
        rfl
      rw [htriv]
      exact contDiff_stiefelAmbientBilin.contMDiff.contMDiffAt
    have hpull := Bundle.contMDiffAt_bilinearForm_pullback (hb x.1)
      ((contMDiff_coe_stiefel E k).contMDiffAt)
    refine hpull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    refine congrArg
      (TotalSpace.mk'
        (E := fun z : stiefel E k ↦
          TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) z →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) z →L[ℝ] ℝ)
        ((Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) →L[ℝ]
          (Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) →L[ℝ] ℝ) y) ?_
    ext u w
    rfl

/-- Definitional inner product formula for `Manifold.stiefelCanonicalMetric`. -/
theorem stiefelCanonicalMetric_def (x : stiefel E k)
    (v w : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) :
    (stiefelCanonicalMetric E k).inner x v w =
      (∑ j : Fin k,
          inner ℝ
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x v j)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x w j)) -
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
          inner ℝ (x.1 i)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x v j) *
          inner ℝ (x.1 i)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x w j) := by
  exact stiefelAmbientBilin_apply x.1 _ _

/-- On `WithMetric (Manifold.stiefelCanonicalMetric E k)`, the Riemannian inner product of two
tangent vectors evaluates by the canonical metric formula in ambient frame coordinates. -/
theorem stiefelCanonicalMetric_inner (x : WithMetric (stiefelCanonicalMetric E k))
    (v w : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) :
    inner ℝ v w =
      (∑ j : Fin k,
          inner ℝ
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x.ofWithMetric v j)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x.ofWithMetric w j)) -
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
          inner ℝ (x.ofWithMetric.1 i)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x.ofWithMetric v j) *
          inner ℝ (x.ofWithMetric.1 i)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x.ofWithMetric w j) := by
  rw [WithMetric.inner_def, stiefelCanonicalMetric_def,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]

/-- Coercivity lower bound for the canonical Stiefel metric:
`(1 / 2) * ∑ j, ‖dι_X V j‖² ≤ g_c(X)(V, V)`. -/
theorem half_sum_norm_sq_le_stiefelCanonicalMetric (x : stiefel E k)
    (v : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) :
    (1 / 2 : ℝ) * ∑ j : Fin k,
        ‖mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) x v j‖ ^ 2 ≤
      (stiefelCanonicalMetric E k).inner x v v := by
  rw [stiefelCanonicalMetric_def, ← stiefelAmbientBilin_apply]
  exact half_sum_norm_sq_le_stiefelAmbientBilin x.2 _

/-- Frobenius upper bound for the canonical Stiefel metric:
`g_c(X)(V, V) ≤ ∑ j, ‖dι_X V j‖²`. -/
theorem stiefelCanonicalMetric_le_sum_norm_sq (x : stiefel E k)
    (v : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) :
    (stiefelCanonicalMetric E k).inner x v v ≤
      ∑ j : Fin k,
        ‖mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) x v j‖ ^ 2 := by
  rw [stiefelCanonicalMetric_def]
  have hsum :
      ∑ j : Fin k,
          inner ℝ
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x v j)
            (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
              ((↑) : stiefel E k → Fin k → E) x v j) =
        ∑ j : Fin k,
          ‖mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
            ((↑) : stiefel E k → Fin k → E) x v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ real_inner_self_eq_norm_sq _
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      inner ℝ (x.1 i)
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) x v j) *
      inner ℝ (x.1 i)
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) x v j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith

/-- Skew-symmetry of tangent vectors to `TauCeti.stiefel E k`:
`⟪X_i, dι_X V j⟫ + ⟪dι_X V i, X_j⟫ = 0`. -/
theorem inner_coe_mvfderiv_stiefel_add_symm (x : stiefel E k)
    (v : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) (i j : Fin k) :
    inner ℝ (x.1 i)
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) x v j) +
      inner ℝ
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) x v i)
        (x.1 j) = 0 := by
  have h := congrFun (gramSym2Deriv_mfderiv_coe_stiefel x v) s(i, j)
  change gramSym2Deriv E k x.1
    (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      ((↑) : stiefel E k → Fin k → E) x v) s(i, j) = 0 at h
  rw [gramSym2Deriv_apply_mk] at h
  exact h

/-- Matrix representation of an ambient `k`-frame in `EuclideanSpace ℝ (Fin n)` as an `n × k`
matrix whose columns are the frame vectors. -/
def frameToMatrix {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ (u j).ofLp r

@[simp]
theorem frameToMatrix_apply {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (r : Fin n) (j : Fin k) : frameToMatrix u r j = (u j).ofLp r := by
  rfl

/-- Matrix trace formula for `Manifold.stiefelCanonicalMetric` on `EuclideanSpace ℝ (Fin n)`:
`g_c(X)(V, W) = tr(Vᵀ * (1 - (1 / 2) • (X * Xᵀ)) * W)`. -/
theorem stiefelCanonicalMetric_inner_eq_trace {n k : ℕ}
    (x : stiefel (EuclideanSpace ℝ (Fin n)) k)
    (v w : TangentSpace
      𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ) x) :
    (stiefelCanonicalMetric (EuclideanSpace ℝ (Fin n)) k).inner x v w =
      let X := frameToMatrix x.1
      let V := frameToMatrix (mvfderiv
        𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
        ((↑) : stiefel (EuclideanSpace ℝ (Fin n)) k → Fin k → EuclideanSpace ℝ (Fin n)) x v)
      let W := frameToMatrix (mvfderiv
        𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
        ((↑) : stiefel (EuclideanSpace ℝ (Fin n)) k → Fin k → EuclideanSpace ℝ (Fin n)) x w)
      (Vᵀ * (1 - (1 / 2 : ℝ) • (X * Xᵀ)) * W).trace := by
  dsimp only
  set dιv := mvfderiv
    𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
    ((↑) : stiefel (EuclideanSpace ℝ (Fin n)) k → Fin k → EuclideanSpace ℝ (Fin n)) x v
  set dιw := mvfderiv
    𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
    ((↑) : stiefel (EuclideanSpace ℝ (Fin n)) k → Fin k → EuclideanSpace ℝ (Fin n)) x w
  set X := frameToMatrix x.1
  set V := frameToMatrix dιv
  set W := frameToMatrix dιw
  rw [stiefelCanonicalMetric_def]
  have h1 : (Vᵀ * W).trace = ∑ j : Fin k, inner ℝ (dιv j) (dιw j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      V, W, frameToMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have h2 : (Vᵀ * (X * Xᵀ) * W).trace =
      ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x.1 i) (dιv j) * inner ℝ (x.1 i) (dιw j) := by
    have hmul : Vᵀ * (X * Xᵀ) * W = (Vᵀ * X) * (Xᵀ * W) := by
      simp only [Matrix.mul_assoc]
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      X, V, W, frameToMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hdecomp : Vᵀ * (1 - (1 / 2 : ℝ) • (X * Xᵀ)) * W =
      Vᵀ * W - (1 / 2 : ℝ) • (Vᵀ * (X * Xᵀ) * W) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hdecomp, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h1, h2]

end CanonicalMetric

/-! ### Section 2: Left Orthogonal Equivariance -/

section Equivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ}

/-- Smoothness of the left action of a linear isometry `L : E ≃ₗᵢ[ℝ] E` on `TauCeti.stiefel E k`. -/
theorem contMDiff_stiefel_smul (L : E ≃ₗᵢ[ℝ] E) {r : ℕ∞ω} :
    ContMDiff
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) r
      (fun x : stiefel E k ↦ L • x) := by
  let Lpi : (Fin k → E) →L[ℝ] (Fin k → E) :=
    ContinuousLinearMap.pi fun i ↦
      (L : E →L[ℝ] E).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) i)
  have hcomp : ContMDiff
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) 𝓘(ℝ, Fin k → E) r
      (fun x : stiefel E k ↦ Lpi x.1) :=
    Lpi.contDiff.comp_contMDiff (contMDiff_coe_stiefel E k)
  exact (hcomp.codRestrict_stiefel fun x ↦ (L • x).2).congr fun x ↦ Subtype.ext rfl

private lemma mvfderiv_coe_stiefel_smul (L : E ≃ₗᵢ[ℝ] E) (x : stiefel E k)
    (v : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) (j : Fin k) :
    mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        ((↑) : stiefel E k → Fin k → E) (L • x)
        (mfderiv
          𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          (fun y : stiefel E k ↦ L • y) x v) j =
      L (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        ((↑) : stiefel E k → Fin k → E) x v j) := by
  let Lpi : (Fin k → E) →L[ℝ] (Fin k → E) :=
    ContinuousLinearMap.pi fun i ↦
      (L : E →L[ℝ] E).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) i)
  have hcomp : ((↑) : stiefel E k → Fin k → E) ∘ (fun y : stiefel E k ↦ L • y) =
      Lpi ∘ ((↑) : stiefel E k → Fin k → E) :=
    funext fun _ ↦ rfl
  have h1 := mvfderiv_comp_apply x
    ((contMDiff_coe_stiefel E k (r := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_stiefel_smul (k := k) L (r := 1)).mdifferentiableAt one_ne_zero) v
  rw [hcomp, mvfderiv_comp_apply x
    (Lpi.contDiff.contMDiff.mdifferentiableAt one_ne_zero)
    ((contMDiff_coe_stiefel E k (r := 1)).mdifferentiableAt one_ne_zero) v,
    mvfderiv_eq_fderiv, Lpi.fderiv] at h1
  have h2 := congrFun h1 j
  simpa [Lpi, mvfderiv] using h2.symm

private lemma mfderiv_toWithMetric_stiefel_smul (L : E ≃ₗᵢ[ℝ] E)
    (x : WithMetric (stiefelCanonicalMetric E k))
    (u : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (fun y : WithMetric (stiefelCanonicalMetric E k) ↦
          WithMetric.toWithMetric (stiefelCanonicalMetric E k) (L • y.ofWithMetric))
        x u =
      mfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (fun y : stiefel E k ↦ L • y) x.ofWithMetric u := by
  let I := 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
  have hd_of : MDifferentiableAt I I
      (WithMetric.ofWithMetric (g := stiefelCanonicalMetric E k)) x :=
    (WithMetric.contMDiff_ofWithMetric (g := stiefelCanonicalMetric E k)
      (k := 1)).mdifferentiableAt one_ne_zero
  have hd_smul : MDifferentiableAt I I (fun y : stiefel E k ↦ L • y) x.ofWithMetric :=
    (contMDiff_stiefel_smul (k := k) L (r := 1)).mdifferentiableAt one_ne_zero
  have hd_to : MDifferentiableAt I I
      (WithMetric.toWithMetric (stiefelCanonicalMetric E k)) (L • x.ofWithMetric) :=
    (WithMetric.contMDiff_toWithMetric (g := stiefelCanonicalMetric E k)
      (k := 1)).mdifferentiableAt one_ne_zero
  rw [show (fun y : WithMetric (stiefelCanonicalMetric E k) ↦
      WithMetric.toWithMetric (stiefelCanonicalMetric E k) (L • y.ofWithMetric)) =
      (WithMetric.toWithMetric (stiefelCanonicalMetric E k)) ∘
        ((fun y : stiefel E k ↦ L • y) ∘ WithMetric.ofWithMetric) from rfl,
    mfderiv_comp x hd_to (hd_smul.comp x hd_of), ContinuousLinearMap.comp_apply,
    mfderiv_comp x hd_smul hd_of, ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_apply]
  rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply]

variable (E k) in
/-- Left `O(E)`-action on `WithMetric (Manifold.stiefelCanonicalMetric E k)` as a smooth
Riemannian isometry. -/
def stiefelCanonicalIsometry (L : E ≃ₗᵢ[ℝ] E) :
    RiemannianIsometry
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      (WithMetric (stiefelCanonicalMetric E k))
      (WithMetric (stiefelCanonicalMetric E k)) :=
  { toDiffeomorph :=
      { toFun := fun x ↦ WithMetric.toWithMetric _ (L • x.ofWithMetric)
        invFun := fun x ↦ WithMetric.toWithMetric _ (L.symm • x.ofWithMetric)
        left_inv := fun x ↦ by
          apply WithMetric.ofWithMetric_injective
          rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric]
          ext1
          funext j
          simp [smul_smul]
        right_inv := fun x ↦ by
          apply WithMetric.ofWithMetric_injective
          rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric]
          ext1
          funext j
          simp [smul_smul]
        contMDiff_toFun :=
          WithMetric.contMDiff_toWithMetric.comp
            ((contMDiff_stiefel_smul L).comp WithMetric.contMDiff_ofWithMetric)
        contMDiff_invFun :=
          WithMetric.contMDiff_toWithMetric.comp
            ((contMDiff_stiefel_smul L.symm).comp WithMetric.contMDiff_ofWithMetric) }
    inner_mfderiv' := fun x v w ↦ by
      let y := WithMetric.toWithMetric (stiefelCanonicalMetric E k) (L • x.ofWithMetric)
      change inner ℝ
        (mfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          (fun z : WithMetric (stiefelCanonicalMetric E k) ↦
            WithMetric.toWithMetric (stiefelCanonicalMetric E k) (L • z.ofWithMetric)) x v)
        (mfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          (fun z : WithMetric (stiefelCanonicalMetric E k) ↦
            WithMetric.toWithMetric (stiefelCanonicalMetric E k) (L • z.ofWithMetric)) x w) =
        inner ℝ v w
      rw [stiefelCanonicalMetric_inner y _ _, stiefelCanonicalMetric_inner x v w,
        mfderiv_toWithMetric_stiefel_smul L x v, mfderiv_toWithMetric_stiefel_smul L x w]
      have hof : y.ofWithMetric = L • x.ofWithMetric := rfl
      rw [hof]
      have hv (j : Fin k) := mvfderiv_coe_stiefel_smul (k := k) L x.ofWithMetric v j
      have hw (j : Fin k) := mvfderiv_coe_stiefel_smul (k := k) L x.ofWithMetric w j
      simp only [hv, hw, stiefel.coe_smul, Function.comp_apply, L.inner_map_map] }

@[simp]
theorem stiefelCanonicalIsometry_apply (L : E ≃ₗᵢ[ℝ] E)
    (x : WithMetric (stiefelCanonicalMetric E k)) :
    stiefelCanonicalIsometry E k L x =
      WithMetric.toWithMetric (stiefelCanonicalMetric E k) (L • x.ofWithMetric) := by
  rfl

@[simp]
theorem stiefelCanonicalIsometry_symm (L : E ≃ₗᵢ[ℝ] E) :
    (stiefelCanonicalIsometry E k L).symm = stiefelCanonicalIsometry E k L.symm := by
  refine RiemannianIsometry.ext fun x ↦ (stiefelCanonicalIsometry E k L).injective ?_
  change stiefelCanonicalIsometry E k L ((stiefelCanonicalIsometry E k L).symm x) =
    stiefelCanonicalIsometry E k L (stiefelCanonicalIsometry E k L.symm x)
  rw [RiemannianIsometry.apply_symm_apply, stiefelCanonicalIsometry_apply,
    stiefelCanonicalIsometry_apply, WithMetric.ofWithMetric_toWithMetric]
  apply WithMetric.ofWithMetric_injective
  rw [WithMetric.ofWithMetric_toWithMetric]
  ext1
  funext j
  simp [smul_smul]

/-- Left orthogonal action preserves the canonical Riemannian extended distance on `St_k(E)`. -/
theorem riemannianEDist_stiefelCanonicalIsometry (L : E ≃ₗᵢ[ℝ] E)
    (x y : WithMetric (stiefelCanonicalMetric E k)) :
    Manifold.riemannianEDist 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (stiefelCanonicalIsometry E k L x) (stiefelCanonicalIsometry E k L y) =
      Manifold.riemannianEDist 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) x y :=
  (stiefelCanonicalIsometry E k L).riemannianEDist_eq x y

/-- Left orthogonal action preserves the canonical Riemannian volume measure on `St_k(E)`. -/
theorem measurePreserving_stiefelCanonicalIsometry_riemannianVolume (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (stiefelCanonicalIsometry E k L)
      (riemannianVolume 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (WithMetric (stiefelCanonicalMetric E k)))
      (riemannianVolume 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (WithMetric (stiefelCanonicalMetric E k))) :=
  (stiefelCanonicalIsometry E k L).measurePreserving_riemannianVolume

end Equivariance

/-! ### Section 3: Exact Isometry for `k = 1` onto the Round Unit Sphere -/

section RankOneSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- When `k = 1`, every tangent vector to `TauCeti.stiefel E 1` at `X` is orthogonal to `X_0`. -/
theorem inner_coe_mvfderiv_stiefel_one_eq_zero (x : stiefel E 1)
    (v : TangentSpace 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) x) :
    inner ℝ (x.1 0)
      (mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
        ((↑) : stiefel E 1 → Fin 1 → E) x v 0) = 0 := by
  have h := inner_coe_mvfderiv_stiefel_add_symm x v 0 0
  have hswap :
      inner ℝ
          (mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
            ((↑) : stiefel E 1 → Fin 1 → E) x v 0)
          (x.1 0) =
        inner ℝ (x.1 0)
          (mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
            ((↑) : stiefel E 1 → Fin 1 → E) x v 0) :=
    real_inner_comm _ _
  linarith

private lemma stiefelCanonicalMetric_one_inner (x : stiefel E 1)
    (v w : TangentSpace 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) x) :
    (stiefelCanonicalMetric E 1).inner x v w =
      inner ℝ
        (mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
          ((↑) : stiefel E 1 → Fin 1 → E) x v 0)
        (mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
          ((↑) : stiefel E 1 → Fin 1 → E) x w 0) := by
  rw [stiefelCanonicalMetric_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    inner_coe_mvfderiv_stiefel_one_eq_zero, mul_zero, sub_zero]

omit [FiniteDimensional ℝ E] in
private lemma const_mem_stiefel_one (y : Metric.sphere (0 : E) 1) :
    (fun _ : Fin 1 ↦ (y : E)) ∈ stiefel E 1 := by
  rw [mem_stiefel_iff, orthonormal_iff_ite]
  intro i j
  rw [Subsingleton.elim i j]
  simp [norm_eq_of_mem_sphere y]

private def stiefelCanonicalOneDiffeomorphSphere {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    Diffeomorph 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) (𝓡 n)
      (WithMetric (stiefelCanonicalMetric E 1)) (Metric.sphere (0 : E) 1) ∞ where
  toFun x := stiefelProj E 1 0 x.ofWithMetric
  invFun y := WithMetric.toWithMetric _ ⟨fun _ ↦ (y : E), const_mem_stiefel_one y⟩
  left_inv x := by
    apply WithMetric.ofWithMetric_injective
    rw [WithMetric.ofWithMetric_toWithMetric]
    ext1
    funext i
    rw [Subsingleton.elim i 0]
    exact coe_stiefelProj 0 x.ofWithMetric
  right_inv y := by
    apply Subtype.ext
    rw [coe_stiefelProj]
  contMDiff_toFun := (contMDiff_stiefelProj E 1 0).comp WithMetric.contMDiff_ofWithMetric
  contMDiff_invFun := by
    have hpi : ContMDiff (𝓡 n) 𝓘(ℝ, Fin 1 → E) ∞
        (fun y : Metric.sphere (0 : E) 1 ↦ fun _ : Fin 1 ↦ (y : E)) :=
      (contDiff_pi.2 fun _ ↦ contDiff_id).contMDiff.comp contMDiff_coe_sphere
    exact WithMetric.contMDiff_toWithMetric.comp
      (hpi.codRestrict_stiefel const_mem_stiefel_one)

@[simp]
private lemma stiefelCanonicalOneDiffeomorphSphere_apply {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (x : WithMetric (stiefelCanonicalMetric E 1)) :
    stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n) x = stiefelProj E 1 0 x.ofWithMetric :=
  rfl

private lemma mvfderiv_coe_stiefelCanonicalOneDiffeomorphSphere {n : ℕ}
    [Fact (finrank ℝ E = n + 1)]
    (x : WithMetric (stiefelCanonicalMetric E 1))
    (u : TangentSpace 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) x) :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E)
        (stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n) x)
        (mfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) (𝓡 n)
          (stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n)) x u) =
      mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
        ((↑) : stiefel E 1 → Fin 1 → E) x.ofWithMetric u 0 := by
  let proj0 : (Fin 1 → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ E) 0
  have hcomp :
      ((↑) : Metric.sphere (0 : E) 1 → E) ∘
          ⇑(stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n)) =
        proj0 ∘ ((↑) : stiefel E 1 → Fin 1 → E) ∘ WithMetric.ofWithMetric :=
    funext fun z ↦ coe_stiefelProj 0 z.ofWithMetric
  have hd1 : MDifferentiableAt 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) (𝓡 n)
      (stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n)) x :=
    (stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n)).mdifferentiable (by simp) x
  have hs : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E)
      (stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n) x) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hL := mvfderiv_comp_apply x hs hd1 u
  have hst : MDifferentiableAt 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin 1 → E) ((↑) : stiefel E 1 → Fin 1 → E) x.ofWithMetric :=
    (contMDiff_coe_stiefel E 1 (r := 1)).mdifferentiableAt one_ne_zero
  have hwm : MDifferentiableAt 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) WithMetric.ofWithMetric x :=
    (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiableAt one_ne_zero
  have hR := mvfderiv_comp_apply x (proj0.contDiff.contMDiff.mdifferentiableAt one_ne_zero)
    (hst.comp x hwm) u
  have hR2 := WithMetric.mvfderiv_comp_ofWithMetric_apply
    ((↑) : stiefel E 1 → Fin 1 → E) x u
  rw [WithMetric.mfderiv_ofWithMetric_apply] at hR2
  rw [← hcomp] at hR
  have hR' := hL.symm.trans hR
  rw [mvfderiv_eq_fderiv, proj0.fderiv] at hR'
  rw [hR', ContinuousLinearMap.comp_apply]
  change proj0 (mvfderiv 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ)
    (((↑) : stiefel E 1 → Fin 1 → E) ∘ WithMetric.ofWithMetric) x u) = _
  rw [hR2]
  rfl

variable (E) in
/-- For `dim E = n + 1`, the canonical Riemannian metric on `TauCeti.stiefel E 1` makes the
projection `X ↦ X_0` a smooth Riemannian isometry onto the round unit sphere `S(E)`. -/
def stiefelCanonicalOneIsometrySphere {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    RiemannianIsometry
      𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) (𝓡 n)
      (WithMetric (stiefelCanonicalMetric E 1)) (Metric.sphere (0 : E) 1) where
  toDiffeomorph := stiefelCanonicalOneDiffeomorphSphere (E := E) (n := n)
  inner_mfderiv' x v w := by
    rw [inner_tangentSpace_sphere, mvfderiv_coe_stiefelCanonicalOneDiffeomorphSphere x v,
      mvfderiv_coe_stiefelCanonicalOneDiffeomorphSphere x w, WithMetric.inner_def,
      stiefelCanonicalMetric_one_inner, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]

@[simp]
theorem stiefelCanonicalOneIsometrySphere_apply {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (x : WithMetric (stiefelCanonicalMetric E 1)) :
    stiefelCanonicalOneIsometrySphere E (n := n) x = stiefelProj E 1 0 x.ofWithMetric := by
  rfl

/-- On `WithMetric (Manifold.stiefelCanonicalMetric E 1)`, Riemannian distance agrees with the
round sphere distance under `X ↦ X_0`. -/
theorem riemannianEDist_stiefelCanonicalOne_eq_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (x y : WithMetric (stiefelCanonicalMetric E 1)) :
    Manifold.riemannianEDist 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) x y =
      Manifold.riemannianEDist (𝓡 n) (stiefelProj E 1 0 x.ofWithMetric)
        (stiefelProj E 1 0 y.ofWithMetric) := by
  simpa only [stiefelCanonicalOneIsometrySphere_apply] using
    ((stiefelCanonicalOneIsometrySphere E (n := n)).riemannianEDist_eq x y).symm

/-- On `WithMetric (Manifold.stiefelCanonicalMetric E 1)` with `dim E = n + 1 ≥ 2`, Riemannian
distance equals `ENNReal.ofReal (arccos ⟪x_0, y_0⟫) = ENNReal.ofReal (sphereDist x_0 y_0)`. -/
theorem riemannianEDist_stiefelCanonicalOne_eq_sphereDist {n : ℕ} (hn : 1 ≤ n)
    [Fact (finrank ℝ E = n + 1)] (x y : WithMetric (stiefelCanonicalMetric E 1)) :
    Manifold.riemannianEDist 𝓘(ℝ, Fin (1 * finrank ℝ E - (1 + 1).choose 2) → ℝ) x y =
      ENNReal.ofReal (sphereDist (stiefelProj E 1 0 x.ofWithMetric)
        (stiefelProj E 1 0 y.ofWithMetric)) := by
  rw [riemannianEDist_stiefelCanonicalOne_eq_sphere (n := n)]
  let L0 : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let L1 : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Fact.out (p := finrank ℝ E = n + 1)))
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := L0.trans L1
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    finrank_euclideanSpace_fin_succ_fact n
  let Φ := L.unitSphereRiemannianIsometry (n := n) (k := n)
  rw [← Φ.riemannianEDist_eq, Manifold.riemannianEDist_sphere_eq_arccos hn,
    LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply,
    LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply, L.inner_map_map, sphereDist_def]

end RankOneSphere

end Manifold

/-! ### Section 4: Small-Variance Conjecture for Projected Normal on Stiefel Manifolds -/

namespace ProbabilityTheory

open Manifold TauCeti

section StiefelPolarBridge

open scoped Matrix.Norms.Frobenius

/-- Convert a Stiefel `k`-frame in `EuclideanSpace ℝ (Fin n)` to an `n × k` real matrix whose
columns are the frame vectors. -/
def stiefelToMatrix {n k : ℕ} (x : stiefel (EuclideanSpace ℝ (Fin n)) k) :
    Matrix (Fin n) (Fin k) ℝ :=
  frameToMatrix x.1

@[simp]
theorem stiefelToMatrix_apply {n k : ℕ} (x : stiefel (EuclideanSpace ℝ (Fin n)) k)
    (i : Fin n) (j : Fin k) : stiefelToMatrix x i j = (x.1 j).ofLp i := by
  rfl

/-- Every `stiefelToMatrix x` belongs to `Matrix.stiefelMatrixSet (Fin n) (Fin k)`. -/
theorem stiefelToMatrix_mem_stiefelMatrixSet {n k : ℕ}
    (x : stiefel (EuclideanSpace ℝ (Fin n)) k) :
    stiefelToMatrix x ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j
  have hx := orthonormal_iff_ite.1 (mem_stiefel_iff.1 x.2) i j
  simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using hx

/-- Convert a matrix `A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)` to `TauCeti.stiefel`. -/
def matrixToStiefel {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    stiefel (EuclideanSpace ℝ (Fin n)) k :=
  ⟨fun j ↦ WithLp.toLp 2 (A.col j), mem_stiefel_iff.2 <| orthonormal_iff_ite.2 fun i j ↦ by
    have h := congr_fun (congr_fun
      (Matrix.isOrthonormalCols_iff.1 (Matrix.mem_stiefelMatrixSet_iff.1 hA)) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using h⟩

@[simp]
theorem stiefelToMatrix_matrixToStiefel {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    stiefelToMatrix (matrixToStiefel hA) = A := by
  ext i j
  rfl

@[simp]
theorem matrixToStiefel_stiefelToMatrix {n k : ℕ}
    (x : stiefel (EuclideanSpace ℝ (Fin n)) k) :
    matrixToStiefel (stiefelToMatrix_mem_stiefelMatrixSet x) = x := by
  ext1
  funext j
  ext i
  rfl

/-- Frobenius linear isometry between `EuclideanSpace ℝ (Fin n × Fin k)` and
`Matrix (Fin n) (Fin k) ℝ`. -/
def euclToMatrix (n k : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin k) ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin k) ℝ where
  toFun v := Matrix.of fun i j ↦ v (i, j)
  invFun A := (EuclideanSpace.equiv (Fin n × Fin k) ℝ).symm fun p ↦ A p.1 p.2
  left_inv _ := by ext ⟨i, j⟩; rfl
  right_inv _ := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  norm_map' v := by
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow,
      ← Fintype.sum_prod_type']
    simp

@[simp]
theorem euclToMatrix_apply {n k : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin k))
    (i : Fin n) (j : Fin k) : euclToMatrix n k v i j = v (i, j) := by
  rfl

@[simp]
theorem euclToMatrix_symm_apply {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (p : Fin n × Fin k) : (euclToMatrix n k).symm A p = A p.1 p.2 := by
  rfl

/-- Canonical polar projection from `Matrix (Fin n) (Fin k) ℝ` onto `TauCeti.stiefel`, using
`Matrix.stiefelPolarFactor` whenever it lies in `Matrix.stiefelMatrixSet (Fin n) (Fin k)` and
falling back to the reference frame `μ` on singular matrices. -/
def stiefelPolarOfMatrix {n k : ℕ} (μ : stiefel (EuclideanSpace ℝ (Fin n)) k)
    (A : Matrix (Fin n) (Fin k) ℝ) : stiefel (EuclideanSpace ℝ (Fin n)) k := by
  classical
  exact if h : Matrix.stiefelPolarFactor A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) then
    matrixToStiefel h
  else μ

theorem stiefelPolarOfMatrix_def {n k : ℕ} (μ : stiefel (EuclideanSpace ℝ (Fin n)) k)
    (A : Matrix (Fin n) (Fin k) ℝ) :
    stiefelPolarOfMatrix μ A =
      (by
        classical
        exact if h : Matrix.stiefelPolarFactor A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) then
          matrixToStiefel h
        else μ) := by
  rfl

theorem stiefelPolarOfMatrix_eq_matrixToStiefel {n k : ℕ}
    (μ : stiefel (EuclideanSpace ℝ (Fin n)) k) {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : Matrix.stiefelPolarFactor A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    stiefelPolarOfMatrix μ A = matrixToStiefel hA := by
  classical
  simp [stiefelPolarOfMatrix, hA]

end StiefelPolarBridge

section ConjectureDef

/-- **Small-variance intrinsic scalar variance conjecture on `St_{n,k}(ℝ)` at `(n, k)`**:
for every `μ ∈ St_{n,k}(ℝ)`, the normalized expected squared canonical Riemannian distance
`(1 / dim) * 𝔼[d_{g_c}(μ, pr(μ + v Z))²]` for `Z ~ N(0, I_{n×k})` equals `v² + O(v³)` as
`v → 0⁺`. -/
def SmallVarianceForStiefelConjectureAt (n k : ℕ) : Prop :=
  ∀ μ : stiefel (EuclideanSpace ℝ (Fin n)) k, ∃ C δ : ℝ, 0 < δ ∧
    ∀ v ∈ Set.Ioo (0 : ℝ) δ,
      let d : ℝ := (k * n - (k + 1).choose 2 : ℕ)
      ∃ val : ℝ,
        (∫⁻ Z : EuclideanSpace ℝ (Fin n × Fin k),
          Manifold.riemannianEDist
              𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
              (WithMetric.toWithMetric (stiefelCanonicalMetric (EuclideanSpace ℝ (Fin n)) k) μ)
              (WithMetric.toWithMetric (stiefelCanonicalMetric (EuclideanSpace ℝ (Fin n)) k)
                (stiefelPolarOfMatrix μ (stiefelToMatrix μ + v • euclToMatrix n k Z))) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin k))) = ENNReal.ofReal (d * val) ∧
        |val - v ^ 2| ≤ C * v ^ 3

theorem smallVarianceForStiefelConjectureAt_def (n k : ℕ) :
    SmallVarianceForStiefelConjectureAt n k ↔
      ∀ μ : stiefel (EuclideanSpace ℝ (Fin n)) k, ∃ C δ : ℝ, 0 < δ ∧
        ∀ v ∈ Set.Ioo (0 : ℝ) δ,
          let d : ℝ := (k * n - (k + 1).choose 2 : ℕ)
          ∃ val : ℝ,
            (∫⁻ Z : EuclideanSpace ℝ (Fin n × Fin k),
              Manifold.riemannianEDist
                  𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (k + 1).choose 2) → ℝ)
                  (WithMetric.toWithMetric
                    (stiefelCanonicalMetric (EuclideanSpace ℝ (Fin n)) k) μ)
                  (WithMetric.toWithMetric
                    (stiefelCanonicalMetric (EuclideanSpace ℝ (Fin n)) k)
                    (stiefelPolarOfMatrix μ (stiefelToMatrix μ + v • euclToMatrix n k Z))) ^ 2
                ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin k))) = ENNReal.ofReal (d * val) ∧
            |val - v ^ 2| ≤ C * v ^ 3 := by
  rfl

/-- **Small-variance intrinsic scalar variance conjecture for Stiefel manifolds**:
`SmallVarianceForStiefelConjectureAt n k` for all `1 ≤ k ≤ n`. -/
def SmallVarianceForStiefelConjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → SmallVarianceForStiefelConjectureAt n k

theorem smallVarianceForStiefelConjecture_iff :
    SmallVarianceForStiefelConjecture ↔
      ∀ n k : ℕ, 1 ≤ k → k ≤ n → SmallVarianceForStiefelConjectureAt n k := by
  rfl

end ConjectureDef

end ProbabilityTheory

end
