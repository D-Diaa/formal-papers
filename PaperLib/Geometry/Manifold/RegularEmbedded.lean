module

public import PaperLib.Analysis.Holder.EuclideanClass
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Regular Embedded Submanifolds with Positive Reach and Hölder Function Classes

This module develops an intrinsic framework for closed, connected, $C^\beta$-regular embedded
submanifolds $M \subseteq E$ of a finite-dimensional real inner product space $E$ with positive
medial reach $\tau$ and uniform local tangent-normal graph charts on balls of radius $1/(4L)$,
together with the intrinsic Hölder ball $C^\alpha(M, L_F)$ pulled back along tangent-normal charts.

## Main declarations

* `Manifold.regularChartRadius`, `Manifold.regularChartRadius_def`,
  `Manifold.regularChartRadius_pos`: canonical chart ball radius $r_L = 1/(4L)$.
* `Manifold.ambientTangentSubspace`, `Manifold.ambientTangentSubspace_def`: intrinsic tangent
  subspace $T_x M$ viewed directly as a `Submodule ℝ E`.
* `Manifold.tangentOrthProj`, `Manifold.tangentOrthProj_def`,
  `Manifold.tangentOrthProj_idempotent`, `Manifold.inner_tangentOrthProj_left`,
  `Manifold.tangentOrthProj_isSelfAdjoint`, `Manifold.norm_tangentOrthProj_apply_le`,
  `Manifold.norm_tangentOrthProj_le_one`, `Manifold.tangentOrthProj_apply_mem_tangent`,
  `Manifold.tangentOrthProj_eq_self_of_mem`, `Manifold.tangentOrthProj_eq_zero_of_mem_orthogonal`,
  `Manifold.sub_tangentOrthProj_mem_orthogonal`: orthogonal projection onto the intrinsic tangent
  subspace $T_x M$.
* `Manifold.TangentNormalChart`, `Manifold.TangentNormalChart.chartMap`,
  `Manifold.TangentNormalChart.chartMap_def`, `Manifold.TangentNormalChart.chartMap_apply`,
  `Manifold.TangentNormalChart.chartMap_zero`, `Manifold.TangentNormalChart.chartMap_mem`,
  `Manifold.TangentNormalChart.tangentOrthProj_chartMap_sub`,
  `Manifold.TangentNormalChart.chartMap_injective`,
  `Manifold.TangentNormalChart.norm_le_norm_chartMap_sub`: local $C^\beta$ tangent-normal graph
  charts over $B(0, 1/(4L)) \subseteq T_x M$.
* `Manifold.TangentNormalChart.norm_fderiv_le`,
  `Manifold.TangentNormalChart.norm_fderiv_le_quarter`,
  `Manifold.TangentNormalChart.norm_normalMap_le`,
  `Manifold.TangentNormalChart.norm_chartMap_sub_le`: uniform first-derivative, quadratic normal
  deviation, and bi-Lipschitz distortion bounds on tangent-normal charts for $\beta \ge 2$.
* `Manifold.IsRegularEmbeddedManifold`, `Manifold.isRegularEmbeddedManifold_def`,
  `Manifold.isRegularEmbeddedManifold_iff`, `Manifold.IsRegularEmbeddedManifold.finrank_tangent`:
  closed connected $d$-dimensional embedded submanifolds with medial reach at least $\tau$ and
  uniform tangent-normal charts.
* `Manifold.IsHolderOnManifold`, `Manifold.isHolderOnManifold_def`,
  `Manifold.isHolderOnManifold_iff`, `Manifold.IsHolderOnManifold.abs_apply_le`,
  `Manifold.isHolderOnManifold_const`, `Manifold.isHolderOnManifold_zero`,
  `Manifold.IsHolderOnManifold.mono_bound`, `Manifold.IsHolderOnManifold.congr`,
  `Manifold.IsHolderOnManifold.neg`, `Manifold.IsHolderOnManifold.smul`,
  `Manifold.IsHolderOnManifold.add`, `Manifold.IsHolderOnManifold.sub`: Hölder balls of functions
  on regular embedded manifolds and their pointwise and linear-algebraic API.
* `Manifold.isRegularEmbeddedManifold_unitCircle`: non-vacuity witness showing that the unit
  circle $S^1 \subseteq \mathbb{R}^2$ is a $1$-dimensional regular embedded submanifold with
  $(\beta, L, \tau) = (2, 2, 1)$.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Manifold

/-! ### 1. Canonical Chart Radius and Orthogonal Tangent Projection -/

/-- Canonical tangent-ball radius `1 / (4 * L)` for local tangent-normal charts of curvature scale
`L`. -/
def regularChartRadius (L : ℝ) : ℝ :=
  1 / (4 * L)

/-- Definitional unfolding of `Manifold.regularChartRadius`. -/
theorem regularChartRadius_def (L : ℝ) : regularChartRadius L = 1 / (4 * L) := by
  rfl

/-- For `L > 0`, the canonical tangent-ball radius `regularChartRadius L` is strictly positive. -/
theorem regularChartRadius_pos {L : ℝ} (hL : 0 < L) : 0 < regularChartRadius L := by
  rw [regularChartRadius_def]
  positivity

section AmbientTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic tangent subspace of `M ⊆ E` at `x`, viewed directly as a `Submodule ℝ E`
(identifying `TangentSpace 𝓘(ℝ, E) x` with `E`). -/
def ambientTangentSubspace (M : Set E) (x : E) : Submodule ℝ E :=
  submanifoldTangentSubspace 𝓘(ℝ, E) M x

/-- Definitional unfolding of `Manifold.ambientTangentSubspace`. -/
theorem ambientTangentSubspace_def (M : Set E) (x : E) :
    ambientTangentSubspace M x = submanifoldTangentSubspace 𝓘(ℝ, E) M x := by
  rfl

end AmbientTangent

section TangentProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection `E →L[ℝ] E` onto the intrinsic tangent subspace
`ambientTangentSubspace M x` of `M ⊆ E` at `x`. -/
def tangentOrthProj (M : Set E) (x : E) : E →L[ℝ] E :=
  (ambientTangentSubspace M x).starProjection

/-- Definitional unfolding of `Manifold.tangentOrthProj`. -/
theorem tangentOrthProj_def (M : Set E) (x : E) :
    tangentOrthProj M x = (ambientTangentSubspace M x).starProjection := by
  rfl

/-- The orthogonal tangent projection is idempotent. -/
theorem tangentOrthProj_idempotent (M : Set E) (x v : E) :
    tangentOrthProj M x (tangentOrthProj M x v) = tangentOrthProj M x v := by
  rw [tangentOrthProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (ambientTangentSubspace M x) v)

/-- The orthogonal tangent projection is symmetric with respect to the inner product. -/
theorem inner_tangentOrthProj_left (M : Set E) (x u v : E) :
    ⟪tangentOrthProj M x u, v⟫ = ⟪u, tangentOrthProj M x v⟫ := by
  rw [tangentOrthProj_def]
  exact (ambientTangentSubspace M x).starProjection_isSymmetric u v

/-- The orthogonal tangent projection is a self-adjoint bounded linear operator. -/
theorem tangentOrthProj_isSelfAdjoint (M : Set E) (x : E) :
    IsSelfAdjoint (tangentOrthProj M x) := by
  rw [tangentOrthProj_def]
  exact isSelfAdjoint_starProjection (ambientTangentSubspace M x)

/-- The operator norm of `tangentOrthProj M x` is at most `1`. -/
theorem norm_tangentOrthProj_le_one (M : Set E) (x : E) :
    ‖tangentOrthProj M x‖ ≤ 1 := by
  rw [tangentOrthProj_def]
  exact (ambientTangentSubspace M x).starProjection_norm_le

/-- Orthogonal projection onto the tangent subspace does not increase norms. -/
theorem norm_tangentOrthProj_apply_le (M : Set E) (x v : E) :
    ‖tangentOrthProj M x v‖ ≤ ‖v‖ := by
  calc ‖tangentOrthProj M x v‖
    _ ≤ ‖tangentOrthProj M x‖ * ‖v‖ := (tangentOrthProj M x).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_tangentOrthProj_le_one M x) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- Every value of `tangentOrthProj M x` lies in the intrinsic tangent subspace at `x`. -/
theorem tangentOrthProj_apply_mem_tangent (M : Set E) (x v : E) :
    tangentOrthProj M x v ∈ ambientTangentSubspace M x := by
  rw [tangentOrthProj_def]
  exact Submodule.starProjection_apply_mem (ambientTangentSubspace M x) v

/-- `tangentOrthProj M x` fixes every vector in the intrinsic tangent subspace at `x`. -/
theorem tangentOrthProj_eq_self_of_mem {M : Set E} {x v : E}
    (hv : v ∈ ambientTangentSubspace M x) :
    tangentOrthProj M x v = v := by
  rw [tangentOrthProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr hv

/-- `tangentOrthProj M x` annihilates every vector orthogonal to the tangent subspace at `x`. -/
theorem tangentOrthProj_eq_zero_of_mem_orthogonal {M : Set E} {x v : E}
    (hv : v ∈ (ambientTangentSubspace M x)ᗮ) :
    tangentOrthProj M x v = 0 := by
  rw [tangentOrthProj_def, Submodule.starProjection_apply_eq_zero_iff]
  exact hv

/-- The residual `v - tangentOrthProj M x v` lies in the normal subspace `(T_x M)ᗮ`. -/
theorem sub_tangentOrthProj_mem_orthogonal (M : Set E) (x v : E) :
    v - tangentOrthProj M x v ∈ (ambientTangentSubspace M x)ᗮ := by
  rw [tangentOrthProj_def, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.starProjection_apply_mem (ambientTangentSubspace M x)ᗮ v

end TangentProjection

/-! ### 2. Local Tangent-Normal Graph Charts -/

section TangentNormalCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A local `C^β` tangent-normal graph chart for `M ⊆ E` at `x ∈ E` over the tangent ball of
radius `regularChartRadius L = 1 / (4 * L)`, parametrizing a neighborhood of `x` in `M` by
`v ↦ x + v + normalMap v` with uniform derivative and Hölder bounds of scale `L`. -/
structure TangentNormalChart (M : Set E) (x : E) (β L : ℝ) where
  /-- Normal graph component `T_x M → (T_x M)ᗮ`. -/
  normalMap : ambientTangentSubspace M x → (ambientTangentSubspace M x)ᗮ
  /-- The normal graph vanishes at the origin of `T_x M`. -/
  map_zero : normalMap 0 = 0
  /-- The first derivative of `normalMap` vanishes at the origin of `T_x M`. -/
  fderiv_zero :
    fderivWithin ℝ normalMap (Metric.ball 0 (regularChartRadius L)) 0 = 0
  /-- `normalMap` is `C^{holderOrder β}` on the tangent ball of radius `regularChartRadius L`. -/
  contDiffOn :
    ContDiffOn ℝ (Real.holderOrder β) normalMap (Metric.ball 0 (regularChartRadius L))
  /-- All derivatives of order `2 ≤ j ≤ holderOrder β` have norm at most `L` on the chart ball. -/
  deriv_bound :
    ∀ j, 2 ≤ j → j ≤ Real.holderOrder β →
      ∀ v ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L),
        ‖iteratedFDerivWithin ℝ j normalMap
          (Metric.ball 0 (regularChartRadius L)) v‖ ≤ L
  /-- The top-order derivative is `holderFrac β`-Hölder with constant `L` on the chart ball. -/
  holder_bound :
    ∀ u ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L),
      ∀ v ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L),
        ‖iteratedFDerivWithin ℝ (Real.holderOrder β) normalMap
            (Metric.ball 0 (regularChartRadius L)) u -
          iteratedFDerivWithin ℝ (Real.holderOrder β) normalMap
            (Metric.ball 0 (regularChartRadius L)) v‖ ≤
          L * ‖u - v‖ ^ Real.holderFrac β
  /-- The graph over `Metric.ball 0 (regularChartRadius L)` lands inside `M`. -/
  image_subset :
    ∀ v ∈ Metric.ball (0 : ambientTangentSubspace M x) (regularChartRadius L),
      x + (v : E) + (normalMap v : E) ∈ M
  /-- The image of the chart ball is open in the subspace topology of `M`. -/
  isOpen_image :
    IsOpen (Subtype.val ⁻¹'
      ((fun v : ambientTangentSubspace M x ↦
          x + (v : E) + (normalMap v : E)) ''
        Metric.ball 0 (regularChartRadius L)) : Set M)

/-- The ambient parametrization `v ↦ x + v + normalMap v` associated to a tangent-normal chart. -/
def TangentNormalChart.chartMap {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (v : ambientTangentSubspace M x) : E :=
  x + (v : E) + (c.normalMap v : E)

/-- Definitional unfolding of `TangentNormalChart.chartMap`. -/
theorem TangentNormalChart.chartMap_def {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) :
    c.chartMap = fun v : ambientTangentSubspace M x ↦ x + (v : E) + (c.normalMap v : E) := by
  rfl

/-- Evaluation of `TangentNormalChart.chartMap`. -/
@[simp]
theorem TangentNormalChart.chartMap_apply {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (v : ambientTangentSubspace M x) :
    c.chartMap v = x + (v : E) + (c.normalMap v : E) := by
  rfl

/-- A tangent-normal chart maps `0 ∈ T_x M` to the basepoint `x`. -/
theorem TangentNormalChart.chartMap_zero {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) :
    c.chartMap 0 = x := by
  simp [c.map_zero]

/-- Points in the tangent chart ball map into `M`. -/
theorem TangentNormalChart.chartMap_mem {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) {v : ambientTangentSubspace M x}
    (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    c.chartMap v ∈ M :=
  c.image_subset v hv

/-- Projecting `c.chartMap v - x` orthogonally onto `T_x M` recovers `v`. -/
theorem TangentNormalChart.tangentOrthProj_chartMap_sub [FiniteDimensional ℝ E]
    {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (v : ambientTangentSubspace M x) :
    tangentOrthProj M x (c.chartMap v - x) = (v : E) := by
  have hsub : c.chartMap v - x = (v : E) + (c.normalMap v : E) := by
    rw [TangentNormalChart.chartMap_apply]
    abel
  rw [hsub, map_add, tangentOrthProj_eq_self_of_mem v.2,
    tangentOrthProj_eq_zero_of_mem_orthogonal (c.normalMap v).2, add_zero]

/-- Every tangent-normal chart map is injective on the tangent subspace `T_x M`. -/
theorem TangentNormalChart.chartMap_injective {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) :
    Function.Injective c.chartMap := by
  intro u v huv
  have h1 : x + (u : E) + (c.normalMap u : E) = x + (v : E) + (c.normalMap v : E) := by
    simpa [TangentNormalChart.chartMap_apply] using huv
  have hdiff : (u : E) - (v : E) = (c.normalMap v : E) - (c.normalMap u : E) := by
    calc (u : E) - (v : E)
      _ = (x + (u : E) + (c.normalMap u : E)) - (x + (v : E) + (c.normalMap v : E)) +
            ((c.normalMap v : E) - (c.normalMap u : E)) := by abel
      _ = (c.normalMap v : E) - (c.normalMap u : E) := by rw [h1, sub_self, zero_add]
  have hmemT : (u : E) - (v : E) ∈ ambientTangentSubspace M x :=
    Submodule.sub_mem _ u.2 v.2
  have hmemN : (u : E) - (v : E) ∈ (ambientTangentSubspace M x)ᗮ := by
    rw [hdiff]
    exact Submodule.sub_mem _ (c.normalMap v).2 (c.normalMap u).2
  have hzero : ⟪(u : E) - (v : E), (u : E) - (v : E)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmemT hmemN
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hzero))

/-- Lower distortion bound: `‖v‖ ≤ ‖c.chartMap v - x‖` for every `v ∈ T_x M`. -/
theorem TangentNormalChart.norm_le_norm_chartMap_sub {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (v : ambientTangentSubspace M x) :
    ‖v‖ ≤ ‖c.chartMap v - x‖ := by
  have hsub : c.chartMap v - x = (v : E) + (c.normalMap v : E) := by
    rw [TangentNormalChart.chartMap_apply]
    abel
  have horth : ⟪(v : E), (c.normalMap v : E)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal v.2 (c.normalMap v).2
  have hsq : ‖c.chartMap v - x‖ ^ 2 = ‖(v : E)‖ ^ 2 + ‖(c.normalMap v : E)‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, horth]
    ring
  have hle : ‖(v : E)‖ ^ 2 ≤ ‖c.chartMap v - x‖ ^ 2 := by
    linarith [sq_nonneg ‖(c.normalMap v : E)‖]
  change ‖(v : E)‖ ≤ ‖c.chartMap v - x‖
  nlinarith [norm_nonneg (v : E), norm_nonneg (c.chartMap v - x)]

/-- First-derivative bound on a tangent-normal chart: for `β ≥ 2` and `L > 0`,
`‖Df(v)‖ ≤ L * ‖v‖` throughout `Metric.ball 0 (regularChartRadius L)`. -/
theorem TangentNormalChart.norm_fderiv_le {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v‖ ≤ L * ‖v‖ := by
  let B : Set (ambientTangentSubspace M x) := Metric.ball 0 (regularChartRadius L)
  have hr_pos : 0 < regularChartRadius L := regularChartRadius_pos hL
  have h0B : (0 : ambientTangentSubspace M x) ∈ B := Metric.mem_ball_self hr_pos
  have hvB : v ∈ B := hv
  have hβ_pos : 0 < β := by linarith
  have hord_ge_one : 1 ≤ Real.holderOrder β := by
    have h2 : Real.holderOrder (2 : ℝ) = 1 := by
      simpa using Real.holderOrder_natCast 2
    exact h2 ▸ Real.holderOrder_mono hβ
  rcases hord_ge_one.eq_or_lt with hord1 | hord_gt1
  · have hord_eq : Real.holderOrder β = 1 := hord1.symm
    have hβ_eq : β = 2 := by
      have hiff := (Real.holderOrder_eq_iff hβ_pos).mp hord_eq
      push_cast at hiff
      linarith
    have hfrac : Real.holderFrac β = 1 := by
      rw [hβ_eq]
      simpa using Real.holderFrac_natCast (n := 2) (by positivity)
    have hbd := c.holder_bound v hvB 0 h0B
    rw [hord_eq, hfrac, sub_zero, Real.rpow_one] at hbd
    have hnorm_eq :
        ‖fderivWithin ℝ c.normalMap B v - fderivWithin ℝ c.normalMap B 0‖ =
          ‖iteratedFDerivWithin ℝ 1 c.normalMap B v -
            iteratedFDerivWithin ℝ 1 c.normalMap B 0‖ := by
      have hcurry : ∀ u ∈ B, fderivWithin ℝ c.normalMap B u =
          (continuousMultilinearCurryFin1 ℝ (ambientTangentSubspace M x)
            (ambientTangentSubspace M x)ᗮ)
            (iteratedFDerivWithin ℝ 1 c.normalMap B u) := by
        intro u hu
        have hu' : UniqueDiffWithinAt ℝ B u := Metric.isOpen_ball.uniqueDiffWithinAt hu
        ext w
        simp [iteratedFDerivWithin_one_apply hu']
      rw [hcurry v hvB, hcurry 0 h0B, ← map_sub]
      exact LinearIsometryEquiv.norm_map _ _
    rw [c.fderiv_zero, sub_zero] at hnorm_eq
    exact hnorm_eq.trans_le hbd
  · have hord_ge2 : 2 ≤ Real.holderOrder β := hord_gt1
    have hconv : Convex ℝ B := convex_ball 0 (regularChartRadius L)
    have hopen : IsOpen B := Metric.isOpen_ball
    have hdiff : DifferentiableOn ℝ (fderivWithin ℝ c.normalMap B) B := by
      have hcd2 : ContDiffOn ℝ 2 c.normalMap B :=
        c.contDiffOn.of_le (by exact_mod_cast hord_ge2)
      have hcd1 : ContDiffOn ℝ 1 (fderivWithin ℝ c.normalMap B) B :=
        hcd2.fderivWithin hopen.uniqueDiffOn (m := 1) (by norm_num)
      exact hcd1.differentiableOn (by simp)
    have hbound : ∀ u ∈ B, ‖fderivWithin ℝ (fderivWithin ℝ c.normalMap B) B u‖ ≤ L := by
      intro u hu
      have h2 := c.deriv_bound 2 le_rfl hord_ge2 u hu
      refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun w₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_
      rw [← iteratedFDerivWithin_two_apply' c.normalMap hopen.uniqueDiffOn hu w₁ w₂]
      calc ‖iteratedFDerivWithin ℝ 2 c.normalMap B u ![w₁, w₂]‖
        _ ≤ ‖iteratedFDerivWithin ℝ 2 c.normalMap B u‖ *
              ∏ i : Fin 2, ‖(![w₁, w₂] : Fin 2 → ambientTangentSubspace M x) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDerivWithin ℝ 2 c.normalMap B u‖ * (‖w₁‖ * ‖w₂‖) := by
          simp [Fin.prod_univ_two]
        _ ≤ L * (‖w₁‖ * ‖w₂‖) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = L * ‖w₁‖ * ‖w₂‖ := by ring
    have hmvt := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound h0B hvB
    rw [c.fderiv_zero, sub_zero, sub_zero] at hmvt
    exact hmvt

/-- Uniform quarter-Lipschitz derivative bound `‖Df(v)‖ ≤ 1 / 4` on the chart ball for `β ≥ 2`
and `L > 0`. -/
theorem TangentNormalChart.norm_fderiv_le_quarter {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    ‖fderivWithin ℝ c.normalMap (Metric.ball 0 (regularChartRadius L)) v‖ ≤ 1 / 4 := by
  have hv_lt : ‖v‖ < 1 / (4 * L) := by
    simpa [Metric.mem_ball, dist_zero_right, regularChartRadius_def] using hv
  have h1 := c.norm_fderiv_le hβ hL hv
  have h2 : L * ‖v‖ ≤ L * (1 / (4 * L)) :=
    mul_le_mul_of_nonneg_left hv_lt.le hL.le
  have h3 : L * (1 / (4 * L)) = 1 / 4 := by
    field_simp [hL.ne']
  linarith

/-- Quadratic normal deviation bound `‖c.normalMap v‖ ≤ L * ‖v‖ ^ 2` on the chart ball for `β ≥ 2`
and `L > 0`. -/
theorem TangentNormalChart.norm_normalMap_le {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    ‖c.normalMap v‖ ≤ L * ‖v‖ ^ 2 := by
  let B : Set (ambientTangentSubspace M x) := Metric.ball 0 (regularChartRadius L)
  let S : Set (ambientTangentSubspace M x) := Metric.closedBall 0 ‖v‖
  have hSB : S ⊆ B := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hv_lt : ‖v‖ < regularChartRadius L := by
      simpa [Metric.mem_ball, dist_zero_right] using hv
    exact hu.trans_lt hv_lt
  have hord_ge_one : 1 ≤ Real.holderOrder β := by
    have h2 : Real.holderOrder (2 : ℝ) = 1 := by
      simpa using Real.holderOrder_natCast 2
    exact h2 ▸ Real.holderOrder_mono hβ
  have hcd1 : ContDiffOn ℝ 1 c.normalMap B :=
    c.contDiffOn.of_le (by exact_mod_cast hord_ge_one)
  have hdiffB : DifferentiableOn ℝ c.normalMap B :=
    hcd1.differentiableOn (by simp)
  have hdiffS : ∀ u ∈ S, DifferentiableAt ℝ c.normalMap u := fun u hu ↦
    (hdiffB u (hSB hu)).differentiableAt (Metric.isOpen_ball.mem_nhds (hSB hu))
  have hbound : ∀ u ∈ S, ‖fderiv ℝ c.normalMap u‖ ≤ L * ‖v‖ := by
    intro u hu
    have huB : u ∈ B := hSB hu
    have hu_le : ‖u‖ ≤ ‖v‖ := by
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    rw [← fderivWithin_of_isOpen Metric.isOpen_ball huB]
    exact (c.norm_fderiv_le hβ hL huB).trans (mul_le_mul_of_nonneg_left hu_le hL.le)
  have h0S : (0 : ambientTangentSubspace M x) ∈ S := Metric.mem_closedBall_self (norm_nonneg v)
  have hvS : v ∈ S := by
    simp [S, Metric.mem_closedBall, dist_zero_right]
  have hmvt :=
    (convex_closedBall (0 : ambientTangentSubspace M x) ‖v‖).norm_image_sub_le_of_norm_fderiv_le
      hdiffS hbound h0S hvS
  rw [c.map_zero, sub_zero, sub_zero] at hmvt
  calc ‖c.normalMap v‖ ≤ L * ‖v‖ * ‖v‖ := hmvt
    _ = L * ‖v‖ ^ 2 := by ring

/-- Upper bi-Lipschitz distortion bound `‖c.chartMap v - x‖ ≤ (5 / 4) * ‖v‖` on the chart ball
for `β ≥ 2` and `L > 0`. -/
theorem TangentNormalChart.norm_chartMap_sub_le {M : Set E} {x : E} {β L : ℝ}
    (c : TangentNormalChart M x β L) (hβ : 2 ≤ β) (hL : 0 < L)
    {v : ambientTangentSubspace M x} (hv : v ∈ Metric.ball 0 (regularChartRadius L)) :
    ‖c.chartMap v - x‖ ≤ (5 / 4 : ℝ) * ‖v‖ := by
  have hsub : c.chartMap v - x = (v : E) + (c.normalMap v : E) := by
    rw [TangentNormalChart.chartMap_apply]
    abel
  have hv_lt : ‖v‖ < 1 / (4 * L) := by
    simpa [Metric.mem_ball, dist_zero_right, regularChartRadius_def] using hv
  have hnorm_n : ‖c.normalMap v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
    have h1 := c.norm_normalMap_le hβ hL hv
    have h2 : L * ‖v‖ ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hv_lt.le hL.le
      have hcancel : L * (1 / (4 * L)) = 1 / 4 := by field_simp [hL.ne']
      linarith
    calc ‖c.normalMap v‖ ≤ L * ‖v‖ ^ 2 := h1
      _ = (L * ‖v‖) * ‖v‖ := by ring
      _ ≤ (1 / 4 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
  rw [hsub]
  calc ‖(v : E) + (c.normalMap v : E)‖
    _ ≤ ‖(v : E)‖ + ‖(c.normalMap v : E)‖ := norm_add_le _ _
    _ = ‖v‖ + ‖c.normalMap v‖ := rfl
    _ ≤ ‖v‖ + (1 / 4 : ℝ) * ‖v‖ := by linarith
    _ = (5 / 4 : ℝ) * ‖v‖ := by ring

end TangentNormalCharts

/-! ### 3. Regular Embedded Submanifolds and Manifold Hölder Classes -/

section RegularEmbeddedManifolds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `M ⊆ E` is a `d`-dimensional `(β, L, τ)`-regular embedded submanifold if it is closed,
connected, a `d`-dimensional `C^{holderOrder β}` embedded submanifold of `E`, has extended medial
reach at least `ENNReal.ofReal τ`, and admits a `TangentNormalChart M x β L` at every `x ∈ M`. -/
def IsRegularEmbeddedManifold (d : ℕ) (β L τ : ℝ) (M : Set E) : Prop :=
  IsClosed M ∧ IsConnected M ∧
    IsEmbeddedSubmanifold 𝓘(ℝ, E) (Real.holderOrder β : ℕ∞ω) d M ∧
    ENNReal.ofReal τ ≤ Metric.medialReachEdist M ∧
    ∀ x ∈ M, Nonempty (TangentNormalChart M x β L)

/-- Definitional unfolding of `Manifold.IsRegularEmbeddedManifold`. -/
theorem isRegularEmbeddedManifold_def (d : ℕ) (β L τ : ℝ) (M : Set E) :
    IsRegularEmbeddedManifold d β L τ M =
      (IsClosed M ∧ IsConnected M ∧
        IsEmbeddedSubmanifold 𝓘(ℝ, E) (Real.holderOrder β : ℕ∞ω) d M ∧
        ENNReal.ofReal τ ≤ Metric.medialReachEdist M ∧
        ∀ x ∈ M, Nonempty (TangentNormalChart M x β L)) := by
  rfl

/-- Characterization of `Manifold.IsRegularEmbeddedManifold`. -/
@[simp]
theorem isRegularEmbeddedManifold_iff {d : ℕ} {β L τ : ℝ} {M : Set E} :
    IsRegularEmbeddedManifold d β L τ M ↔
      IsClosed M ∧ IsConnected M ∧
        IsEmbeddedSubmanifold 𝓘(ℝ, E) (Real.holderOrder β : ℕ∞ω) d M ∧
        ENNReal.ofReal τ ≤ Metric.medialReachEdist M ∧
        ∀ x ∈ M, Nonempty (TangentNormalChart M x β L) := by
  exact Iff.rfl

/-- A regular embedded submanifold is closed in `E`. -/
theorem IsRegularEmbeddedManifold.isClosed {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) : IsClosed M := by
  exact hM.1

/-- A regular embedded submanifold is connected. -/
theorem IsRegularEmbeddedManifold.isConnected {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) : IsConnected M := by
  exact hM.2.1

/-- A regular embedded submanifold is nonempty. -/
theorem IsRegularEmbeddedManifold.nonempty {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) : M.Nonempty :=
  hM.isConnected.nonempty

/-- A regular embedded submanifold is a `d`-dimensional `C^{holderOrder β}` embedded submanifold. -/
theorem IsRegularEmbeddedManifold.isEmbeddedSubmanifold {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E) (Real.holderOrder β : ℕ∞ω) d M := by
  exact hM.2.2.1

/-- A regular embedded submanifold has extended medial reach at least `ENNReal.ofReal τ`. -/
theorem IsRegularEmbeddedManifold.reach_ge {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) :
    ENNReal.ofReal τ ≤ Metric.medialReachEdist M := by
  exact hM.2.2.2.1

/-- Every point of a regular embedded submanifold admits a local tangent-normal chart. -/
theorem IsRegularEmbeddedManifold.exists_chart {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) {x : E} (hx : x ∈ M) :
    Nonempty (TangentNormalChart M x β L) := by
  exact hM.2.2.2.2 x hx

/-- For `β ≥ 2`, the intrinsic tangent subspace at any point of a `d`-dimensional regular embedded
submanifold has dimension `d`. -/
theorem IsRegularEmbeddedManifold.finrank_tangent {d : ℕ} {β L τ : ℝ} {M : Set E}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hβ : 2 ≤ β) {x : E} (hx : x ∈ M) :
    Module.finrank ℝ (ambientTangentSubspace M x) = d := by
  have hord : 1 ≤ Real.holderOrder β := by
    have h2 : Real.holderOrder (2 : ℝ) = 1 := by
      simpa using Real.holderOrder_natCast 2
    exact h2 ▸ Real.holderOrder_mono hβ
  have hr : (1 : ℕ∞ω) ≤ (Real.holderOrder β : ℕ∞ω) := by
    exact_mod_cast hord
  rw [ambientTangentSubspace_def]
  exact hM.isEmbeddedSubmanifold.finrank_submanifoldTangentSubspace hr hx

/-- A real-valued function `f : E → ℝ` lies in the manifold Hölder ball `C^α(M, L_F)` (relative to
`(β, L)`-tangent-normal charts) if its pullback `f ∘ c.chartMap` belongs to the Euclidean Hölder
ball `HolderClass.IsHolderBallOn α L_F` on `Metric.ball 0 (regularChartRadius L)` for every
`x ∈ M` and every `TangentNormalChart M x β L`. -/
def IsHolderOnManifold (α L_F β L : ℝ) (M : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ M, ∀ c : TangentNormalChart M x β L,
    HolderClass.IsHolderBallOn α L_F (Metric.ball 0 (regularChartRadius L)) (f ∘ c.chartMap)

/-- Definitional unfolding of `Manifold.IsHolderOnManifold`. -/
theorem isHolderOnManifold_def (α L_F β L : ℝ) (M : Set E) (f : E → ℝ) :
    IsHolderOnManifold α L_F β L M f =
      (∀ x ∈ M, ∀ c : TangentNormalChart M x β L,
        HolderClass.IsHolderBallOn α L_F (Metric.ball 0 (regularChartRadius L))
          (f ∘ c.chartMap)) := by
  rfl

/-- Characterization of `Manifold.IsHolderOnManifold`. -/
theorem isHolderOnManifold_iff {α L_F β L : ℝ} {M : Set E} {f : E → ℝ} :
    IsHolderOnManifold α L_F β L M f ↔
      ∀ x ∈ M, ∀ c : TangentNormalChart M x β L,
        HolderClass.IsHolderBallOn α L_F (Metric.ball 0 (regularChartRadius L))
          (f ∘ c.chartMap) := by
  exact Iff.rfl

/-- Pointwise uniform bound on a regular embedded submanifold: if `f` lies in the manifold Hölder
ball of radius `L_F` and `L > 0`, then `|f x| ≤ L_F` at every `x ∈ M`. -/
theorem IsHolderOnManifold.abs_apply_le {d : ℕ} {α L_F β L τ : ℝ} {M : Set E} {f : E → ℝ}
    (hM : IsRegularEmbeddedManifold d β L τ M) (hL : 0 < L)
    (hf : IsHolderOnManifold α L_F β L M f) {x : E} (hx : x ∈ M) :
    |f x| ≤ L_F := by
  obtain ⟨c⟩ := hM.exists_chart hx
  have hball := hf x hx c
  have h0 : (0 : ambientTangentSubspace M x) ∈ Metric.ball 0 (regularChartRadius L) :=
    Metric.mem_ball_self (regularChartRadius_pos hL)
  have hnorm := hball.norm_apply_le h0
  rw [Function.comp_apply, c.chartMap_zero, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- A constant function `fun _ ↦ a` belongs to `IsHolderOnManifold α L_F β L M` whenever
`|a| ≤ L_F`. -/
theorem isHolderOnManifold_const (α β L : ℝ) {L_F a : ℝ} (M : Set E) (ha : |a| ≤ L_F) :
    IsHolderOnManifold α L_F β L M (fun _ ↦ a) := by
  intro x _ c
  exact HolderClass.isHolderBallOn_const α _ (by simpa [Real.norm_eq_abs] using ha)

/-- The zero function belongs to `IsHolderOnManifold α L_F β L M` whenever `0 ≤ L_F`. -/
theorem isHolderOnManifold_zero (α β L : ℝ) {L_F : ℝ} (M : Set E) (hL : 0 ≤ L_F) :
    IsHolderOnManifold α L_F β L M 0 := by
  intro x _ c
  exact HolderClass.isHolderBallOn_zero α hL _

/-- Monotonicity of `IsHolderOnManifold` in the Hölder ball radius `L_F`. -/
theorem IsHolderOnManifold.mono_bound {α L_F L_F' β L : ℝ} {M : Set E} {f : E → ℝ}
    (hf : IsHolderOnManifold α L_F β L M f) (hL : L_F ≤ L_F') :
    IsHolderOnManifold α L_F' β L M f :=
  fun x hx c ↦ (hf x hx c).mono_bound hL

/-- Congruence of `IsHolderOnManifold` for functions agreeing on `M`. -/
theorem IsHolderOnManifold.congr {α L_F β L : ℝ} {M : Set E} {f g : E → ℝ}
    (hf : IsHolderOnManifold α L_F β L M f) (hfg : Set.EqOn g f M) :
    IsHolderOnManifold α L_F β L M g := by
  intro x hx c
  refine (hf x hx c).congr fun v hv ↦ ?_
  exact hfg (c.chartMap_mem hv)

/-- Negation preserves the manifold Hölder ball `IsHolderOnManifold α L_F β L M`. -/
theorem IsHolderOnManifold.neg {α L_F β L : ℝ} {M : Set E} {f : E → ℝ}
    (hf : IsHolderOnManifold α L_F β L M f) :
    IsHolderOnManifold α L_F β L M (-f) := by
  intro x hx c
  exact (hf x hx c).neg Metric.isOpen_ball.uniqueDiffOn

/-- Scalar multiplication scales the manifold Hölder ball radius by `|a|`. -/
theorem IsHolderOnManifold.smul {α L_F β L : ℝ} {M : Set E} {f : E → ℝ} (a : ℝ)
    (hf : IsHolderOnManifold α L_F β L M f) :
    IsHolderOnManifold α (|a| * L_F) β L M (a • f) := by
  intro x hx c
  exact (hf x hx c).smul Metric.isOpen_ball.uniqueDiffOn a

/-- Addition adds the manifold Hölder ball radii. -/
theorem IsHolderOnManifold.add {α L₁ L₂ β L : ℝ} {M : Set E} {f g : E → ℝ}
    (hf : IsHolderOnManifold α L₁ β L M f) (hg : IsHolderOnManifold α L₂ β L M g) :
    IsHolderOnManifold α (L₁ + L₂) β L M (f + g) := by
  intro x hx c
  exact (hf x hx c).add Metric.isOpen_ball.uniqueDiffOn (hg x hx c)

/-- Subtraction adds the manifold Hölder ball radii. -/
theorem IsHolderOnManifold.sub {α L₁ L₂ β L : ℝ} {M : Set E} {f g : E → ℝ}
    (hf : IsHolderOnManifold α L₁ β L M f) (hg : IsHolderOnManifold α L₂ β L M g) :
    IsHolderOnManifold α (L₁ + L₂) β L M (f - g) := by
  intro x hx c
  exact (hf x hx c).sub Metric.isOpen_ball.uniqueDiffOn (hg x hx c)

end RegularEmbeddedManifolds

/-! ### 4. Concrete Non-Vacuity Witness: The Unit Circle $S^1 \subseteq \mathbb{R}^2$ -/

section UnitCircle

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private abbrev unitCircle : Set Plane2 := Metric.sphere (0 : Plane2) 1

private lemma mem_unitCircle_iff {x : Plane2} : x ∈ unitCircle ↔ ‖x‖ = 1 := by
  simp [unitCircle]

private lemma mem_unitCircle_iff_norm_sq {x : Plane2} : x ∈ unitCircle ↔ ‖x‖ ^ 2 = 1 := by
  rw [mem_unitCircle_iff]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have hn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

private lemma isConnected_unitCircle : IsConnected unitCircle := by
  let γ : ℝ → Plane2 := fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hγ_cont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hrange : Set.range γ = unitCircle := by
    ext x
    rw [mem_unitCircle_iff_norm_sq]
    constructor
    · rintro ⟨θ, rfl⟩
      rw [EuclideanSpace.norm_sq_eq]
      simp [γ, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    · intro hx
      have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq] at hx
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hx
      have hne : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
        intro h0
        have hre : x 0 = 0 := congr_arg Complex.re h0
        have him : x 1 = 0 := congr_arg Complex.im h0
        rw [hre, him] at hsq
        norm_num at hsq
      have hnorm : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [← sq, hsq, Real.sqrt_one]
      refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
      ext i
      fin_cases i
      · simp [γ, Complex.cos_arg hne, hnorm]
      · simp [γ, Complex.sin_arg, hnorm]
  rw [← hrange, ← Set.image_univ]
  exact isConnected_univ.image γ hγ_cont.continuousOn

private lemma unitCircle_isEmbedded_and_tangent :
    IsEmbeddedSubmanifold 𝓘(ℝ, Plane2) (Real.holderOrder 2 : ℕ∞ω) 1 unitCircle ∧
      ∀ x ∈ unitCircle,
        ambientTangentSubspace unitCircle x =
          LinearMap.ker (innerSL ℝ x).toLinearMap := by
  let φ : Plane2 → ℝ := fun x ↦ ‖x‖ ^ 2
  have hpre : unitCircle = φ ⁻¹' {1} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_unitCircle_iff_norm_sq]
  have hord2 : Real.holderOrder (2 : ℝ) = 1 := by
    simpa using Real.holderOrder_natCast 2
  have hφ_cd : ContMDiff 𝓘(ℝ, Plane2) 𝓘(ℝ) 1 φ :=
    (contDiff_norm_sq ℝ).contMDiff.of_le le_top
  have hfderiv : ∀ x : Plane2, fderiv ℝ φ x = (2 : ℝ) • innerSL ℝ x := fun x ↦ by
    rw [fderiv_norm_sq_apply x]
    ext w
    simp [two_smul]
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, Plane2) 𝓘(ℝ) φ 1 := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    rw [TauCeti.isRegularPoint_iff]
    have hnorm1 : ‖x‖ = 1 := by
      have : x ∈ unitCircle := by simpa [hpre] using hx
      exact mem_unitCircle_iff.mp this
    rw [mfderiv_eq_fderiv, hfderiv x]
    intro r
    let t : ℝ := NormedSpace.fromTangentSpace (φ x) r
    refine ⟨(NormedSpace.fromTangentSpace x).symm ((t / 2) • x), ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    have hval : ((2 : ℝ) • innerSL ℝ x) ((t / 2) • x) = t := by
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm1, smul_eq_mul]
      ring
    rw [hval]
    exact (NormedSpace.fromTangentSpace (φ x)).symm_apply_apply r
  have hc : 𝓘(ℝ).IsInteriorPoint (1 : ℝ) := BoundarylessManifold.isInteriorPoint
  have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ Plane2 := by
    simp [Plane2]
  have hemb := isEmbeddedSubmanifold_preimage_regularValue (I := 𝓘(ℝ, Plane2)) (J := 𝓘(ℝ))
    (r := 1) le_rfl hφ_cd hc hreg hdim
  have hsubdim : Module.finrank ℝ Plane2 - Module.finrank ℝ ℝ = 1 := by
    simp [Plane2]
  rw [hsubdim, ← hpre] at hemb
  refine ⟨?_, ?_⟩
  · simpa [hord2] using hemb
  · intro x hx
    have hx' : x ∈ φ ⁻¹' {1} := by simpa [hpre] using hx
    have hker := submanifoldTangentSubspace_preimage_regularValue (I := 𝓘(ℝ, Plane2)) (J := 𝓘(ℝ))
      (r := 1) le_rfl hφ_cd hc hreg hx'
    rw [← hpre] at hker
    ext v
    rw [ambientTangentSubspace_def, hker]
    let v' : TangentSpace 𝓘(ℝ, Plane2) x := v
    change (mfderiv 𝓘(ℝ, Plane2) 𝓘(ℝ) φ x) v' = 0 ↔ innerSL ℝ x v = 0
    rw [mfderiv_eq_fderiv, hfderiv x]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff, NormedSpace.fromTangentSpace_apply]
    change (2 : ℝ) * innerSL ℝ x v = 0 ↔ innerSL ℝ x v = 0
    simp

private lemma medialAxisCore_unitCircle_subset :
    Metric.medialAxisCore unitCircle ⊆ {0} := by
  intro z hz
  rw [Set.mem_singleton_iff]
  by_contra hz0
  rw [Metric.mem_medialAxisCore_iff] at hz
  obtain ⟨p, hp, q, hq, hpq⟩ := hz
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let u₀ : Plane2 := ‖z‖⁻¹ • z
  have hu₀_mem : u₀ ∈ unitCircle := by
    rw [mem_unitCircle_iff]
    simp [u₀, norm_smul, inv_mul_cancel₀ hznorm_pos.ne']
  have huniq : ∀ u ∈ Metric.metricProjSet unitCircle z, u = u₀ := by
    intro u hu
    obtain ⟨huS, hle⟩ := Metric.mem_metricProjSet_iff_norm.mp hu
    have hu1 : ‖u‖ = 1 := mem_unitCircle_iff.mp huS
    have hle_u₀ : ‖z - u‖ ≤ ‖z - u₀‖ := hle u₀ hu₀_mem
    have hsq_le : ‖z - u‖ ^ 2 ≤ ‖z - u₀‖ ^ 2 := by
      nlinarith [norm_nonneg (z - u), norm_nonneg (z - u₀)]
    have hzu₀ : ‖z - u₀‖ ^ 2 = (‖z‖ - 1) ^ 2 := by
      rw [norm_sub_sq_real]
      have hinner : ⟪z, u₀⟫ = ‖z‖ := by
        simp only [u₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hznorm_pos.ne']
      have hu₀1 : ‖u₀‖ = 1 := mem_unitCircle_iff.mp hu₀_mem
      rw [hinner, hu₀1]
      ring
    have hzu : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫ + 1 := by
      rw [norm_sub_sq_real, hu1]
      ring
    have huu₀ : ‖z‖ * ‖u - u₀‖ ^ 2 = ‖z - u‖ ^ 2 - ‖z - u₀‖ ^ 2 := by
      rw [norm_sub_sq_real, hu1, mem_unitCircle_iff.mp hu₀_mem, hzu, hzu₀]
      have hinner : ⟪u, u₀⟫ = ‖z‖⁻¹ * ⟪z, u⟫ := by
        simp [u₀, real_inner_smul_right, real_inner_comm]
      rw [hinner]
      have hcancel : ‖z‖ * (2 * (‖z‖⁻¹ * ⟪z, u⟫)) = 2 * ⟪z, u⟫ := by
        field_simp [hznorm_pos.ne']
      linarith
    have hnonpos : ‖u - u₀‖ ^ 2 ≤ 0 := by
      nlinarith [hsq_le, huu₀, hznorm_pos]
    have hzero : ‖u - u₀‖ = 0 := by nlinarith [norm_nonneg (u - u₀), sq_nonneg ‖u - u₀‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact hpq ((huniq p hp).trans (huniq q hq).symm)

private lemma reach_unitCircle_ge_one :
    ENNReal.ofReal 1 ≤ Metric.medialReachEdist unitCircle := by
  rw [Metric.medialReachEdist_eq_biInf_edist]
  refine le_iInf₂ fun p hp ↦ le_iInf₂ fun z hz ↦ ?_
  have hz0 : z = 0 := medialAxisCore_unitCircle_subset hz
  rw [hz0, edist_dist, dist_zero_right, mem_unitCircle_iff.mp hp]

private lemma unitCircle_tangentNormalChart {x : Plane2} (hx : x ∈ unitCircle) :
    Nonempty (TangentNormalChart unitCircle x 2 2) := by
  set T : Submodule ℝ Plane2 := ambientTangentSubspace unitCircle x
  have hT_eq : T = LinearMap.ker (innerSL ℝ x).toLinearMap :=
    unitCircle_isEmbedded_and_tangent.2 x hx
  have hx1 : ‖x‖ = 1 := mem_unitCircle_iff.mp hx
  have hmemT : ∀ v : Plane2, v ∈ T ↔ ⟪x, v⟫ = 0 := by
    intro v
    rw [hT_eq]
    simp
  have hx_orth : x ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    exact (hmemT v).mp hv
  let xOrth : Tᗮ := ⟨x, hx_orth⟩
  have hxOrth_norm : ‖xOrth‖ = 1 := hx1
  let scaleX : ℝ →L[ℝ] Tᗮ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) xOrth
  let g : T → ℝ := fun v ↦ Real.sqrt (1 - ‖v‖ ^ 2) - 1
  let N : T → Tᗮ := fun v ↦ scaleX (g v)
  set B : Set T := Metric.ball 0 (regularChartRadius 2)
  have hr_eq : regularChartRadius (2 : ℝ) = 1 / 8 := by
    rw [regularChartRadius_def]
    norm_num
  have hrad_lt : ∀ v ∈ B, ‖v‖ < 1 / 8 := by
    intro v hv
    simpa [B, Metric.mem_ball, dist_zero_right, hr_eq] using hv
  have hpos_rad : ∀ v ∈ B, 0 < 1 - ‖v‖ ^ 2 := by
    intro v hv
    have hlt := hrad_lt v hv
    nlinarith only [hlt, norm_nonneg v]
  have hsqrt_ge : ∀ v ∈ B, (7 / 8 : ℝ) ≤ Real.sqrt (1 - ‖v‖ ^ 2) := by
    intro v hv
    have hlt := hrad_lt v hv
    have hsq : (7 / 8 : ℝ) ^ 2 ≤ 1 - ‖v‖ ^ 2 := by nlinarith only [hlt, norm_nonneg v]
    calc (7 / 8 : ℝ) = Real.sqrt ((7 / 8 : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
  have hg_fderiv : ∀ v ∈ B,
      HasFDerivAt g (-(Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • innerSL ℝ v) v := by
    intro v hv
    have hsq : HasFDerivAt (fun u : T ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
      refine (hasStrictFDerivAt_norm_sq v).hasFDerivAt.congr_fderiv ?_
      ext w
      simp [two_smul]
    have h1 : HasFDerivAt (fun u : T ↦ 1 - ‖u‖ ^ 2) (-((2 : ℝ) • innerSL ℝ v)) v :=
      ((hasFDerivAt_const (1 : ℝ) v).sub hsq).congr_fderiv (by simp)
    have h2 := Real.hasDerivAt_sqrt (hpos_rad v hv).ne'
    have hcomp : HasFDerivAt g
        ((1 / (2 * Real.sqrt (1 - ‖v‖ ^ 2))) • (-((2 : ℝ) • innerSL ℝ v)) - 0) v :=
      (h2.comp_hasFDerivAt v h1).sub (hasFDerivAt_const (1 : ℝ) v)
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [sub_zero, FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply,
      innerSL_apply_apply, smul_eq_mul]
    have hsq_ne : Real.sqrt (1 - ‖v‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos_rad v hv)).ne'
    field_simp [hsq_ne]
  have hN_fderiv : ∀ v ∈ B,
      HasFDerivAt N (scaleX.comp (-(Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • innerSL ℝ v)) v := by
    intro v hv
    exact scaleX.hasFDerivAt.comp v (hg_fderiv v hv)
  have hN_zero : N 0 = 0 := by
    simp [N, g, scaleX]
  have hN_fderiv_zero : fderivWithin ℝ N B 0 = 0 := by
    have h0B : (0 : T) ∈ B := Metric.mem_ball_self (by rw [hr_eq]; norm_num)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball h0B, (hN_fderiv 0 h0B).fderiv]
    ext w
    simp
  have hN_cd : ContDiffOn ℝ (Real.holderOrder 2) N B := by
    have hord2 : Real.holderOrder (2 : ℝ) = 1 := by
      simpa using Real.holderOrder_natCast 2
    rw [hord2]
    have hg_cd : ContDiffOn ℝ 1 g B := by
      intro v hv
      have hinner_cd : ContDiffAt ℝ 1 (fun u : T ↦ 1 - ‖u‖ ^ 2) v :=
        (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.of_le le_top
      exact ((hinner_cd.sqrt (hpos_rad v hv).ne').sub contDiffAt_const).contDiffWithinAt
    exact scaleX.contDiff.contDiffOn.comp hg_cd (Set.mapsTo_univ _ _)
  have hN_holder : ∀ u ∈ B, ∀ v ∈ B,
      ‖iteratedFDerivWithin ℝ (Real.holderOrder 2) N B u -
        iteratedFDerivWithin ℝ (Real.holderOrder 2) N B v‖ ≤
        (2 : ℝ) * ‖u - v‖ ^ Real.holderFrac 2 := by
    intro u hu v hv
    have hord2 : Real.holderOrder (2 : ℝ) = 1 := by
      simpa using Real.holderOrder_natCast 2
    have hfrac2 : Real.holderFrac (2 : ℝ) = 1 := by
      simpa using Real.holderFrac_natCast (n := 2) (by positivity)
    rw [hord2, hfrac2, Real.rpow_one]
    have hnorm_eq :
        ‖iteratedFDerivWithin ℝ 1 N B u - iteratedFDerivWithin ℝ 1 N B v‖ =
          ‖fderiv ℝ N u - fderiv ℝ N v‖ := by
      have hcurry : ∀ w ∈ B, fderiv ℝ N w =
          (continuousMultilinearCurryFin1 ℝ T Tᗮ) (iteratedFDerivWithin ℝ 1 N B w) := by
        intro w hw
        have hw' : UniqueDiffWithinAt ℝ B w := Metric.isOpen_ball.uniqueDiffWithinAt hw
        rw [← fderivWithin_of_isOpen Metric.isOpen_ball hw]
        ext z
        simp [B, iteratedFDerivWithin_one_apply hw']
      rw [hcurry u hu, hcurry v hv, ← map_sub]
      exact (LinearIsometryEquiv.norm_map _ _).symm
    rw [hnorm_eq, (hN_fderiv u hu).fderiv, (hN_fderiv v hv).fderiv]
    set a := Real.sqrt (1 - ‖u‖ ^ 2)
    set b := Real.sqrt (1 - ‖v‖ ^ 2)
    have ha_ge : (7 / 8 : ℝ) ≤ a := hsqrt_ge u hu
    have hb_ge : (7 / 8 : ℝ) ≤ b := hsqrt_ge v hv
    have ha_pos : 0 < a := by linarith only [ha_ge]
    have hb_pos : 0 < b := by linarith only [hb_ge]
    have hscale_norm : ∀ φ : T →L[ℝ] ℝ, ‖scaleX.comp φ‖ ≤ ‖φ‖ := by
      intro φ
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun w ↦ ?_
      have h1 : ‖scaleX (φ w)‖ = |φ w| := by
        simp [scaleX, norm_smul, hxOrth_norm, Real.norm_eq_abs]
      rw [ContinuousLinearMap.comp_apply, h1, ← Real.norm_eq_abs]
      exact φ.le_opNorm w
    have hcomp_sub :
        scaleX.comp (-(a⁻¹) • innerSL ℝ u) - scaleX.comp (-(b⁻¹) • innerSL ℝ v) =
          scaleX.comp (-(a⁻¹) • innerSL ℝ u - -(b⁻¹) • innerSL ℝ v) := by
      ext w
      simp
    rw [hcomp_sub]
    refine (hscale_norm _).trans ?_
    have hdecomp :
        -(a⁻¹) • innerSL ℝ u - -(b⁻¹) • innerSL ℝ v =
          -(a⁻¹) • innerSL ℝ (u - v) + (b⁻¹ - a⁻¹) • innerSL ℝ v := by
      ext w
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, innerSL_apply_apply, inner_sub_left, smul_eq_mul]
      ring
    rw [hdecomp]
    have h1 : ‖-(a⁻¹) • innerSL ℝ (u - v)‖ ≤ (8 / 7 : ℝ) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr ha_pos),
        innerSL_apply_norm]
      have hainv : a⁻¹ ≤ 8 / 7 := by
        rw [inv_le_comm₀ ha_pos (by norm_num)]
        linarith only [ha_ge]
      exact mul_le_mul_of_nonneg_right hainv (norm_nonneg _)
    have hinv_diff : |b⁻¹ - a⁻¹| ≤ (1 / 4 : ℝ) * ‖u - v‖ := by
      have hab_eq : b⁻¹ - a⁻¹ = (‖v‖ ^ 2 - ‖u‖ ^ 2) / (a * b * (a + b)) := by
        have ha2 : a ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt (hpos_rad u hu).le
        have hb2 : b ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (hpos_rad v hv).le
        have hab_pos : 0 < a + b := by linarith only [ha_pos, hb_pos]
        field_simp [ha_pos.ne', hb_pos.ne', hab_pos.ne']
        nlinarith only [ha2, hb2]
      rw [hab_eq, abs_div, abs_of_pos (by positivity : 0 < a * b * (a + b))]
      have hnum : |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤ (1 / 4 : ℝ) * ‖u - v‖ := by
        have hfac : ‖v‖ ^ 2 - ‖u‖ ^ 2 = (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖u‖)]
        have htri : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
          rw [norm_sub_rev u v]
          exact abs_norm_sub_norm_le v u
        have hsum : ‖v‖ + ‖u‖ ≤ 1 / 4 := by
          linarith only [hrad_lt u hu, hrad_lt v hv]
        calc |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖)
          _ ≤ ‖u - v‖ * (1 / 4 : ℝ) :=
            mul_le_mul htri hsum (by positivity) (norm_nonneg _)
          _ = (1 / 4 : ℝ) * ‖u - v‖ := by ring
      have hden : (1 : ℝ) ≤ a * b * (a + b) := by
        have h1' : (49 / 64 : ℝ) ≤ a * b := by nlinarith only [ha_ge, hb_ge]
        have h2' : (7 / 4 : ℝ) ≤ a + b := by linarith only [ha_ge, hb_ge]
        nlinarith only [h1', h2']
      exact (div_le_self (abs_nonneg _) hden).trans hnum
    have h2 : ‖(b⁻¹ - a⁻¹) • innerSL ℝ v‖ ≤ (1 / 32 : ℝ) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      have hv_le : ‖v‖ ≤ 1 / 8 := (hrad_lt v hv).le
      calc |b⁻¹ - a⁻¹| * ‖v‖
        _ ≤ ((1 / 4 : ℝ) * ‖u - v‖) * (1 / 8 : ℝ) :=
          mul_le_mul hinv_diff hv_le (norm_nonneg v) (by positivity)
        _ = (1 / 32 : ℝ) * ‖u - v‖ := by ring
    calc ‖-(a⁻¹) • innerSL ℝ (u - v) + (b⁻¹ - a⁻¹) • innerSL ℝ v‖
      _ ≤ ‖-(a⁻¹) • innerSL ℝ (u - v)‖ + ‖(b⁻¹ - a⁻¹) • innerSL ℝ v‖ := norm_add_le _ _
      _ ≤ (8 / 7 : ℝ) * ‖u - v‖ + (1 / 32 : ℝ) * ‖u - v‖ := add_le_add h1 h2
      _ ≤ 2 * ‖u - v‖ := by linarith only [norm_nonneg (u - v)]
  have hN_val : ∀ v : T, x + (v : Plane2) + (N v : Plane2) =
      (v : Plane2) + Real.sqrt (1 - ‖v‖ ^ 2) • x := by
    intro v
    have hNv : (N v : Plane2) = (Real.sqrt (1 - ‖v‖ ^ 2) - 1) • x := by
      simp [N, g, scaleX, xOrth]
    rw [hNv, sub_smul, one_smul]
    abel
  have hN_img : ∀ v ∈ B, x + (v : Plane2) + (N v : Plane2) ∈ unitCircle := by
    intro v hv
    rw [hN_val v, mem_unitCircle_iff_norm_sq, norm_add_sq_real]
    have hinner : ⟪(v : Plane2), Real.sqrt (1 - ‖v‖ ^ 2) • x⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, (hmemT v.1).mp v.2, mul_zero]
    rw [hinner, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx1, mul_one,
      Real.sq_sqrt (hpos_rad v hv).le]
    change ‖v‖ ^ 2 + 2 * 0 + (1 - ‖v‖ ^ 2) = 1
    ring
  have hN_open : IsOpen (Subtype.val ⁻¹'
      ((fun v : T ↦ x + (v : Plane2) + (N v : Plane2)) '' B) : Set unitCircle) := by
    let W : Set Plane2 := {y : Plane2 | 0 < ⟪y, x⟫ ∧ ‖tangentOrthProj unitCircle x y‖ < 1 / 8}
    have hW_open : IsOpen W := by
      have h1 : IsOpen {y : Plane2 | (0 : ℝ) < ⟪y, x⟫} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      have h2 : IsOpen {y : Plane2 | ‖tangentOrthProj unitCircle x y‖ < 1 / 8} :=
        isOpen_lt ((tangentOrthProj unitCircle x).continuous.norm) continuous_const
      exact h1.inter h2
    have hset_eq : (Subtype.val ⁻¹'
        ((fun v : T ↦ x + (v : Plane2) + (N v : Plane2)) '' B) : Set unitCircle) =
        Subtype.val ⁻¹' W := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image, W, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hN_val v]
        have hxv : ⟪(v : Plane2), x⟫ = 0 := by
          rw [real_inner_comm]
          exact (hmemT v.1).mp v.2
        have hinner : ⟪(v : Plane2) + Real.sqrt (1 - ‖v‖ ^ 2) • x, x⟫ =
            Real.sqrt (1 - ‖v‖ ^ 2) := by
          rw [inner_add_left, hxv, real_inner_smul_left, real_inner_self_eq_norm_sq, hx1]
          ring
        have hproj : tangentOrthProj unitCircle x ((v : Plane2) + Real.sqrt (1 - ‖v‖ ^ 2) • x) =
            (v : Plane2) := by
          rw [map_add, map_smul, tangentOrthProj_eq_self_of_mem v.2,
            tangentOrthProj_eq_zero_of_mem_orthogonal hx_orth, smul_zero, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hinner]
          exact Real.sqrt_pos.mpr (hpos_rad v hv)
        · rw [hproj]
          exact hrad_lt v hv
      · rintro ⟨hyx_pos, hproj_lt⟩
        let v : T := ⟨tangentOrthProj unitCircle x y,
          tangentOrthProj_apply_mem_tangent unitCircle x y⟩
        have hvB : v ∈ B := by
          rw [Metric.mem_ball, dist_zero_right, hr_eq]
          exact hproj_lt
        have hy_decomp : y = (v : Plane2) + ⟪y, x⟫ • x := by
          have hmem : y - ⟪y, x⟫ • x ∈ T := by
            rw [hmemT, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1,
              real_inner_comm]
            ring
          have hproj_eq : tangentOrthProj unitCircle x y = y - ⟪y, x⟫ • x := by
            have hy_split : y = (y - ⟪y, x⟫ • x) + ⟪y, x⟫ • x := by abel
            conv_lhs => rw [hy_split]
            rw [map_add, map_smul, tangentOrthProj_eq_self_of_mem hmem,
              tangentOrthProj_eq_zero_of_mem_orthogonal hx_orth, smul_zero, add_zero]
          change y = tangentOrthProj unitCircle x y + ⟪y, x⟫ • x
          rw [hproj_eq]
          abel
        have hinner_sq : ⟪y, x⟫ ^ 2 = 1 - ‖v‖ ^ 2 := by
          have hy1 : ‖y‖ ^ 2 = 1 := mem_unitCircle_iff_norm_sq.mp hy
          have hxv : ⟪(v : Plane2), x⟫ = 0 := by
            rw [real_inner_comm]
            exact (hmemT v.1).mp v.2
          have hnorm_sum : ‖(v : Plane2) + ⟪y, x⟫ • x‖ ^ 2 = ‖v‖ ^ 2 + ⟪y, x⟫ ^ 2 := by
            rw [norm_add_sq_real, real_inner_smul_right, hxv, norm_smul, Real.norm_eq_abs, hx1,
              mul_one, sq_abs]
            change ‖v‖ ^ 2 + 2 * (⟪y, x⟫ * 0) + ⟪y, x⟫ ^ 2 = ‖v‖ ^ 2 + ⟪y, x⟫ ^ 2
            ring
          rw [← hy_decomp, hy1] at hnorm_sum
          linarith
        have hinner_eq : ⟪y, x⟫ = Real.sqrt (1 - ‖v‖ ^ 2) := by
          rw [← hinner_sq, Real.sqrt_sq hyx_pos.le]
        refine ⟨v, hvB, ?_⟩
        rw [hN_val v, ← hinner_eq, ← hy_decomp]
    rw [hset_eq]
    exact hW_open.preimage continuous_subtype_val
  refine ⟨⟨N, hN_zero, hN_fderiv_zero, hN_cd, ?_, hN_holder, hN_img, hN_open⟩⟩
  intro j hj2 hj_le
  have hord2 : Real.holderOrder (2 : ℝ) = 1 := by
    simpa using Real.holderOrder_natCast 2
  omega

/-- Concrete non-vacuity witness: the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` is a
`1`-dimensional `(2, 2, 1)`-regular embedded submanifold. -/
theorem isRegularEmbeddedManifold_unitCircle :
    IsRegularEmbeddedManifold 1 2 2 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨Metric.isClosed_sphere, isConnected_unitCircle, unitCircle_isEmbedded_and_tangent.1,
    reach_unitCircle_ge_one, fun _ hx ↦ unitCircle_tangentNormalChart hx⟩

end UnitCircle

end Manifold
