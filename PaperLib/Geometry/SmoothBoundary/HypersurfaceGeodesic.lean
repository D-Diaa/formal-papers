module

public import PaperLib.Geometry.SmoothBoundary.MeanCurvature
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Closure
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Induced Riemannian Geometry and Geodesics on Smooth Boundary Hypersurfaces

For a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), this module equips the boundary `frontier Ω`—
packaged as the carrier `EuclideanGeometry.SmoothBoundaryHypersurface hn hΩ`—with its canonical
`(n - 1)`-dimensional smooth manifold structure and first-fundamental-form Riemannian metric
induced by the ambient Euclidean space, and proves the Gauss--Weingarten submanifold geodesic
equations under standard Lean axioms:

1. **Boundary hypersurface carrier and topology (`SmoothBoundaryHypersurface`,
   `SmoothBoundaryHypersurface.homeomorphFrontier`,
   `SmoothBoundaryHypersurface.isClosedEmbedding_val`)**: `SmoothBoundaryHypersurface hn hΩ` is a
   compact, Hausdorff, regular, `T₃`, second-countable space homeomorphic to `frontier Ω`,
   preconnected whenever `frontier Ω` is connected, and nonempty whenever `Ω` is nonempty.
2. **Smooth manifold and induced Riemannian metric (`SmoothBoundaryHypersurface.instChartedSpace`,
   `SmoothBoundaryHypersurface.instIsManifold`, `SmoothBoundaryHypersurface.isSmoothEmbedding_val`,
   `SmoothBoundaryHypersurface.riemannianMetric`,
   `SmoothBoundaryHypersurface.range_mvfderiv_val`)**:
   using a global smooth defining function for `Ω`, `SmoothBoundaryHypersurface hn hΩ` is a smooth
   boundaryless `(n - 1)`-manifold whose ambient inclusion `val` is a smooth embedding with tangent
   image equal to the orthogonal complement of `TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val`.
3. **Curve regularity, arc length, Hopf--Rinow completeness, and Gauss--Weingarten geodesic
   characterizations (`SmoothBoundaryHypersurface.contMDiffOn_iff_contDiffOn_val`,
   `SmoothBoundaryHypersurface.toReal_pathELength_eq_integral_norm_derivWithin`,
   `SmoothBoundaryHypersurface.isGeodesicallyCompleteAt`,
   `SmoothBoundaryHypersurface.exists_minimizing_geodesic_of_isConnected_frontier`,
   `SmoothBoundaryHypersurface.isGeodesicCurveOn_Icc_iff`,
   `SmoothBoundaryHypersurface.derivWithin_derivWithin_eq_neg_inner_shapeOperator_smul_normal`)**:
   a curve `γ` on `[a, b]` (`a < b`) is an intrinsic geodesic if and only if its ambient composite
   `val ∘ γ` is `C²` on `[a, b]` and has vanishing tangential second derivative, equivalently
   satisfies `(val ∘ γ)'' = -⟪S((val ∘ γ)'), (val ∘ γ)'⟫ • N` via the outward shape operator.
4. **Sharpness witnesses on the unit sphere (`SmoothBoundaryHypersurface.unitBallEquatorialArc`,
   `SmoothBoundaryHypersurface.isGeodesicCurveOn_unitBallEquatorialArc`,
   `SmoothBoundaryHypersurface.unitBallLatitudeArc`,
   `SmoothBoundaryHypersurface.not_isGeodesicCurveOn_unitBallLatitudeArc`)**: equatorial
   great-circle arcs on `∂B(0, 1) ⊆ ℝⁿ` (`n ≥ 2`) are geodesics, whereas non-equatorial latitude
   circles on `∂B(0, 1) ⊆ ℝ³` fail the geodesic equation.

## Main declarations

* `EuclideanGeometry.SmoothBoundaryHypersurface`
* `EuclideanGeometry.SmoothBoundaryHypersurface.homeomorphFrontier`
* `EuclideanGeometry.SmoothBoundaryHypersurface.isClosedEmbedding_val`
* `EuclideanGeometry.SmoothBoundaryHypersurface.preconnectedSpace_of_isConnected_frontier`
* `EuclideanGeometry.SmoothBoundaryHypersurface.nonempty_of_nonempty`
* `EuclideanGeometry.SmoothBoundaryHypersurface.instChartedSpace`
* `EuclideanGeometry.SmoothBoundaryHypersurface.instIsManifold`
* `EuclideanGeometry.SmoothBoundaryHypersurface.isSmoothEmbedding_val`
* `EuclideanGeometry.SmoothBoundaryHypersurface.riemannianMetric`
* `EuclideanGeometry.SmoothBoundaryHypersurface.inner_tangentSpace_eq`
* `EuclideanGeometry.SmoothBoundaryHypersurface.norm_tangentSpace_eq`
* `EuclideanGeometry.SmoothBoundaryHypersurface.range_mvfderiv_val`
* `EuclideanGeometry.SmoothBoundaryHypersurface.contMDiffOn_iff_contDiffOn_val`
* `EuclideanGeometry.SmoothBoundaryHypersurface.mvfderiv_val_curveVelocityWithin`
* `EuclideanGeometry.SmoothBoundaryHypersurface.norm_curveVelocityWithin_eq_norm_derivWithin`
* `EuclideanGeometry.SmoothBoundaryHypersurface.toReal_pathELength_eq_integral_norm_derivWithin`
* `EuclideanGeometry.SmoothBoundaryHypersurface.isGeodesicallyCompleteAt`
* `EuclideanGeometry.SmoothBoundaryHypersurface.exists_minimizing_geodesic_of_isConnected_frontier`
* `EuclideanGeometry.SmoothBoundaryHypersurface.isGeodesicCurveOn_Icc_iff`
* `EuclideanGeometry.SmoothBoundaryHypersurface.isGeodesicCurveOn_unitBallEquatorialArc`
* `EuclideanGeometry.SmoothBoundaryHypersurface.not_isGeodesicCurveOn_unitBallLatitudeArc`

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapters 2, 6, and 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval Manifold Topology

namespace EuclideanGeometry

/-- Smooth boundary hypersurface `∂Ω = frontier Ω` of a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`),
packaged as a standalone carrier for its `(n - 1)`-dimensional manifold and induced Riemannian
structures. -/
@[ext]
structure SmoothBoundaryHypersurface {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) where
  /-- Ambient point in `ℝⁿ`. -/
  val : EuclideanSpace ℝ (Fin n)
  /-- Membership in `frontier Ω`. -/
  mem_frontier : val ∈ frontier Ω

namespace SmoothBoundaryHypersurface

section Topology

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω}

/-- Coercion of a boundary hypersurface point to the ambient Euclidean space `ℝⁿ`. -/
@[coe]
def coe (x : SmoothBoundaryHypersurface hn hΩ) : EuclideanSpace ℝ (Fin n) :=
  x.val

/-- Coercion instance from `SmoothBoundaryHypersurface` to `ℝⁿ`. -/
instance instCoeOut :
    CoeOut (SmoothBoundaryHypersurface hn hΩ) (EuclideanSpace ℝ (Fin n)) where
  coe := coe

/-- Unfolding of the ambient coercion to `SmoothBoundaryHypersurface.val`. -/
@[simp, grind =]
theorem coe_def (x : SmoothBoundaryHypersurface hn hΩ) :
    (x : EuclideanSpace ℝ (Fin n)) = x.val := by
  rw [coe]

/-- `SmoothBoundaryHypersurface.val` is injective. -/
theorem val_injective :
    Function.Injective (val : SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) :=
  fun _ _ ↦ SmoothBoundaryHypersurface.ext

/-- Subspace topology on `SmoothBoundaryHypersurface hn hΩ` induced from `ℝⁿ` by `val`. -/
instance instTopologicalSpace : TopologicalSpace (SmoothBoundaryHypersurface hn hΩ) :=
  TopologicalSpace.induced val inferInstance

/-- Canonical homeomorphism between `SmoothBoundaryHypersurface hn hΩ` and `frontier Ω`. -/
def homeomorphFrontier : SmoothBoundaryHypersurface hn hΩ ≃ₜ frontier Ω where
  toFun x := ⟨x.val, x.mem_frontier⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

@[simp, grind =]
theorem coe_homeomorphFrontier_apply (x : SmoothBoundaryHypersurface hn hΩ) :
    ((homeomorphFrontier x : frontier Ω) : EuclideanSpace ℝ (Fin n)) = x.val := by
  rfl

@[simp, grind =]
theorem homeomorphFrontier_symm_apply_val (y : frontier Ω) :
    (homeomorphFrontier (hn := hn) (hΩ := hΩ).symm y).val = (y : EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- The ambient inclusion `val` has range `frontier Ω`. -/
@[simp, grind =]
theorem range_val :
    Set.range (val : SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) = frontier Ω := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mem_frontier, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- The ambient inclusion `val` is a topological embedding. -/
theorem isEmbedding_val :
    Topology.IsEmbedding (val : SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) :=
  IsEmbedding.subtypeVal.comp homeomorphFrontier.isEmbedding

/-- The ambient inclusion `val` is a closed topological embedding into `ℝⁿ`. -/
theorem isClosedEmbedding_val :
    Topology.IsClosedEmbedding
      (val : SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) :=
  ⟨isEmbedding_val, by rw [range_val]; exact isClosed_frontier⟩

/-- Continuity of `SmoothBoundaryHypersurface.val`. -/
theorem continuous_val :
    Continuous (val : SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) :=
  isEmbedding_val.continuous

/-- `SmoothBoundaryHypersurface hn hΩ` is compact because `frontier Ω` is a closed subset of the
compact closure `closure Ω`. -/
instance instCompactSpace : CompactSpace (SmoothBoundaryHypersurface hn hΩ) := by
  have hcomp : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hcomp
  exact homeomorphFrontier.symm.compactSpace

/-- `SmoothBoundaryHypersurface hn hΩ` is Hausdorff. -/
instance instT2Space : T2Space (SmoothBoundaryHypersurface hn hΩ) :=
  isEmbedding_val.t2Space

/-- `SmoothBoundaryHypersurface hn hΩ` is a `T₃` space. -/
instance instT3Space : T3Space (SmoothBoundaryHypersurface hn hΩ) :=
  isEmbedding_val.t3Space

/-- `SmoothBoundaryHypersurface hn hΩ` is a regular topological space. -/
instance instRegularSpace : RegularSpace (SmoothBoundaryHypersurface hn hΩ) :=
  inferInstance

/-- `SmoothBoundaryHypersurface hn hΩ` has second-countable topology. -/
instance instSecondCountableTopology :
    SecondCountableTopology (SmoothBoundaryHypersurface hn hΩ) :=
  isEmbedding_val.secondCountableTopology

/-- When `frontier Ω` is connected in `ℝⁿ`, `SmoothBoundaryHypersurface hn hΩ` is a preconnected
topological space. -/
theorem preconnectedSpace_of_isConnected_frontier (hconn : IsConnected (frontier Ω)) :
    PreconnectedSpace (SmoothBoundaryHypersurface hn hΩ) := by
  rw [preconnectedSpace_iff_univ]
  have huniv : (Set.univ : Set (SmoothBoundaryHypersurface hn hΩ)) =
      homeomorphFrontier.symm '' Set.univ := by simp
  rw [huniv]
  have hpre : IsPreconnected (Set.univ : Set (frontier Ω)) :=
    preconnectedSpace_iff_univ.mp (isPreconnected_iff_preconnectedSpace.mp hconn.2)
  exact hpre.image _ homeomorphFrontier.symm.continuous.continuousOn

/-- When `Ω` is nonempty, `SmoothBoundaryHypersurface hn hΩ` is nonempty. -/
theorem nonempty_of_nonempty (hne : Ω.Nonempty) :
    Nonempty (SmoothBoundaryHypersurface hn hΩ) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hΩ.isBounded
  let y₀ : EuclideanSpace ℝ (Fin n) :=
    (max R 0 + 1) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hy₀ : y₀ ∉ Ω := by
    intro hmem
    have hle : ‖y₀‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
    have hnorm : ‖y₀‖ = max R 0 + 1 := by
      have hpos : 0 < max R 0 + 1 := by positivity
      have he0 : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 _
      rw [ norm_smul, Real.norm_eq_abs, abs_of_pos hpos, he0, mul_one ]
    linarith [le_max_left R 0]
  have hfr : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl_sub : closure Ω ⊆ Ω := by
      intro z hz
      by_contra hzΩ
      have hzfr : z ∈ frontier Ω := by
        rw [hΩ.isOpen.frontier_eq]; exact ⟨hz, hzΩ⟩
      rw [hemp] at hzfr
      exact hzfr
    have hclopen : IsClopen Ω := ⟨closure_subset_iff_isClosed.mp hcl_sub, hΩ.isOpen⟩
    rcases isClopen_iff.mp hclopen with rfl | huniv
    · exact Set.not_nonempty_empty hne
    · exact hy₀ (huniv ▸ Set.mem_univ y₀)
  obtain ⟨x, hx⟩ := hfr
  exact ⟨⟨x, hx⟩⟩

end Topology

/-! ### Smooth Manifold Structure and Induced Riemannian Metric -/

section ManifoldAndMetric

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω}

private def definingFun (hn : 2 ≤ n) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Classical.choose (TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ)

private theorem definingFun_spec :
    ContDiff ℝ ∞ (definingFun hn hΩ) ∧
    (∀ x ∈ Ω, 0 < definingFun hn hΩ x) ∧
    (∀ x ∈ frontier Ω, definingFun hn hΩ x = 0) ∧
    (∀ x ∈ (closure Ω)ᶜ, definingFun hn hΩ x < 0) ∧
    (∀ x ∈ frontier Ω, ‖gradient (definingFun hn hΩ) x‖ = 1 ∧
      ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x ↔ ν = gradient (definingFun hn hΩ) x) :=
  Classical.choose_spec (TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ)

private theorem definingFun_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    definingFun hn hΩ x = 0 ↔ x ∈ frontier Ω := by
  obtain ⟨_, hpos, hzero, hneg, _⟩ := definingFun_spec (hn := hn) (hΩ := hΩ)
  refine ⟨fun hx0 ↦ ?_, hzero x⟩
  rw [hΩ.isOpen.frontier_eq]
  exact ⟨by_contra fun hxcl ↦ (hneg x hxcl).ne hx0, fun hxΩ ↦ (hpos x hxΩ).ne' hx0⟩

private theorem contMDiffAt_definingFun (m : ℕ∞ω) (hm : m ≤ ∞) :
    ∀ x, definingFun hn hΩ x = 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) m (definingFun hn hΩ) x := by
  intro x _
  exact (definingFun_spec (hn := hn) (hΩ := hΩ).1.contMDiff.of_le hm).contMDiffAt

private theorem isRegularValue_definingFun :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (definingFun hn hΩ) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro x hx0
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  have hxfr : x ∈ frontier Ω := definingFun_eq_zero_iff.mp hx0
  obtain ⟨hcd, _, _, _, hgrad⟩ := definingFun_spec (hn := hn) (hΩ := hΩ)
  have hdiff : DifferentiableAt ℝ (definingFun hn hΩ) x := (hcd.differentiable (by simp)) x
  have hfderiv : fderiv ℝ (definingFun hn hΩ) x = innerSL ℝ (gradient (definingFun hn hΩ) x) :=
    (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).fderiv
  have hnorm : ‖gradient (definingFun hn hΩ) x‖ = 1 := (hgrad x hxfr).1
  intro c
  refine ⟨c • gradient (definingFun hn hΩ) x, ?_⟩
  rw [hfderiv, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
  ring

private theorem finrank_sub_definingFun :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
  rw [finrank_euclideanSpace_fin, Module.finrank_self]

private def homeomorphFrontierLevel (hn : 2 ≤ n) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    SmoothBoundaryHypersurface hn hΩ ≃ₜ
      {x : EuclideanSpace ℝ (Fin n) // definingFun hn hΩ x = 0} where
  toFun x := ⟨x.val, definingFun_eq_zero_iff.mpr x.mem_frontier⟩
  invFun y := ⟨y.1, definingFun_eq_zero_iff.mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun :=
    continuous_induced_rng.mpr (continuous_subtype_val : Continuous (Subtype.val :
      {x : EuclideanSpace ℝ (Fin n) // definingFun hn hΩ x = 0} → _))

private theorem existsSmoothHypersurfaceCharts (hn : 2 ≤ n)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    ∃ c : ChartedSpace (Fin (n - 1) → ℝ) (SmoothBoundaryHypersurface hn hΩ),
      let := c
      IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ (SmoothBoundaryHypersurface hn hΩ) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (SmoothBoundaryHypersurface.val :
            SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) := by
  let c0 : ChartedSpace (Fin (n - 1) → ℝ)
      {x : EuclideanSpace ℝ (Fin n) // definingFun hn hΩ x = 0} :=
    TauCeti.regularLevelChartedSpace
      (contMDiffAt_definingFun (hn := hn) (hΩ := hΩ) 1 (by simp))
      isRegularValue_definingFun finrank_sub_definingFun
  let := c0
  have hm0 : IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞
      {x : EuclideanSpace ℝ (Fin n) // definingFun hn hΩ x = 0} :=
    TauCeti.isManifold_regularLevel (m := ∞) (by simp)
      (contMDiffAt_definingFun (hn := hn) (hΩ := hΩ) ∞ le_rfl)
      isRegularValue_definingFun finrank_sub_definingFun
  let c : ChartedSpace (Fin (n - 1) → ℝ) (SmoothBoundaryHypersurface hn hΩ) :=
    (homeomorphFrontierLevel hn hΩ).pullbackChartedSpace (cM := c0)
  let := c
  have hm : IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ (SmoothBoundaryHypersurface hn hΩ) :=
    (homeomorphFrontierLevel hn hΩ).pullback_isManifold (cM := c0) (manifoldM := hm0)
      𝓘(ℝ, Fin (n - 1) → ℝ) ∞
  have himm_sub :=
    (TauCeti.isImmersionOfComplement_coe_regularLevel (m := ∞) (by simp)
      (contMDiffAt_definingFun (hn := hn) (hΩ := hΩ) ∞ le_rfl)
      isRegularValue_definingFun finrank_sub_definingFun).isImmersion
  let e : SmoothBoundaryHypersurface hn hΩ ≃ₘ^∞⟮𝓘(ℝ, Fin (n - 1) → ℝ), 𝓘(ℝ, Fin (n - 1) → ℝ)⟯
      {x : EuclideanSpace ℝ (Fin n) // definingFun hn hΩ x = 0} :=
    (homeomorphFrontierLevel hn hΩ).pullbackDiffeomorph (cM := c0) 𝓘(ℝ, Fin (n - 1) → ℝ) ∞
  have hval_eq : (SmoothBoundaryHypersurface.val : SmoothBoundaryHypersurface hn hΩ → _) =
      Subtype.val ∘ e := by
    funext x
    change x.val = ((homeomorphFrontierLevel hn hΩ).pullbackDiffeomorph
      (cM := c0) 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ x).1
    rw [Homeomorph.coe_pullbackDiffeomorph]
    rfl
  refine ⟨c, hm, ⟨?_, isEmbedding_val⟩⟩
  rw [hval_eq]
  exact TauCeti.isImmersion_comp_diffeomorph e himm_sub

/-- Preferred `ChartedSpace` instance on `SmoothBoundaryHypersurface hn hΩ` modelled on
`Fin (n - 1) → ℝ`, pulled back from the regular zero-level set of a global smooth defining
function of `Ω`. -/
@[instance_reducible]
instance instChartedSpace :
    ChartedSpace (Fin (n - 1) → ℝ) (SmoothBoundaryHypersurface hn hΩ) :=
  Classical.choose (show ∃ c : ChartedSpace (Fin (n - 1) → ℝ) (SmoothBoundaryHypersurface hn hΩ),
    let := c
    IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ (SmoothBoundaryHypersurface hn hΩ) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (SmoothBoundaryHypersurface.val :
          SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) from
    by exact existsSmoothHypersurfaceCharts hn hΩ)

/-- `SmoothBoundaryHypersurface hn hΩ` is a `C^∞` boundaryless manifold of dimension `n - 1`. -/
instance instIsManifold :
    IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ (SmoothBoundaryHypersurface hn hΩ) :=
  (Classical.choose_spec (existsSmoothHypersurfaceCharts hn hΩ)).1

/-- The ambient inclusion `SmoothBoundaryHypersurface.val` is a `C^∞` smooth embedding into `ℝⁿ`. -/
theorem isSmoothEmbedding_val :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (SmoothBoundaryHypersurface.val :
        SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) :=
  (Classical.choose_spec (existsSmoothHypersurfaceCharts hn hΩ)).2

/-- Smoothness (`C^∞`) of the ambient inclusion `SmoothBoundaryHypersurface.val`. -/
theorem contMDiff_val :
    ContMDiff 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (SmoothBoundaryHypersurface.val :
        SmoothBoundaryHypersurface hn hΩ → EuclideanSpace ℝ (Fin n)) :=
  isSmoothEmbedding_val.contMDiff

/-- Injectivity of the differential `mvfderiv` of `SmoothBoundaryHypersurface.val` at every
point. -/
theorem injective_mvfderiv_val (x : SmoothBoundaryHypersurface hn hΩ) :
    Function.Injective (mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x) := by
  intro v w hvw
  apply isSmoothEmbedding_val.isImmersion.mfderiv_injective (by simp) x
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hvw
  exact hvw

/-- First-fundamental-form `C^∞` Riemannian metric on `SmoothBoundaryHypersurface hn hΩ` induced by
the ambient Euclidean inner product on `ℝⁿ`. -/
def riemannianMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ (Fin (n - 1) → ℝ)
      (fun x : SmoothBoundaryHypersurface hn hΩ ↦ TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :=
  TauCeti.inducedRiemannianMetric (n := ∞) SmoothBoundaryHypersurface.val
    (by simpa using contMDiff_val (hn := hn) (hΩ := hΩ)) injective_mvfderiv_val

@[simp, grind =]
theorem riemannianMetric_inner (x : SmoothBoundaryHypersurface hn hΩ)
    (v w : TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :
    riemannianMetric.inner x v w =
      ⟪mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x v,
        mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x w⟫_ℝ := by
  rw [riemannianMetric]
  exact TauCeti.inducedRiemannianMetric_inner _ _ _ x v w

/-- Induced Riemannian bundle structure on the tangent bundle of `SmoothBoundaryHypersurface`. -/
instance instRiemannianBundle :
    Bundle.RiemannianBundle
      (fun x : SmoothBoundaryHypersurface hn hΩ ↦ TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- `C^∞` smoothness of the induced Riemannian bundle on `SmoothBoundaryHypersurface`. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ (Fin (n - 1) → ℝ)
      (fun x : SmoothBoundaryHypersurface hn hΩ ↦ TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- Continuity of the induced Riemannian bundle on `SmoothBoundaryHypersurface`. -/
instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (Fin (n - 1) → ℝ)
      (fun x : SmoothBoundaryHypersurface hn hΩ ↦ TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The tangent-space inner product on `SmoothBoundaryHypersurface` equals the Euclidean inner
product of ambient differentials. -/
@[simp, grind =]
theorem inner_tangentSpace_eq (x : SmoothBoundaryHypersurface hn hΩ)
    (v w : TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :
    inner ℝ v w =
      ⟪mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x v,
        mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x w⟫_ℝ :=
  riemannianMetric_inner x v w

/-- The tangent-space norm on `SmoothBoundaryHypersurface` equals the Euclidean norm of the ambient
differential. -/
@[simp, grind =]
theorem norm_tangentSpace_eq (x : SmoothBoundaryHypersurface hn hΩ)
    (v : TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :
    ‖v‖ = ‖mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_eq]

/-- Membership in the range of `mvfderiv _ val x` is equivalent to orthogonality to the outward unit
normal `boundaryOutwardUnitNormal Ω x.val`. -/
@[grind =]
theorem mem_range_mvfderiv_val_iff (x : SmoothBoundaryHypersurface hn hΩ)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ LinearMap.range
        (mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x).toLinearMap ↔
      ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val, v⟫_ℝ = 0 := by
  have hx0 : definingFun hn hΩ x.val = 0 := definingFun_eq_zero_iff.mpr x.mem_frontier
  have hregPt := isRegularValue_definingFun.isRegularPoint hx0
  have hrange : (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        SmoothBoundaryHypersurface.val x).range =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (definingFun hn hΩ) x.val).ker := by
    refine hregPt.range_mfderiv_eq_ker_mfderiv
      (Filter.Eventually.of_forall fun y : SmoothBoundaryHypersurface hn hΩ ↦
        definingFun_eq_zero_iff.mpr y.mem_frontier)
      (isSmoothEmbedding_val.isImmersion.mfderiv_injective (by simp) x) ?_
    rw [Module.finrank_fin_fun, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hv_tan : (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.val) ∈
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          SmoothBoundaryHypersurface.val x).range ↔
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.val) ∈
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (definingFun hn hΩ) x.val).ker :=
    SetLike.ext_iff.mp hrange v
  have hmem_eq : v ∈ LinearMap.range
        (mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x).toLinearMap ↔
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.val) ∈
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          SmoothBoundaryHypersurface.val x).range := by
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  have hker_eq : (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.val) ∈
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (definingFun hn hΩ) x.val).ker ↔
      fderiv ℝ (definingFun hn hΩ) x.val v = 0 := by
    let v' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.val := v
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (definingFun hn hΩ) x.val v' = 0 ↔
      fderiv ℝ (definingFun hn hΩ) x.val v = 0
    rw [← mvfderiv_apply_eq_mfderiv_apply (definingFun hn hΩ) x.val v',
      TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  rw [hmem_eq, hv_tan, hker_eq]
  obtain ⟨hcd, _, _, _, hgrad⟩ := definingFun_spec (hn := hn) (hΩ := hΩ)
  have hdiff : DifferentiableAt ℝ (definingFun hn hΩ) x.val := (hcd.differentiable (by simp)) x.val
  have hfderiv : fderiv ℝ (definingFun hn hΩ) x.val =
      innerSL ℝ (gradient (definingFun hn hΩ) x.val) :=
    (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).fderiv
  have hxfr_int : x.val ∈ frontier (interior Ω) := by
    rw [hΩ.isOpen.interior_eq]; exact x.mem_frontier
  have hΩ_int : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω) := by rwa [hΩ.isOpen.interior_eq]
  have hinw : gradient (definingFun hn hΩ) x.val =
      TauCeti.PDE.boundaryInwardUnitNormal Ω x.val := by
    have h1 : TauCeti.PDE.HasInwardUnitNormalAt (interior Ω)
        (gradient (definingFun hn hΩ) x.val) x.val := by
      rw [hΩ.isOpen.interior_eq]
      exact ((hgrad x.val x.mem_frontier).2 _).mpr rfl
    exact
      (TauCeti.PDE.hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hΩ_int hxfr_int).mp h1
  rw [hfderiv, innerSL_apply_apply, hinw, ← TauCeti.PDE.neg_boundaryOutwardUnitNormal,
    inner_neg_left, neg_eq_zero]

/-- As sets in `ℝⁿ`, the range of `mvfderiv _ val x` is the tangent hyperplane orthogonal to the
outward unit normal `boundaryOutwardUnitNormal Ω x.val`. -/
theorem range_mvfderiv_val (x : SmoothBoundaryHypersurface hn hΩ) :
    ((LinearMap.range
        (mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      {v : EuclideanSpace ℝ (Fin n) |
        ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val, v⟫_ℝ = 0} := by
  ext v
  exact mem_range_mvfderiv_val_iff x

/-- Every pushed-forward tangent vector is orthogonal to `boundaryOutwardUnitNormal Ω x.val`. -/
@[grind =]
theorem inner_boundaryOutwardUnitNormal_mvfderiv_val (x : SmoothBoundaryHypersurface hn hΩ)
    (v : TangentSpace 𝓘(ℝ, Fin (n - 1) → ℝ) x) :
    ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val,
      mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val x v⟫_ℝ = 0 :=
  (mem_range_mvfderiv_val_iff x).mp ⟨v, rfl⟩

end ManifoldAndMetric

/-! ### Curves, Arc Length, Hopf--Rinow Existence, and Gauss--Weingarten Geodesic Equations -/

section CurvesAndGeodesics

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω}

private theorem contMDiffWithinAt_iff_comp_isSmoothEmbedding_real
    {E' E'' H' H'' N N' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H'] [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [TopologicalSpace N'] [ChartedSpace H'' N'] [IsManifold J' ∞ N']
    {m : ℕ∞ω} (hm : m ≤ ∞) {γ : ℝ → N} {φ : N → N'}
    (hφ : Manifold.IsSmoothEmbedding J J' ∞ φ) {s : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) J m γ s t₀ ↔
      ContMDiffWithinAt 𝓘(ℝ, ℝ) J' m (φ ∘ γ) s t₀ := by
  have hφm : Manifold.IsSmoothEmbedding J J' m φ := hφ.of_le hm
  have : IsManifold J m N := IsManifold.of_le hm
  have : IsManifold J' m N' := IsManifold.of_le hm
  refine ⟨fun hf ↦ hφm.contMDiff.contMDiffAt.comp_contMDiffWithinAt t₀ hf, fun hcomp ↦ ?_⟩
  have hγ_cont : ContinuousWithinAt γ s t₀ :=
    hφm.isEmbedding.continuousWithinAt_iff.mpr hcomp.continuousWithinAt
  let h := (hφm.isImmersion.isImmersionAt (γ t₀)).isImmersionAtOfComplement_complement
  have hnhds : γ ⁻¹' h.domChart.source ∈ 𝓝[s] t₀ :=
    hγ_cont (h.domChart.open_source.mem_nhds h.mem_domChart_source)
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
  rw [← contMDiffWithinAt_inter hU_nhds]
  set t := s ∩ U
  have ht₀_t : t₀ ∈ t := ⟨ht₀, mem_of_mem_nhds hU_nhds⟩
  have ht_sub : t ⊆ γ ⁻¹' (h.domChart.extend J).source := by
    intro y hy
    simpa [OpenPartialHomeomorph.extend_source] using hU_sub ⟨hy.2, hy.1⟩
  have hcomp_t : ContMDiffWithinAt 𝓘(ℝ, ℝ) J' m (φ ∘ γ) t t₀ := hcomp.mono inter_subset_left
  rw [contMDiffWithinAt_iff_of_mem_maximalAtlas' h.domChart_mem_maximalAtlas h.mem_domChart_source]
  refine ⟨hγ_cont.mono inter_subset_left, ?_⟩
  have hcomp_loc : ContDiffWithinAt ℝ m (h.codChart.extend J' ∘ (φ ∘ γ)) t t₀ := by
    have h1 := contMDiffWithinAt_iff_of_mem_maximalAtlas' (I := 𝓘(ℝ, ℝ)) (I' := J') (n := m)
      (f := φ ∘ γ) (s := t) (x := t₀) h.codChart_mem_maximalAtlas h.mem_codChart_source
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      ModelWithCorners.Boundaryless.range_eq_univ, inter_univ, preimage_id, id_eq,
      Function.comp_id] using (h1.mp hcomp_t).2
  set γ' := h.domChart.extend J ∘ γ
  set φ' := h.codChart.extend J' ∘ φ ∘ (h.domChart.extend J).symm
  have h'' : ContDiffWithinAt ℝ m (φ' ∘ γ') t t₀ := by
    refine hcomp_loc.congr_of_mem (fun r hr ↦ ?_) ht₀_t
    have hinv : (h.domChart.extend J).symm (h.domChart.extend J (γ r)) = γ r :=
      (h.domChart.extend J).left_inv (ht_sub hr)
    change h.codChart.extend J' (φ ((h.domChart.extend J).symm (h.domChart.extend J (γ r)))) =
      h.codChart.extend J' (φ (γ r))
    rw [hinv]
  set γ'' := (h.equiv ∘ fun z ↦ (z, 0)) ∘ γ'
  have h''' : ContDiffWithinAt ℝ m γ'' t t₀ := by
    refine h''.congr_of_mem (fun r hr ↦ ?_) ht₀_t
    have htarget : γ' r ∈ (h.domChart.extend J).target :=
      (h.domChart.extend J).map_source (ht_sub hr)
    exact (h.writtenInCharts htarget).symm
  have hproj : ContDiff ℝ m (Prod.fst ∘ h.equiv.symm) := by fun_prop
  have h'''' : ContDiffWithinAt ℝ m ((Prod.fst ∘ h.equiv.symm) ∘ γ'') t t₀ :=
    hproj.contDiffAt.comp_contDiffWithinAt t₀ h'''
  have hres : ContDiffWithinAt ℝ m γ' t t₀ :=
    h''''.congr_of_mem (fun r _ ↦ by simp [γ'']) ht₀_t
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    ModelWithCorners.Boundaryless.range_eq_univ, inter_univ, preimage_id, id_eq,
    Function.comp_id] using hres

/-- A curve `γ : ℝ → SmoothBoundaryHypersurface hn hΩ` is `C^m` (`m : ℕ∞`) within a set `s ⊆ ℝ` if
and only if its ambient Euclidean realization `val ∘ γ` is `C^m` on `s`. -/
theorem contMDiffOn_iff_contDiffOn_val {m : ℕ∞} {s : Set ℝ}
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) m γ s ↔
      ContDiffOn ℝ m (SmoothBoundaryHypersurface.val ∘ γ) s := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact forall₂_congr fun t ht ↦
    contMDiffWithinAt_iff_comp_isSmoothEmbedding_real (by simp) isSmoothEmbedding_val ht

/-- Pushforward of `curveVelocityWithin` along `SmoothBoundaryHypersurface.val` equals the ambient
`derivWithin` on any parameter set with unique derivatives at `t`. -/
theorem mvfderiv_val_curveVelocityWithin {s : Set ℝ} {t : ℝ}
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ s t) :
    mvfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) SmoothBoundaryHypersurface.val (γ t)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin (n - 1) → ℝ) γ s t) =
      derivWithin (SmoothBoundaryHypersurface.val ∘ γ) s t := by
  exact (TauCeti.Manifold.hasDerivWithinAt_comp_curve
    (contMDiff_val.mdifferentiableAt (by simp))
    (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ)).derivWithin hs |>.symm

/-- The Riemannian speed `‖curveVelocityWithin _ γ s t‖` equals the Euclidean speed
`‖derivWithin (val ∘ γ) s t‖`. -/
theorem norm_curveVelocityWithin_eq_norm_derivWithin {s : Set ℝ} {t : ℝ}
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ s t) :
    ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin (n - 1) → ℝ) γ s t‖ =
      ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) s t‖ := by
  rw [norm_tangentSpace_eq, mvfderiv_val_curveVelocityWithin hs hγ]

/-- Every `C¹` curve on `[a, b]` (`a < b`) in `SmoothBoundaryHypersurface hn hΩ` has finite
Riemannian path length. -/
theorem pathELength_ne_top {a b : ℝ} (hab : a < b)
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) 1 γ (Set.Icc a b)) :
    Manifold.pathELength 𝓘(ℝ, Fin (n - 1) → ℝ) γ a b ≠ ⊤ := by
  have hu : ContDiffOn ℝ 1 (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) :=
    contMDiffOn_iff_contDiffOn_val.mp hγ
  have hcont : ContinuousOn
      (fun t ↦ ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖)
      (Set.Icc a b) :=
    (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
  have hint : IntegrableOn
      (fun t ↦ ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖)
      (Set.Icc a b) volume :=
    hcont.integrableOn_Icc
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  have heq : EqOn
      (fun t ↦ ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t 1‖ₑ)
      (fun t ↦ ENNReal.ofReal
        ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖)
      (Set.Icc a b) := by
    intro t ht
    have hv : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t (1 : ℝ) =
        TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t :=
      (TauCeti.Manifold.curveVelocityWithin_apply).symm
    change ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t (1 : ℝ)‖ₑ = _
    rw [hv, ← ofReal_norm,
      norm_curveVelocityWithin_eq_norm_derivWithin (uniqueDiffOn_Icc hab t ht)
        (hγ.mdifferentiableOn one_ne_zero t ht)]
  rw [setLIntegral_congr_fun measurableSet_Icc heq,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- For `a < b` and a `C¹` curve `γ` on `[a, b]`, the real Riemannian path length equals the
ambient Euclidean arc-length integral `∫ t in a..b, ‖derivWithin (val ∘ γ) (Icc a b) t‖`. -/
theorem toReal_pathELength_eq_integral_norm_derivWithin {a b : ℝ} (hab : a < b)
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) 1 γ (Set.Icc a b)) :
    (Manifold.pathELength 𝓘(ℝ, Fin (n - 1) → ℝ) γ a b).toReal =
      ∫ t in a..b, ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖ := by
  have hu : ContDiffOn ℝ 1 (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) :=
    contMDiffOn_iff_contDiffOn_val.mp hγ
  have hcont : ContinuousOn
      (fun t ↦ ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖)
      (Set.Icc a b) :=
    (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
  have hint : IntegrableOn
      (fun t ↦ ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖)
      (Set.Icc a b) volume :=
    hcont.integrableOn_Icc
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  have heq : EqOn
      (fun t ↦ ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t 1‖ₑ)
      (fun t ↦ ENNReal.ofReal
        ‖derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t‖)
      (Set.Icc a b) := by
    intro t ht
    have hv : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t (1 : ℝ) =
        TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t :=
      (TauCeti.Manifold.curveVelocityWithin_apply).symm
    change ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) t (1 : ℝ)‖ₑ = _
    rw [hv, ← ofReal_norm,
      norm_curveVelocityWithin_eq_norm_derivWithin (uniqueDiffOn_Icc hab t ht)
        (hγ.mdifferentiableOn one_ne_zero t ht)]
  rw [setLIntegral_congr_fun measurableSet_Icc heq,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _),
    intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Hopf--Rinow geodesic completeness: `SmoothBoundaryHypersurface hn hΩ` is geodesically complete
at every point `p`. -/
theorem isGeodesicallyCompleteAt (p : SmoothBoundaryHypersurface hn hΩ) :
    TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, Fin (n - 1) → ℝ)
      (SmoothBoundaryHypersurface hn hΩ) p :=
  TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace p

/-- Hopf--Rinow minimizing geodesic existence: when `frontier Ω` is connected, any two points
`p, q : SmoothBoundaryHypersurface hn hΩ` are joined by a geodesic `γ` on `[0, 1]` of finite
Riemannian length equal to `riemannianEDist _ p q`. -/
theorem exists_minimizing_geodesic_of_isConnected_frontier
    (hconn : IsConnected (frontier Ω)) (p q : SmoothBoundaryHypersurface hn hΩ) :
    ∃ γ : ℝ → SmoothBoundaryHypersurface hn hΩ,
      TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc 0 1) ∧
      γ 0 = p ∧ γ 1 = q ∧
      Manifold.pathELength 𝓘(ℝ, Fin (n - 1) → ℝ) γ 0 1 =
        Manifold.riemannianEDist 𝓘(ℝ, Fin (n - 1) → ℝ) p q ∧
      Manifold.riemannianEDist 𝓘(ℝ, Fin (n - 1) → ℝ) p q < ⊤ := by
  have : PreconnectedSpace (SmoothBoundaryHypersurface hn hΩ) :=
    preconnectedSpace_of_isConnected_frontier hconn
  obtain ⟨γ, hgeo, h0, h1, hlen, _⟩ :=
    TauCeti.Manifold.exists_isGeodesicCurveOn_Icc_pathELength_eq_riemannianEDist_of_compactSpace
      (I := 𝓘(ℝ, Fin (n - 1) → ℝ)) p q
  exact ⟨γ, hgeo, h0, h1, hlen, TauCeti.Manifold.riemannianEDist_lt_top _ p q⟩

private theorem boundaryTangentialProj_eq_zero_iff_forall_orth
    (x : SmoothBoundaryHypersurface hn hΩ) (A : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.boundaryTangentialProj Ω x.val A = 0 ↔
      ∀ z : EuclideanSpace ℝ (Fin n),
        ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val, z⟫_ℝ = 0 → ⟪A, z⟫_ℝ = 0 := by
  have hxfr : x.val ∈ frontier (interior Ω) := by
    rw [hΩ.isOpen.interior_eq]; exact x.mem_frontier
  have hΩ_int : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω) := by rwa [hΩ.isOpen.interior_eq]
  refine ⟨fun hproj z hz ↦ ?_, fun horth ↦ ?_⟩
  · have hA : A = ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val, A⟫_ℝ •
        TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val :=
      sub_eq_zero.mp (by simpa [TauCeti.PDE.boundaryTangentialProj_apply] using hproj)
    rw [hA, real_inner_smul_left, hz, mul_zero]
  · set w := TauCeti.PDE.boundaryTangentialProj Ω x.val A
    have hw_orth : ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x.val, w⟫_ℝ = 0 :=
      TauCeti.PDE.inner_boundaryOutwardUnitNormal_boundaryTangentialProj hn hΩ_int hxfr A
    have hAw : ⟪A, w⟫_ℝ = 0 := horth w hw_orth
    have hww : ⟪w, w⟫_ℝ = 0 := by
      rw [TauCeti.PDE.inner_boundaryTangentialProj_left,
        TauCeti.PDE.boundaryTangentialProj_idem hn hΩ_int x.val A, hAw]
    exact inner_self_eq_zero.mp hww

private theorem acceleration_eq_zero_iff_tangentialProj_eq_zero_of_mem_Ioo
    {a b : ℝ} {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) 2 γ (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    acceleration
        (leviCivitaConnection 𝓘(ℝ, Fin (n - 1) → ℝ) (SmoothBoundaryHypersurface hn hΩ)) γ t = 0 ↔
      TauCeti.PDE.boundaryTangentialProj Ω (γ t).val
        (derivWithin (derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b))
          (Set.Icc a b) t) = 0 := by
  set I := 𝓘(ℝ, Fin (n - 1) → ℝ)
  set u := SmoothBoundaryHypersurface.val ∘ γ
  have hu : ContDiffOn ℝ 2 u (Set.Icc a b) := contMDiffOn_iff_contDiffOn_val.mp hγ
  have hIoo_nhds : Set.Ioo a b ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hIcc_nhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hu_at : ContDiffAt ℝ 2 u t := (hu t ⟨ht.1.le, ht.2.le⟩).contDiffAt hIcc_nhds
  have hdu_diff : DifferentiableAt ℝ (deriv u) t :=
    (hu_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hvel_ev : (fun r ↦ mvfderiv I SmoothBoundaryHypersurface.val (γ r)
        (TauCeti.Manifold.curveVelocity I γ r)) =ᶠ[𝓝 t] deriv u := by
    filter_upwards [hIoo_nhds] with r hr
    have hγ_r : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
      ((hγ r ⟨hr.1.le, hr.2.le⟩).contMDiffAt (Icc_mem_nhds hr.1 hr.2)).mdifferentiableAt
        (by norm_num)
    exact (TauCeti.Manifold.hasDerivAt_comp_curve
      (contMDiff_val.mdifferentiableAt (by simp))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_r)).deriv.symm
  have hdu_ev : derivWithin u (Set.Icc a b) =ᶠ[𝓝 t] deriv u := by
    filter_upwards [hIoo_nhds] with r hr
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  have hddu : derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t =
      deriv (deriv u) t := by
    rw [derivWithin_of_mem_nhds hIcc_nhds]
    exact hdu_ev.deriv_eq
  have ha : HasDerivAt
      (fun r ↦ mvfderiv I SmoothBoundaryHypersurface.val (γ r)
        (TauCeti.Manifold.curveVelocity I γ r))
      (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t) t := by
    rw [hddu]
    exact hdu_diff.hasDerivAt.congr_of_eventuallyEq hvel_ev
  have hγ_Ioo : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.Ioo a b) := hγ.mono Set.Ioo_subset_Icc_self
  have hlift_Ioo := hγ_Ioo.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
    isOpen_Ioo.uniqueMDiffOn
  have hlift_at : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' (Fin (n - 1) → ℝ) (γ r)
        (TauCeti.Manifold.curveVelocity I γ r)) t := by
    have hev : (fun r ↦ TotalSpace.mk' (Fin (n - 1) → ℝ) (γ r)
          (TauCeti.Manifold.curveVelocity I γ r)) =ᶠ[𝓝 t]
        TauCeti.Manifold.curveVelocityLiftWithin I γ (Set.Ioo a b) := by
      filter_upwards [hIoo_nhds] with r hr
      rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
        TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocityWithin_apply,
        mfderivWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)]
    exact ((hlift_Ioo t ht).contMDiffAt hIoo_nhds).congr_of_eventuallyEq hev
  have hV : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := Fin (n - 1) → ℝ) γ
        (TauCeti.Manifold.curveVelocity I γ) (γ t)) t :=
    TauCeti.Manifold.differentiableAt_sectionCoord γ (TauCeti.Manifold.curveVelocity I γ)
      (hlift_at.mdifferentiableAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t))
  have hγ_t : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hIcc_nhds).mdifferentiableAt (by norm_num)
  have hgauss : ∀ w : TangentSpace I (γ t),
      inner ℝ (acceleration (leviCivitaConnection I (SmoothBoundaryHypersurface hn hΩ)) γ t) w =
        ⟪derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t,
          mvfderiv I SmoothBoundaryHypersurface.val (γ t) w⟫_ℝ := fun w ↦ by
    rw [acceleration_def]
    exact (isLeviCivitaConnection_leviCivitaConnection (I := I)).inner_alongCurve_eq_inner
      ((contMDiff_val.of_le (by simp)).contMDiffAt) inner_tangentSpace_eq hγ_t hV ha w
  rw [boundaryTangentialProj_eq_zero_iff_forall_orth]
  refine ⟨fun h0 z hz ↦ ?_, fun horth ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (mem_range_mvfderiv_val_iff (γ t)).mpr hz
    simp only [ContinuousLinearMap.coe_coe]
    rw [← hgauss w, h0, inner_zero_left]
  · apply ext_inner_right ℝ
    intro w
    rw [hgauss w, inner_zero_left]
    exact horth _ (inner_boundaryOutwardUnitNormal_mvfderiv_val (γ t) w)

/-- **Gauss--Weingarten submanifold geodesic equivalence**: for `a < b`, a curve
`γ : ℝ → SmoothBoundaryHypersurface hn hΩ` is an intrinsic geodesic on `[a, b]` if and only if its
ambient Euclidean curve `val ∘ γ` is `C²` on `[a, b]` and has vanishing tangential acceleration
along `[a, b]`. -/
theorem isGeodesicCurveOn_Icc_iff {a b : ℝ} (hab : a < b)
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ} :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b) ↔
      ContDiffOn ℝ 2 (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b,
          TauCeti.PDE.boundaryTangentialProj Ω (γ t).val
            (derivWithin (derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b))
              (Set.Icc a b) t) = 0 := by
  set I := 𝓘(ℝ, Fin (n - 1) → ℝ)
  set u := SmoothBoundaryHypersurface.val ∘ γ
  refine ⟨fun hgeo ↦ ?_, fun ⟨hu, hproj⟩ ↦ ?_⟩
  · have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.Icc a b) := hgeo.contMDiffOn
    have hu : ContDiffOn ℝ 2 u (Set.Icc a b) := contMDiffOn_iff_contDiffOn_val.mp hγ
    refine ⟨hu, ?_⟩
    have heq_Ioo : EqOn
        (fun t ↦ TauCeti.PDE.boundaryTangentialProj Ω (γ t).val
          (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t))
        (fun _ ↦ 0) (Set.Ioo a b) := fun t ht ↦ by
      have hacc : acceleration (leviCivitaConnection I (SmoothBoundaryHypersurface hn hΩ)) γ t =
          0 := by
        rw [← accelerationWithin_of_mem_nhds _ _ (Icc_mem_nhds ht.1 ht.2)]
        exact hgeo.accelerationWithin_eq_zero t ⟨ht.1.le, ht.2.le⟩
      exact (acceleration_eq_zero_iff_tangentialProj_eq_zero_of_mem_Ioo hγ ht).mp hacc
    have hΩ_int : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω) := by rwa [hΩ.isOpen.interior_eq]
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ := TauCeti.PDE.exists_smoothOutwardNormalExtension hn hΩ_int
    have hN_on : ∀ t, TauCeti.PDE.boundaryOutwardUnitNormal Ω (γ t).val = N (u t) := fun t ↦ by
      symm
      apply hN_eq
      rw [hΩ.isOpen.interior_eq]
      exact (γ t).mem_frontier
    have hu_cont : ContinuousOn u (Set.Icc a b) := hu.continuousOn
    have hdu : ContDiffOn ℝ 1 (derivWithin u (Set.Icc a b)) (Set.Icc a b) :=
      hu.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)
    have hddu_cont : ContinuousOn
        (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b)) (Set.Icc a b) :=
      hdu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hN_cont : ContinuousOn (fun t ↦ N (u t)) (Set.Icc a b) :=
      hN_cd.continuous.comp_continuousOn hu_cont
    have hproj_cont : ContinuousOn
        (fun t ↦ TauCeti.PDE.boundaryTangentialProj Ω (γ t).val
          (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t)) (Set.Icc a b) := by
      have hrew : (fun t ↦ TauCeti.PDE.boundaryTangentialProj Ω (γ t).val
            (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t)) =
          fun t ↦ derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t -
            ⟪N (u t), derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t⟫_ℝ • N (u t) := by
        ext t i
        simp [TauCeti.PDE.boundaryTangentialProj_apply, hN_on t]
      rw [hrew]
      exact hddu_cont.sub ((ContinuousOn.inner (𝕜 := ℝ) hN_cont hddu_cont).smul hN_cont)
    have heq_Icc := heq_Ioo.of_subset_closure hproj_cont continuousOn_const
      Set.Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset
    exact fun t ht ↦ heq_Icc ht
  · have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.Icc a b) := contMDiffOn_iff_contDiffOn_val.mpr hu
    refine TauCeti.Manifold.isGeodesicCurveOn_Icc_of_isGeodesicCurveOn_Ioo hab hγ ?_
    rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
    refine ⟨hγ.mono Set.Ioo_subset_Icc_self, fun t ht ↦ ?_⟩
    exact (acceleration_eq_zero_iff_tangentialProj_eq_zero_of_mem_Ioo hγ ht).mpr
      (hproj t ⟨ht.1.le, ht.2.le⟩)

/-- Normal component of the ambient acceleration of any `C²` boundary curve: along `[a, b]`
(`a < b`), `⟪N(u t), u''(t)⟫ = -⟪boundaryShapeOperator Ω (u t) (u' t), u' t⟫`. -/
theorem inner_boundaryOutwardUnitNormal_derivWithin_derivWithin {a b : ℝ} (hab : a < b)
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hu : ContDiffOn ℝ 2 (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω (γ t).val,
      derivWithin (derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b))
        (Set.Icc a b) t⟫_ℝ =
      -⟪TauCeti.PDE.boundaryShapeOperator Ω (γ t).val
          (derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t),
        derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t⟫_ℝ := by
  set u := SmoothBoundaryHypersurface.val ∘ γ
  set s := Set.Icc a b
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) 2 γ s :=
    contMDiffOn_iff_contDiffOn_val.mpr hu
  have hΩ_int : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω) := by rwa [hΩ.isOpen.interior_eq]
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ := TauCeti.PDE.exists_smoothOutwardNormalExtension hn hΩ_int
  have hN_pt : ∀ x ∈ frontier Ω, N x = TauCeti.PDE.boundaryOutwardUnitNormal Ω x := fun x hx ↦
    hN_eq x (by rwa [hΩ.isOpen.interior_eq])
  have horth_s : ∀ r ∈ s, ⟪N (u r), derivWithin u s r⟫_ℝ = 0 := fun r hr ↦ by
    rw [hN_pt (u r) (γ r).mem_frontier,
      ← mvfderiv_val_curveVelocityWithin (uniqueDiffOn_Icc hab r hr)
        (hγ.mdifferentiableOn (by norm_num) r hr)]
    exact inner_boundaryOutwardUnitNormal_mvfderiv_val (γ r) _
  have hu_deriv : HasDerivWithinAt u (derivWithin u s t) s t :=
    ((hu.of_le (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdu_cd : ContDiffOn ℝ 1 (derivWithin u s) s :=
    hu.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)
  have hddu_deriv : HasDerivWithinAt (derivWithin u s) (derivWithin (derivWithin u s) s t) s t :=
    (hdu_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hN_diff : DifferentiableAt ℝ N (u t) := (hN_cd.differentiable (by simp)) (u t)
  have hNu_deriv : HasDerivWithinAt (fun r ↦ N (u r))
      (fderiv ℝ N (u t) (derivWithin u s t)) s t :=
    hN_diff.hasFDerivAt.comp_hasDerivWithinAt t hu_deriv
  have hprod : HasDerivWithinAt (fun r ↦ ⟪N (u r), derivWithin u s r⟫_ℝ)
      (⟪N (u t), derivWithin (derivWithin u s) s t⟫_ℝ +
        ⟪fderiv ℝ N (u t) (derivWithin u s t), derivWithin u s t⟫_ℝ) s t :=
    hNu_deriv.inner ℝ hddu_deriv
  have hzero : HasDerivWithinAt (fun r ↦ ⟪N (u r), derivWithin u s r⟫_ℝ) 0 s t :=
    (hasDerivWithinAt_const t s (0 : ℝ)).congr (fun r hr ↦ horth_s r hr) (horth_s t ht)
  have hsum : ⟪N (u t), derivWithin (derivWithin u s) s t⟫_ℝ +
      ⟪fderiv ℝ N (u t) (derivWithin u s t), derivWithin u s t⟫_ℝ = 0 := by
    rw [← hprod.derivWithin (uniqueDiffOn_Icc hab t ht),
      hzero.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have hxfr_int : u t ∈ frontier (interior Ω) := by
    rw [hΩ.isOpen.interior_eq]; exact (γ t).mem_frontier
  have hNext : TauCeti.PDE.IsOutwardNormalExtensionAt Ω N (u t) :=
    (TauCeti.PDE.isOutwardNormalExtensionAt_iff _ _ _).mpr
      ⟨hN_diff, Filter.Eventually.of_forall hN_eq⟩
  have hshape : TauCeti.PDE.boundaryShapeOperator Ω (γ t).val (derivWithin u s t) =
      fderiv ℝ N (u t) (derivWithin u s t) := by
    change TauCeti.PDE.boundaryShapeOperator Ω (u t) (derivWithin u s t) = _
    rw [TauCeti.PDE.boundaryShapeOperator_eq_of_extension hn hΩ_int hxfr_int hNext,
      TauCeti.PDE.boundaryTangentialDeriv_apply,
      TauCeti.PDE.boundaryTangentialProj_eq_self_of_inner_eq_zero]
    rw [← hN_pt (u t) (γ t).mem_frontier]
    exact horth_s t ht
  have hNu_eq : N (u t) = TauCeti.PDE.boundaryOutwardUnitNormal Ω (γ t).val :=
    hN_pt (γ t).val (γ t).mem_frontier
  rw [← hNu_eq, hshape]
  linarith

/-- **Second-fundamental-form geodesic equation**: for any intrinsic geodesic `γ` on `[a, b]`
(`a < b`) in `SmoothBoundaryHypersurface hn hΩ`, the ambient second derivative satisfies
`u''(t) = -⟪boundaryShapeOperator Ω (u t) (u' t), u' t⟫ • boundaryOutwardUnitNormal Ω (u t)`. -/
theorem derivWithin_derivWithin_eq_neg_inner_shapeOperator_smul_normal {a b : ℝ} (hab : a < b)
    {γ : ℝ → SmoothBoundaryHypersurface hn hΩ}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin (n - 1) → ℝ) γ (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b)) (Set.Icc a b) t =
      -⟪TauCeti.PDE.boundaryShapeOperator Ω (γ t).val
          (derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t),
        derivWithin (SmoothBoundaryHypersurface.val ∘ γ) (Set.Icc a b) t⟫_ℝ •
        TauCeti.PDE.boundaryOutwardUnitNormal Ω (γ t).val := by
  obtain ⟨hu, hproj⟩ := (isGeodesicCurveOn_Icc_iff hab).mp hgeo
  have htan := hproj t ht
  rw [TauCeti.PDE.boundaryTangentialProj_apply, sub_eq_zero] at htan
  rw [htan, inner_boundaryOutwardUnitNormal_derivWithin_derivWithin hab hu ht, neg_smul]

end CurvesAndGeodesics

/-! ### Non-Vacuity and Sharpness Witnesses on the Euclidean Unit Sphere -/

section SphereWitnesses

private theorem frontier_unitBall_eq_sphere {n : ℕ} (hn : 2 ≤ n) :
    frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h⟩
  exact frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero

private theorem boundaryOutwardUnitNormal_unitBall {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TauCeti.PDE.boundaryOutwardUnitNormal (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) x = x := by
  have hint : interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    TauCeti.PDE.interior_closedBall_eq_ball (by omega) 0 zero_lt_one
  rw [← hint, TauCeti.PDE.boundaryOutwardUnitNormal_interior,
    TauCeti.PDE.boundaryOutwardUnitNormal_closedBall hn zero_lt_one hx, inv_one, sub_zero, one_smul]

/-- Equatorial great-circle curve `t ↦ cos t • e₀ + sin t • e₁` on the boundary of the unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` (`2 ≤ n`). -/
def unitBallEquatorialArc {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    SmoothBoundaryHypersurface hn
      (TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one) where
  val := Real.cos t • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    Real.sin t • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  mem_frontier := by
    rw [frontier_unitBall_eq_sphere hn, mem_sphere_zero_iff_norm]
    have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
    set v : EuclideanSpace ℝ (Fin n) :=
      Real.cos t • EuclideanSpace.single i₀ (1 : ℝ) +
        Real.sin t • EuclideanSpace.single i₁ (1 : ℝ)
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      have hi0 : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      have hi1 : ‖EuclideanSpace.single i₁ (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hon.2 hi, hon.2 hi.symm, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs,
        hi0, hi1, mul_one, mul_zero, add_zero, zero_add]
      exact Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg v]

@[simp, grind =]
theorem unitBallEquatorialArc_val {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (unitBallEquatorialArc hn t).val =
      Real.cos t • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        Real.sin t • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  rfl

/-- Non-vacuity witness: every equatorial great-circle arc on `∂B(0, 1) ⊆ ℝⁿ` (`n ≥ 2`) is an
intrinsic geodesic on `[a, b]` (`a < b`). -/
theorem isGeodesicCurveOn_unitBallEquatorialArc {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hab : a < b) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin (n - 1) → ℝ)
      (unitBallEquatorialArc hn) (Set.Icc a b) := by
  rw [isGeodesicCurveOn_Icc_iff hab]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  set u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
  have hu_eq : SmoothBoundaryHypersurface.val ∘ unitBallEquatorialArc hn = u := rfl
  rw [hu_eq]
  have hu_cd : ContDiff ℝ ∞ u :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hdu : ∀ t, HasDerivAt u (-Real.sin t • e₀ + Real.cos t • e₁) t := fun t ↦
    ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
  have hddu : ∀ t, HasDerivAt (fun r ↦ -Real.sin r • e₀ + Real.cos r • e₁) (-(u t)) t := fun t ↦ by
    convert (((Real.hasDerivAt_sin t).neg.smul_const e₀).add
      ((Real.hasDerivAt_cos t).smul_const e₁)) using 1
    simp [u, neg_smul, add_comm]
  refine ⟨(hu_cd.of_le (by simp)).contDiffOn, fun t ht ↦ ?_⟩
  have h1_on : EqOn (derivWithin u (Set.Icc a b))
      (fun r ↦ -Real.sin r • e₀ + Real.cos r • e₁) (Set.Icc a b) := fun r hr ↦
    (hdu r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab r hr)
  have h2 : derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t = -(u t) :=
    (((hddu t).hasDerivWithinAt).congr h1_on (h1_on ht)).derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [h2, map_neg, neg_eq_zero]
  have hsph :
      (unitBallEquatorialArc hn t).val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [← frontier_unitBall_eq_sphere hn]; exact (unitBallEquatorialArc hn t).mem_frontier
  have hN := boundaryOutwardUnitNormal_unitBall hn hsph
  have hxfr_int : (unitBallEquatorialArc hn t).val ∈
      frontier (interior (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [isOpen_ball.interior_eq]; exact (unitBallEquatorialArc hn t).mem_frontier
  have hΩ_int : TauCeti.PDE.IsSmoothBoundedDomain
      (interior (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [isOpen_ball.interior_eq]
    exact TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one
  change TauCeti.PDE.boundaryTangentialProj _
    (unitBallEquatorialArc hn t).val (unitBallEquatorialArc hn t).val = 0
  nth_rw 2 [← hN]
  exact TauCeti.PDE.boundaryTangentialProj_outwardUnitNormal hn hΩ_int hxfr_int

/-- Non-equatorial latitude circle `t ↦ (1 / √2) • (cos t • e₀ + sin t • e₁ + e₂)` at latitude
`π / 4` on the unit sphere `∂B(0, 1) ⊆ ℝ³`. -/
def unitBallLatitudeArc (t : ℝ) :
    SmoothBoundaryHypersurface (by decide : 2 ≤ 3)
      (TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one) where
  val := (Real.sqrt 2)⁻¹ • (Real.cos t • EuclideanSpace.single 0 (1 : ℝ) +
    Real.sin t • EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ))
  mem_frontier := by
    rw [frontier_unitBall_eq_sphere (by decide), mem_sphere_zero_iff_norm]
    have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    have he₂ : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
    set w : EuclideanSpace ℝ (Fin 3) := Real.cos t • e₀ + Real.sin t • e₁ + e₂
    have hw_sq : ‖w‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        e₀, e₁, e₂, hon.2 (by decide : (0 : Fin 3) ≠ 1), hon.2 (by decide : (1 : Fin 3) ≠ 0),
        hon.2 (by decide : (0 : Fin 3) ≠ 2), hon.2 (by decide : (2 : Fin 3) ≠ 0),
        hon.2 (by decide : (1 : Fin 3) ≠ 2), hon.2 (by decide : (2 : Fin 3) ≠ 1),
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs,
        he₀, he₁, he₂, one_pow, mul_one, mul_zero, add_zero, zero_add]
      have hcs := Real.cos_sq_add_sin_sq t
      linarith
    have hsq : ‖(Real.sqrt 2)⁻¹ • w‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hw_sq]
      norm_num
    nlinarith [norm_nonneg ((Real.sqrt 2)⁻¹ • w)]

@[simp, grind =]
theorem unitBallLatitudeArc_val (t : ℝ) :
    (unitBallLatitudeArc t).val =
      (Real.sqrt 2)⁻¹ • (Real.cos t • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin t • EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ)) := by
  rfl

/-- Sharpness witness: the non-equatorial latitude circle `unitBallLatitudeArc` on `∂B(0, 1) ⊆ ℝ³`
is NOT an intrinsic geodesic on any nondegenerate interval `[a, b]` (`a < b`). -/
theorem not_isGeodesicCurveOn_unitBallLatitudeArc {a b : ℝ} (hab : a < b) :
    ¬ TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, Fin (3 - 1) → ℝ)
        unitBallLatitudeArc (Set.Icc a b) := by
  intro hgeo
  obtain ⟨_, hproj⟩ := (isGeodesicCurveOn_Icc_iff hab).mp hgeo
  have hproj_a := hproj a (Set.left_mem_Icc.mpr hab.le)
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  set u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ (Real.sqrt 2)⁻¹ • (Real.cos t • e₀ + Real.sin t • e₁ + e₂)
  have hu_eq : SmoothBoundaryHypersurface.val ∘ unitBallLatitudeArc = u := rfl
  rw [hu_eq] at hproj_a
  have hdu : ∀ t, HasDerivAt u
      ((Real.sqrt 2)⁻¹ • (-Real.sin t • e₀ + Real.cos t • e₁)) t := fun t ↦
    ((((Real.hasDerivAt_cos t).smul_const e₀).add
      ((Real.hasDerivAt_sin t).smul_const e₁)).add_const e₂).const_smul (Real.sqrt 2)⁻¹
  have hddu : ∀ t, HasDerivAt
      (fun r ↦ (Real.sqrt 2)⁻¹ • (-Real.sin r • e₀ + Real.cos r • e₁))
      (-((Real.sqrt 2)⁻¹ • (Real.cos t • e₀ + Real.sin t • e₁))) t := fun t ↦ by
    convert ((((Real.hasDerivAt_sin t).neg.smul_const e₀).add
      ((Real.hasDerivAt_cos t).smul_const e₁))).const_smul (Real.sqrt 2)⁻¹ using 1
    simp [neg_smul, smul_add, add_comm]
  have h1_on : EqOn (derivWithin u (Set.Icc a b))
      (fun r ↦ (Real.sqrt 2)⁻¹ • (-Real.sin r • e₀ + Real.cos r • e₁)) (Set.Icc a b) :=
    fun r hr ↦ (hdu r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab r hr)
  have h2 : derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) a =
      -((Real.sqrt 2)⁻¹ • (Real.cos a • e₀ + Real.sin a • e₁)) :=
    (((hddu a).hasDerivWithinAt).congr h1_on
      (h1_on (Set.left_mem_Icc.mpr hab.le))).derivWithin
      (uniqueDiffOn_Icc hab a (Set.left_mem_Icc.mpr hab.le))
  have hsph : (unitBallLatitudeArc a).val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [← frontier_unitBall_eq_sphere (by decide)]
    exact (unitBallLatitudeArc a).mem_frontier
  have hN := boundaryOutwardUnitNormal_unitBall (by decide : 2 ≤ 3) hsph
  rw [h2, TauCeti.PDE.boundaryTangentialProj_apply, hN] at hproj_a
  have hcoord : ⟪e₂, -((Real.sqrt 2)⁻¹ • (Real.cos a • e₀ + Real.sin a • e₁)) -
      ⟪(unitBallLatitudeArc a).val,
        -((Real.sqrt 2)⁻¹ • (Real.cos a • e₀ + Real.sin a • e₁))⟫_ℝ •
          (unitBallLatitudeArc a).val⟫_ℝ = 0 := by
    rw [hproj_a, inner_zero_right]
  rw [unitBallLatitudeArc_val] at hcoord
  simp only [inner_sub_right, inner_neg_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, e₀, e₁, e₂,
    hon.2 (by decide : (0 : Fin 3) ≠ 1), hon.2 (by decide : (1 : Fin 3) ≠ 0),
    hon.2 (by decide : (2 : Fin 3) ≠ 0), hon.2 (by decide : (2 : Fin 3) ≠ 1),
    real_inner_self_eq_norm_sq, he₀, he₁, he₂, one_pow, mul_one, mul_zero, add_zero, zero_add]
    at hcoord
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hcs := Real.cos_sq_add_sin_sq a
  have hsqrt_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hmul : ((Real.sqrt 2)⁻¹ * (Real.cos a * ((Real.sqrt 2)⁻¹ * Real.cos a) +
      Real.sin a * ((Real.sqrt 2)⁻¹ * Real.sin a))) * (Real.sqrt 2)⁻¹ =
      (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ := by
    calc
      ((Real.sqrt 2)⁻¹ * (Real.cos a * ((Real.sqrt 2)⁻¹ * Real.cos a) +
          Real.sin a * ((Real.sqrt 2)⁻¹ * Real.sin a))) * (Real.sqrt 2)⁻¹
          = ((Real.sqrt 2)⁻¹ ^ 2 * (Real.cos a ^ 2 + Real.sin a ^ 2)) * (Real.sqrt 2)⁻¹ := by
        ring
      _ = (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ := by rw [hsq, hcs, mul_one]
  nlinarith

end SphereWitnesses

end SmoothBoundaryHypersurface

end EuclideanGeometry
