/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryShapeNorm
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic

/-!
# Bounded Geometry on Riemannian Manifolds with Boundary

Under standard Lean axioms, this module formalizes `k`-th order bounded geometry `(BG^{k+})` on
smooth Riemannian manifolds `(M, g)` with boundary modelled on `𝓡∂ (n + 1)` and constructs an
explicit witness on the Euclidean closed unit ball `FlatClosedBall n`:

1. **Bounded geometry `(BG^{k+})` with Fermi collar and interior normal charts**
   (in `RiemannianGeometry`):
   * `RiemannianGeometry.FermiCollar`, `RiemannianGeometry.IsFermiCollar`,
     `RiemannianGeometry.isFermiCollar_iff`: `C^∞` inward normal geodesic collar
     `∂M × [0, r₀) → {p ∈ M | d_g(p, ∂M) < r₀}` realizing distance to `∂M`.
   * `RiemannianGeometry.NormalChartAt`, `RiemannianGeometry.IsNormalChartAt`,
     `RiemannianGeometry.isNormalChartAt_iff`: `C^∞` geodesic normal chart
     `B_r(0) ⊂ T_p M → B_r(p) ⊂ M` centered at an interior point `p ∈ M^\circ`.
   * `RiemannianGeometry.CurvatureDerivsBounded`, `RiemannianGeometry.curvatureDerivsBounded_iff`:
     uniform bounds on `|∇^j Rm|` (`j + 2 ≤ k`) and `|∇_⊤^j II|` (`j + 1 ≤ k`).
   * `RiemannianGeometry.IsBoundedGeometry`, `RiemannianGeometry.isBoundedGeometry_iff`,
     `RiemannianGeometry.IsBoundedGeometry.of_le`: full `(BG^{k+})` specification and order
     monotonicity.
2. **Euclidean unit ball witness**:
   * `RiemannianGeometry.isFermiCollar_flatClosedBall`: explicit Fermi collar of width `r₀ = 1 / 2`
     on `FlatClosedBall n`.
   * `RiemannianGeometry.isBoundedGeometry_flatClosedBall`: constructive proof that
     `FlatClosedBall n` satisfies `IsBoundedGeometry n (FlatClosedBall n) k` for every `n, k : ℕ`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TauCeti.Manifold
  Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

namespace RiemannianGeometry

/-! ### 1. Bounded Geometry `(BG^{k+})` with Fermi Collar and Normal Charts -/

section BoundedGeometryDef

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- A **Fermi collar** of width `r₀ > 0` along `∂M` is a `C^∞` partial diffeomorphism from
`∂M × [0, r₀)` onto the open collar `{p ∈ M | d_g(p, ∂M) < r₀}` whose normal fibers `t ↦ Φ(y, t)`
are inward-pointing unit-speed normal geodesics realizing `d_g(Φ(y, t), ∂M) = t`. -/
structure FermiCollar (r₀ : ℝ) where
  /-- The underlying `C^∞` partial diffeomorphism `∂M × [0, r₀) → M`. -/
  toPartialDiffeomorph :
    PartialDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1))
      (↥((𝓡∂ (n + 1)).boundary M) × EuclideanHalfSpace 1) M ∞
  /-- The domain of the Fermi collar is `∂M × normalIio r₀`. -/
  source_eq :
    toPartialDiffeomorph.source = Set.univ ×ˢ TauCeti.EuclideanHalfSpace.normalIio r₀
  /-- The image of the Fermi collar is the open `r₀`-neighborhood of `∂M`. -/
  target_eq :
    toPartialDiffeomorph.target =
      {p : M | ∃ y ∈ (𝓡∂ (n + 1)).boundary M,
        Manifold.riemannianEDist (𝓡∂ (n + 1)) p y < ENNReal.ofReal r₀}
  /-- At `t = 0`, the collar restricts to the boundary inclusion. -/
  boundary_zero :
    ∀ y : ↥((𝓡∂ (n + 1)).boundary M), toPartialDiffeomorph (y, 0) = y.1
  /-- Each normal ray `t ↦ Φ(y, normalRay t)` for `t ∈ [0, r₀)` is a unit-speed geodesic
  starting at `y` with inward unit velocity `-unitOutwardNormal y.2`. -/
  normal_geodesic :
    ∀ y : ↥((𝓡∂ (n + 1)).boundary M),
      IsGeodesicCurveOnFrom (𝓡∂ (n + 1))
        (fun t : ℝ ↦ toPartialDiffeomorph (y, TauCeti.EuclideanHalfSpace.normalRay t))
        (Set.Ico 0 r₀) y.1 (-unitOutwardNormal y.2)
  /-- The point `Φ(y, t)` has Riemannian distance at least `t.1 0` to every point of `∂M`. -/
  edist_boundary_ge :
    ∀ (y : ↥((𝓡∂ (n + 1)).boundary M)) (t : EuclideanHalfSpace 1),
      t ∈ TauCeti.EuclideanHalfSpace.normalIio r₀ →
        ∀ z ∈ (𝓡∂ (n + 1)).boundary M,
          ENNReal.ofReal (t.1 0) ≤
            Manifold.riemannianEDist (𝓡∂ (n + 1)) (toPartialDiffeomorph (y, t)) z
  /-- Distance from `Φ(y, t)` to its base point `y` equals `t.1 0`. -/
  edist_base :
    ∀ (y : ↥((𝓡∂ (n + 1)).boundary M)) (t : EuclideanHalfSpace 1),
      t ∈ TauCeti.EuclideanHalfSpace.normalIio r₀ →
        Manifold.riemannianEDist (𝓡∂ (n + 1)) (toPartialDiffeomorph (y, t)) y.1 =
          ENNReal.ofReal (t.1 0)

/-- Existence of a Fermi collar of width `r₀ > 0` whenever `∂M` is nonempty. -/
def IsFermiCollar (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ (((𝓡∂ (n + 1)).boundary M).Nonempty → Nonempty (FermiCollar n M r₀))

/-- A **geodesic normal chart of radius `r`** centered at an interior point `p ∈ M^\circ` is a
`C^∞` partial diffeomorphism `Φ : B_r(0) ⊂ T_p M → B_r(p) ⊂ M` with `Φ(0) = p`, `dΦ_0 = Id`,
and radial rays `t ↦ Φ(t v)` acting as geodesics with initial velocity `v`. -/
structure NormalChartAt (p : M) (r : ℝ) where
  /-- The underlying `C^∞` partial diffeomorphism `T_p M → M`. -/
  toPartialDiffeomorph :
    PartialDiffeomorph 𝓘(ℝ, TangentSpace (𝓡∂ (n + 1)) p) (𝓡∂ (n + 1))
      (TangentSpace (𝓡∂ (n + 1)) p) M ∞
  /-- The source is the open tangent ball `B_r(0)`. -/
  source_eq : toPartialDiffeomorph.source = Metric.ball 0 r
  /-- The target is the open geodesic ball `B_r(p)`. -/
  target_eq :
    toPartialDiffeomorph.target =
      {q : M | Manifold.riemannianEDist (𝓡∂ (n + 1)) p q < ENNReal.ofReal r}
  /-- The normal chart is centered at `p`. -/
  map_zero : toPartialDiffeomorph 0 = p
  /-- The differential at the origin is the canonical tangent-space identification. -/
  hasMFDerivAt_zero :
    HasMFDerivAt 𝓘(ℝ, TangentSpace (𝓡∂ (n + 1)) p) (𝓡∂ (n + 1)) toPartialDiffeomorph 0
      ((NormedSpace.fromTangentSpace (0 : TangentSpace (𝓡∂ (n + 1)) p)).toContinuousLinearMap)
  /-- Every radial segment `t ↦ Φ(t v)` inside `B_r(0)` is a geodesic leaving `p` with
  velocity `v`. -/
  radial_geodesic :
    ∀ v ∈ Metric.ball (0 : TangentSpace (𝓡∂ (n + 1)) p) r,
      IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) (fun t : ℝ ↦ toPartialDiffeomorph (t • v))
        {t : ℝ | t • v ∈ Metric.ball (0 : TangentSpace (𝓡∂ (n + 1)) p) r} p v

/-- Existence of a geodesic normal chart at `p` of radius `r`. -/
def IsNormalChartAt (p : M) (r : ℝ) : Prop :=
  0 < r ∧ Nonempty (NormalChartAt n M p r)

/-- Uniform bounds up to order `k` on the ambient curvature derivatives `|∇^j Rm|` (`j + 2 ≤ k`)
and tangential boundary second fundamental form derivatives `|∇_⊤^j II|` (`j + 1 ≤ k`). -/
def CurvatureDerivsBounded (k : ℕ) : Prop :=
  (∀ j : ℕ, j + 2 ≤ k → ∃ C : ℝ, ∀ x : M,
    Real.sqrt (riemCurvDerivNormSq (𝓡∂ (n + 1)) M j x) ≤ C) ∧
  (∀ j : ℕ, j + 1 ≤ k → ∃ Ctilde : ℝ, ∀ y : ↥((𝓡∂ (n + 1)).boundary M),
    Real.sqrt (boundarySFFDerivNormSq (n := n) (M' := M) j y) ≤ Ctilde)

/-- **Bounded geometry up to order `k`** (`(BG^{k+})`) on a smooth Riemannian manifold `(M, g)`
with boundary modelled on `𝓡∂ (n + 1)`. -/
def IsBoundedGeometry (k : ℕ) : Prop :=
  (∃ r₀ : ℝ, 0 < r₀ ∧ IsFermiCollar n M r₀ ∧
    (∀ p ∈ (𝓡∂ (n + 1)).interior M, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ y ∈ (𝓡∂ (n + 1)).boundary M,
        ENNReal.ofReal r ≤ Manifold.riemannianEDist (𝓡∂ (n + 1)) p y) →
      IsNormalChartAt n M p r)) ∧
  CurvatureDerivsBounded n M k

end BoundedGeometryDef

section BoundedGeometryAPI

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [T2Space M] in
/-- Unfolding characterization of `IsFermiCollar`. -/
theorem isFermiCollar_iff {r₀ : ℝ} :
    IsFermiCollar n M r₀ ↔
      0 < r₀ ∧ (((𝓡∂ (n + 1)).boundary M).Nonempty → Nonempty (FermiCollar n M r₀)) := by
  rw [IsFermiCollar]

omit [T2Space M] in
/-- Unfolding characterization of `IsNormalChartAt`. -/
theorem isNormalChartAt_iff {p : M} {r : ℝ} :
    IsNormalChartAt n M p r ↔ 0 < r ∧ Nonempty (NormalChartAt n M p r) := by
  rw [IsNormalChartAt]

/-- Unfolding characterization of `CurvatureDerivsBounded`. -/
theorem curvatureDerivsBounded_iff {k : ℕ} :
    CurvatureDerivsBounded n M k ↔
      (∀ j : ℕ, j + 2 ≤ k → ∃ C : ℝ, ∀ x : M,
        Real.sqrt (riemCurvDerivNormSq (𝓡∂ (n + 1)) M j x) ≤ C) ∧
      (∀ j : ℕ, j + 1 ≤ k → ∃ Ctilde : ℝ, ∀ y : ↥((𝓡∂ (n + 1)).boundary M),
        Real.sqrt (boundarySFFDerivNormSq (n := n) (M' := M) j y) ≤ Ctilde) := by
  rw [CurvatureDerivsBounded]

/-- Unfolding characterization of `IsBoundedGeometry`. -/
theorem isBoundedGeometry_iff {k : ℕ} :
    IsBoundedGeometry n M k ↔
      (∃ r₀ : ℝ, 0 < r₀ ∧ IsFermiCollar n M r₀ ∧
        (∀ p ∈ (𝓡∂ (n + 1)).interior M, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          (∀ y ∈ (𝓡∂ (n + 1)).boundary M,
            ENNReal.ofReal r ≤ Manifold.riemannianEDist (𝓡∂ (n + 1)) p y) →
          IsNormalChartAt n M p r)) ∧
      CurvatureDerivsBounded n M k := by
  rw [IsBoundedGeometry]

/-- Order monotonicity of bounded geometry: `(BG^{k+})` implies `(BG^{k'+})` for `k' ≤ k`. -/
theorem IsBoundedGeometry.of_le {k k' : ℕ} (h : IsBoundedGeometry n M k) (hle : k' ≤ k) :
    IsBoundedGeometry n M k' := by
  rcases isBoundedGeometry_iff.mp h with ⟨hr, hcurv⟩
  rcases curvatureDerivsBounded_iff.mp hcurv with ⟨hRm, hII⟩
  exact isBoundedGeometry_iff.mpr ⟨hr, curvatureDerivsBounded_iff.mpr
    ⟨fun j hj ↦ hRm j (le_trans hj hle), fun j hj ↦ hII j (le_trans hj hle)⟩⟩

end BoundedGeometryAPI

/-! ### 2. Euclidean Unit Ball Witness -/

section FlatClosedBallBoundedGeometry

private def flatClosedBallMk (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : ‖x‖ ≤ 1) :
    FlatClosedBall n :=
  TauCeti.WithMetric.toWithMetric (flatClosedBallMetric n) ⟨x, mem_closedBall_zero_iff.mpr hx⟩

@[simp]
private lemma flatClosedBallVal_mk (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : ‖x‖ ≤ 1) :
    flatClosedBallVal n (flatClosedBallMk n x hx) = x :=
  flatClosedBallVal_toWithMetric n ⟨x, mem_closedBall_zero_iff.mpr hx⟩

private lemma riemannianEDist_flatClosedBall_eq_ofReal (n : ℕ) (x y : FlatClosedBall n) :
    Manifold.riemannianEDist (𝓡∂ (n + 1)) x y =
      ENNReal.ofReal ‖flatClosedBallVal n x - flatClosedBallVal n y‖ := by
  rw [riemannianEDist_flatClosedBall_eq, edist_dist, dist_eq_norm]

private lemma contMDiffOn_normalRay_of_nonneg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {f : M → ℝ} {s : Set M} (hf : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f s)
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ 1) ∞
      (fun x ↦ TauCeti.EuclideanHalfSpace.normalRay (f x)) s := by
  intro x hx
  have hcont : ContinuousWithinAt (fun y ↦ TauCeti.EuclideanHalfSpace.normalRay (f y)) s x :=
    TauCeti.EuclideanHalfSpace.continuous_normalRay.continuousAt.comp_continuousWithinAt
      (hf.continuousOn.continuousWithinAt hx)
  rw [contMDiffWithinAt_iff]
  refine ⟨hcont, ?_⟩
  let g : M → EuclideanSpace ℝ (Fin 1) := fun y ↦ f y • EuclideanSpace.single 0 (1 : ℝ)
  have hg_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ g s :=
    hf.smul contMDiffOn_const
  have heq :
      EqOn
        ((extChartAt (𝓡∂ 1) (TauCeti.EuclideanHalfSpace.normalRay (f x)) ∘
          (fun y ↦ TauCeti.EuclideanHalfSpace.normalRay (f y))) ∘
          (extChartAt (𝓡∂ (n + 1)) x).symm)
        ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (g x) ∘ g) ∘
          (extChartAt (𝓡∂ (n + 1)) x).symm)
        ((extChartAt (𝓡∂ (n + 1)) x).symm ⁻¹' s ∩ range (𝓡∂ (n + 1))) := by
    intro z hz
    dsimp only [Function.comp_apply]
    have h0 : 0 ≤ f ((extChartAt (𝓡∂ (n + 1)) x).symm z) := hnonneg _ hz.1
    change (TauCeti.EuclideanHalfSpace.normalRay (f ((extChartAt (𝓡∂ (n + 1)) x).symm z))).1 =
      g ((extChartAt (𝓡∂ (n + 1)) x).symm z)
    ext i
    rw [Subsingleton.elim i 0]
    rw [TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left h0]
    simp [g]
  have hx_mem : extChartAt (𝓡∂ (n + 1)) x x ∈
      (extChartAt (𝓡∂ (n + 1)) x).symm ⁻¹' s ∩ range (𝓡∂ (n + 1)) := by
    refine ⟨?_, mem_range_self _⟩
    change (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x) ∈ s
    rwa [(extChartAt (𝓡∂ (n + 1)) x).left_inv (mem_extChartAt_source x)]
  exact ((contMDiffWithinAt_iff.mp (hg_md x hx)).2).congr heq (heq hx_mem)

private lemma flatClosedBall_collar_target (n : ℕ) :
    {p : FlatClosedBall n | ∃ y ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n),
        Manifold.riemannianEDist (𝓡∂ (n + 1)) p y < ENNReal.ofReal (1 / 2 : ℝ)} =
      {p : FlatClosedBall n | (1 / 2 : ℝ) < ‖flatClosedBallVal n p‖} := by
  ext p
  simp only [mem_ofPred_eq, riemannianEDist_flatClosedBall_eq_ofReal,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  constructor
  · rintro ⟨y, hy, hlt⟩
    have htri := norm_sub_norm_le (flatClosedBallVal n y) (flatClosedBallVal n p)
    rw [norm_sub_rev, (mem_boundary_flatClosedBall_iff n y).mp hy] at htri
    linarith
  · intro hp
    have hpne : flatClosedBallVal n p ≠ 0 := norm_pos_iff.mp (by linarith)
    let u := ‖flatClosedBallVal n p‖⁻¹ • flatClosedBallVal n p
    have hu1 : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpne)]
    let y := flatClosedBallMk n u hu1.le
    refine ⟨y, (mem_boundary_flatClosedBall_iff n y).mpr (by simpa [y] using hu1), ?_⟩
    have hdiff : flatClosedBallVal n p - flatClosedBallVal n y =
        (‖flatClosedBallVal n p‖ - 1) • u := by
      have hmul : (‖flatClosedBallVal n p‖ - 1) * ‖flatClosedBallVal n p‖⁻¹ =
          1 - ‖flatClosedBallVal n p‖⁻¹ := by
        field_simp [norm_ne_zero_iff.mpr hpne]
      rw [show flatClosedBallVal n y = u from flatClosedBallVal_mk n u hu1.le]
      simp only [u, smul_smul, hmul, sub_smul, one_smul]
    rw [hdiff, norm_smul, hu1, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (norm_flatClosedBallVal_le n p)), neg_sub]
    linarith

private lemma isGeodesicCurveOnFrom_flatClosedBall_line {n : ℕ}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s) (p : FlatClosedBall n)
    (v : TangentSpace (𝓡∂ (n + 1)) p) {γ : ℝ → FlatClosedBall n}
    (hγ_md : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) 2 γ s)
    (hγ_eq : ∀ t ∈ s, flatClosedBallVal n (γ t) =
      flatClosedBallVal n p +
        t • NormedSpace.fromTangentSpace (flatClosedBallVal n p)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) p v)) :
    IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let hloc := isLocalRiemannianIsometry_flatClosedBallVal n
  let w : E := NormedSpace.fromTangentSpace (flatClosedBallVal n p)
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) p v)
  have hgeo : IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s :=
    (hloc.isGeodesicCurveOn_comp_iff hγ_md).mp
      (((isGeodesicCurveOnFrom_add_smul (flatClosedBallVal n p) w).isGeodesicCurveOn.mono hs
        (Set.subset_univ _)).congr (fun t ht ↦ hγ_eq t ht))
  have hγ0 : γ 0 = p := (flatClosedBallVal_injective n) (by simpa using hγ_eq 0 h0)
  have hderiv_comp : HasDerivWithinAt (flatClosedBallVal n ∘ γ) w s 0 := by
    have h1 := (((hasDerivWithinAt_id (0 : ℝ) s).smul_const w).const_add
      (flatClosedBallVal n p)).congr (fun t ht ↦ hγ_eq t ht) (by simpa using hγ_eq 0 h0)
    rwa [one_smul] at h1
  have hmf_comp := hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr hderiv_comp.hasFDerivWithinAt
  have hchain :=
    (hloc.contMDiff.mdifferentiable (by simp) (γ 0)).hasMFDerivAt.comp_hasMFDerivWithinAt 0
      (hgeo.mdifferentiableOn 0 h0).hasMFDerivWithinAt
  have hs0 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hs 0 h0)
  have heq_w : NormedSpace.fromTangentSpace (flatClosedBallVal n (γ 0))
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) (γ 0)
        (curveVelocityWithin (𝓡∂ (n + 1)) γ s 0)) = w := by
    have hmf_eq := (hchain.mfderivWithin hs0).symm.trans (hmf_comp.mfderivWithin hs0)
    have h1 := ContinuousLinearMap.ext_iff.mp hmf_eq 1
    rw [curveVelocityWithin_apply, NormedSpace.fromTangentSpace_apply]
    have hw1 : (ContinuousLinearMap.toSpanSingleton ℝ w) (1 : ℝ) = w := by
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact h1.trans hw1
  have hvel : curveVelocityWithin (𝓡∂ (n + 1)) γ s 0 =
      cast (congrArg (TangentSpace (𝓡∂ (n + 1))) hγ0.symm) v := by
    apply (hloc.isInvertible_mfderiv (γ 0)).injective
    apply (NormedSpace.fromTangentSpace (flatClosedBallVal n (γ 0))).injective
    rw [heq_w]; cases hγ0; rfl
  have hvel_heq : HEq (curveVelocityWithin (𝓡∂ (n + 1)) γ s 0) v := by
    rw [hvel]; exact cast_heq (congrArg (TangentSpace (𝓡∂ (n + 1))) hγ0.symm) v
  exact ⟨hgeo, h0, TotalSpace.ext hγ0 hvel_heq⟩

private def flatClosedBallFermiCollar (n : ℕ) :
    FermiCollar n (FlatClosedBall n) (1 / 2 : ℝ) :=
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let B := ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))
  have _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcont_val : Continuous (flatClosedBallVal n) :=
    (contMDiff_flatClosedBallVal n (k := 0)).continuous
  let toFunBall (q : B × EuclideanHalfSpace 1) : Metric.closedBall (0 : E) 1 :=
    if h : (1 / 2 : ℝ) < 1 - q.2.1 0 ∧ 1 - q.2.1 0 ≤ 1 then
      ⟨(1 - q.2.1 0) • flatClosedBallVal n q.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, (mem_boundary_flatClosedBall_iff n q.1.1).mp q.1.2,
          mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1])]
        exact h.2⟩
    else ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let toFun (q : B × EuclideanHalfSpace 1) : FlatClosedBall n :=
    TauCeti.WithMetric.toWithMetric (flatClosedBallMetric n) (toFunBall q)
  let invFunBall (p : FlatClosedBall n) : Metric.closedBall (0 : E) 1 :=
    if h : (1 / 2 : ℝ) < ‖flatClosedBallVal n p‖ then
      have hpne : flatClosedBallVal n p ≠ 0 := norm_pos_iff.mp (by linarith)
      ⟨‖flatClosedBallVal n p‖⁻¹ • flatClosedBallVal n p, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpne)]⟩
    else ⟨PiLp.single 2 (0 : Fin (n + 1)) (1 : ℝ),
      mem_closedBall_zero_iff.mpr (by rw [PiLp.norm_single, norm_one])⟩
  let invFun (p : FlatClosedBall n) : B × EuclideanHalfSpace 1 :=
    let y0 : FlatClosedBall n :=
      TauCeti.WithMetric.toWithMetric (flatClosedBallMetric n) (invFunBall p)
    have hy0 : y0 ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) := by
      rw [mem_boundary_flatClosedBall_iff, flatClosedBallVal_toWithMetric]
      dsimp only [invFunBall]
      split_ifs with h
      · have hpne : flatClosedBallVal n p ≠ 0 := norm_pos_iff.mp (by linarith)
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpne)]
      · rw [PiLp.norm_single, norm_one]
    (⟨y0, hy0⟩, TauCeti.EuclideanHalfSpace.normalRay (1 - ‖flatClosedBallVal n p‖))
  have htoFun_val (y : B) (t : EuclideanHalfSpace 1)
      (ht : t ∈ TauCeti.EuclideanHalfSpace.normalIio (1 / 2 : ℝ)) :
      flatClosedBallVal n (toFun (y, t)) = (1 - t.1 0) • flatClosedBallVal n y.1 := by
    have hcond : (1 / 2 : ℝ) < 1 - t.1 0 ∧ 1 - t.1 0 ≤ 1 :=
      ⟨by linarith [TauCeti.EuclideanHalfSpace.mem_normalIio.mp ht], by linarith [t.2]⟩
    dsimp only [toFun]
    rw [flatClosedBallVal_toWithMetric]
    dsimp only [toFunBall]
    split_ifs with h
    · rfl
    · exact absurd hcond h
  have htoFun_norm (y : B) (t : EuclideanHalfSpace 1)
      (ht : t ∈ TauCeti.EuclideanHalfSpace.normalIio (1 / 2 : ℝ)) :
      ‖flatClosedBallVal n (toFun (y, t))‖ = 1 - t.1 0 := by
    have ht' : t.1 0 < 1 / 2 := TauCeti.EuclideanHalfSpace.mem_normalIio.mp ht
    rw [htoFun_val y t ht, norm_smul, (mem_boundary_flatClosedBall_iff n y.1).mp y.2, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  { toPartialDiffeomorph :=
      { toFun := toFun
        invFun := invFun
        source := Set.univ ×ˢ TauCeti.EuclideanHalfSpace.normalIio (1 / 2 : ℝ)
        target := {p : FlatClosedBall n | ∃ y ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n),
          Manifold.riemannianEDist (𝓡∂ (n + 1)) p y < ENNReal.ofReal (1 / 2 : ℝ)}
        map_source' := by
          rintro ⟨y, t⟩ ⟨-, ht⟩
          rw [flatClosedBall_collar_target, mem_ofPred_eq, htoFun_norm y t ht]
          linarith [TauCeti.EuclideanHalfSpace.mem_normalIio.mp ht]
        map_target' := by
          intro p hp
          rw [flatClosedBall_collar_target] at hp
          simp only [invFun, mem_prod, mem_univ, true_and, TauCeti.EuclideanHalfSpace.mem_normalIio,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
            max_eq_left (sub_nonneg.mpr (norm_flatClosedBallVal_le n p))]
          linarith [show (1 / 2 : ℝ) < ‖flatClosedBallVal n p‖ from hp]
        left_inv' := by
          rintro ⟨y, t⟩ ⟨-, ht⟩
          have hnorm := htoFun_norm y t ht
          have ht' : t.1 0 < 1 / 2 := TauCeti.EuclideanHalfSpace.mem_normalIio.mp ht
          have hp' : (1 / 2 : ℝ) < ‖flatClosedBallVal n (toFun (y, t))‖ := by linarith
          apply Prod.ext
          · refine Subtype.ext ((flatClosedBallVal_injective n) ?_)
            change flatClosedBallVal n (TauCeti.WithMetric.toWithMetric
              (flatClosedBallMetric n) (invFunBall (toFun (y, t)))) = flatClosedBallVal n y.1
            rw [flatClosedBallVal_toWithMetric]
            dsimp only [invFunBall]
            split_ifs
            dsimp only
            rw [hnorm, htoFun_val y t ht, smul_smul,
              inv_mul_cancel₀ (by linarith : 1 - t.1 0 ≠ 0), one_smul]
          · change TauCeti.EuclideanHalfSpace.normalRay
              (1 - ‖flatClosedBallVal n (toFun (y, t))‖) = t
            rw [hnorm, sub_sub_cancel, TauCeti.EuclideanHalfSpace.normalRay_normalCoord]
        right_inv' := by
          intro p hp
          rw [flatClosedBall_collar_target] at hp
          have hp_lt : (1 / 2 : ℝ) < ‖flatClosedBallVal n p‖ := hp
          have hpne : flatClosedBallVal n p ≠ 0 := norm_pos_iff.mp (by linarith)
          have hray : (TauCeti.EuclideanHalfSpace.normalRay (1 - ‖flatClosedBallVal n p‖)).1 0 =
              1 - ‖flatClosedBallVal n p‖ := by
            rw [TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
              max_eq_left (sub_nonneg.mpr (norm_flatClosedBallVal_le n p))]
          have hcond : (1 / 2 : ℝ) < 1 - (1 - ‖flatClosedBallVal n p‖) ∧
              1 - (1 - ‖flatClosedBallVal n p‖) ≤ 1 := by
            constructor <;> linarith [norm_flatClosedBallVal_le n p]
          apply (flatClosedBallVal_injective n)
          change flatClosedBallVal n (TauCeti.WithMetric.toWithMetric (flatClosedBallMetric n)
            (toFunBall (invFun p))) = flatClosedBallVal n p
          rw [flatClosedBallVal_toWithMetric]
          have hinv_val : flatClosedBallVal n (invFun p).1.1 =
              ‖flatClosedBallVal n p‖⁻¹ • flatClosedBallVal n p := by
            change flatClosedBallVal n (TauCeti.WithMetric.toWithMetric
              (flatClosedBallMetric n) (invFunBall p)) = _
            rw [flatClosedBallVal_toWithMetric]
            dsimp only [invFunBall]
            split_ifs
            rfl
          have hinv_snd : ((invFun p).2).1 0 = 1 - ‖flatClosedBallVal n p‖ := hray
          dsimp only [toFunBall]
          split_ifs with h
          · dsimp only
            rw [hinv_snd, hinv_val, sub_sub_cancel, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr hpne), one_smul]
          · rw [hinv_snd] at h; exact absurd hcond h
        open_source := isOpen_univ.prod (TauCeti.EuclideanHalfSpace.isOpen_normalIio _)
        open_target := by
          rw [flatClosedBall_collar_target]
          exact isOpen_lt continuous_const hcont_val.norm
        contMDiffOn_toFun := by
          refine (TauCeti.WithMetric.contMDiff_toWithMetric
            (g := flatClosedBallMetric n)).comp_contMDiffOn (f := toFunBall) ?_
          rw [TauCeti.contMDiffOn_iff_comp_subtypeVal_closedBall]
          have hcoord : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : EuclideanHalfSpace 1 ↦ t.1 0) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff
          have hval : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞
              (fun q : B × EuclideanHalfSpace 1 ↦ (1 - q.2.1 0) • flatClosedBallVal n q.1.1) :=
            (contMDiff_const.sub (hcoord.comp contMDiff_snd)).smul
              ((contMDiff_flatClosedBallVal n).comp
                ((contMDiff_boundaryInclusion (by simp)).comp contMDiff_fst))
          refine hval.contMDiffOn.congr ?_
          rintro ⟨y, t⟩ ⟨-, ht⟩
          have hcond : (1 / 2 : ℝ) < 1 - t.1 0 ∧ 1 - t.1 0 ≤ 1 :=
            ⟨by linarith [TauCeti.EuclideanHalfSpace.mem_normalIio.mp ht], by linarith [t.2]⟩
          dsimp only [Function.comp_apply, toFunBall]
          split_ifs with h
          · rfl
          · exact absurd hcond h
        contMDiffOn_invFun := by
          rw [flatClosedBall_collar_target]
          let T := {p : FlatClosedBall n | (1 / 2 : ℝ) < ‖flatClosedBallVal n p‖}
          have hnorm : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
              (fun p : FlatClosedBall n ↦ ‖flatClosedBallVal n p‖) T := fun p hp ↦
            ((contDiffAt_norm ℝ
              (norm_pos_iff.mp (by linarith [show (1 / 2 : ℝ) < _ from hp]))).contMDiffAt.comp
              p ((contMDiff_flatClosedBallVal n) p)).contMDiffWithinAt
          have hunit : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞
              (fun p : FlatClosedBall n ↦ ‖flatClosedBallVal n p‖⁻¹ • flatClosedBallVal n p) T := by
            intro p hp
            have hxne : flatClosedBallVal n p ≠ 0 :=
              norm_pos_iff.mp (by linarith [show (1 / 2 : ℝ) < _ from hp])
            have hinv : ContDiffAt ℝ ∞ (fun z : E ↦ ‖z‖⁻¹ • z) (flatClosedBallVal n p) :=
              ((contDiffAt_norm ℝ hxne).inv (norm_ne_zero_iff.mpr hxne)).smul contDiffAt_id
            exact (hinv.contMDiffAt.comp p ((contMDiff_flatClosedBallVal n) p)).contMDiffWithinAt
          have hfst : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ (fun p ↦ (invFun p).1) T := by
            intro p hp
            refine (TauCeti.contMDiffWithinAt_iff_comp_subtypeVal_boundary
              (n := n) (M := FlatClosedBall n)).mpr ?_
            refine (TauCeti.WithMetric.contMDiff_toWithMetric
              (g := flatClosedBallMetric n)).contMDiffAt.comp_contMDiffWithinAt p ?_
            rw [TauCeti.contMDiffWithinAt_iff_comp_subtypeVal_closedBall]
            exact (hunit p hp).congr
              (fun q hq ↦ by
                dsimp only [Function.comp_apply, invFunBall]
                split_ifs with h
                · rfl
                · exact absurd (show (1 / 2 : ℝ) < _ from hq) h)
              (by
                dsimp only [Function.comp_apply, invFunBall]
                split_ifs with h
                · rfl
                · exact absurd (show (1 / 2 : ℝ) < _ from hp) h)
          have hsnd : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ 1) ∞ (fun p ↦ (invFun p).2) T :=
            contMDiffOn_normalRay_of_nonneg (contMDiffOn_const.sub hnorm)
              (fun p _ ↦ sub_nonneg.mpr (norm_flatClosedBallVal_le n p))
          exact hfst.prodMk hsnd }
    source_eq := rfl
    target_eq := rfl
    boundary_zero := by
      intro y
      have h0 : (0 : EuclideanHalfSpace 1) ∈ TauCeti.EuclideanHalfSpace.normalIio (1 / 2 : ℝ) :=
        TauCeti.EuclideanHalfSpace.zero_mem_normalIio (by norm_num)
      apply (flatClosedBallVal_injective n)
      have hv := htoFun_val y 0 h0
      simpa using hv
    normal_geodesic := by
      intro y
      refine isGeodesicCurveOnFrom_flatClosedBall_line (uniqueDiffOn_Ico (0 : ℝ) (1 / 2))
        ⟨le_rfl, by norm_num⟩ y.1 (-unitOutwardNormal y.2) ?_ ?_
      · refine (TauCeti.WithMetric.contMDiff_toWithMetric
          (g := flatClosedBallMetric n)).comp_contMDiffOn ?_
        rw [TauCeti.contMDiffOn_iff_comp_subtypeVal_closedBall]
        have haff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2
            (fun t : ℝ ↦ (1 - t) • flatClosedBallVal n y.1) (Set.Ico 0 (1 / 2)) :=
          ((contMDiff_const.sub contMDiff_id).smul contMDiff_const).contMDiffOn
        refine haff.congr fun t ht ↦ ?_
        have hray : (TauCeti.EuclideanHalfSpace.normalRay t).1 0 = t := by
          rw [TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
        have hcond : (1 / 2 : ℝ) < 1 - (TauCeti.EuclideanHalfSpace.normalRay t).1 0 ∧
            1 - (TauCeti.EuclideanHalfSpace.normalRay t).1 0 ≤ 1 := by
          rw [hray]; constructor <;> linarith [ht.1, ht.2]
        dsimp only [Function.comp_apply, toFunBall]
        split_ifs with h
        · dsimp only; rw [hray]
        · exact absurd hcond h
      · intro t ht
        have hmem : TauCeti.EuclideanHalfSpace.normalRay t ∈
            TauCeti.EuclideanHalfSpace.normalIio (1 / 2 : ℝ) := by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIio,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
          exact ht.2
        have hv := htoFun_val y _ hmem
        rw [TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1] at hv
        have hout := fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal y.2
        change flatClosedBallVal n (toFun (y, TauCeti.EuclideanHalfSpace.normalRay t)) = _
        rw [hv, map_neg, map_neg, smul_neg, hout, sub_smul, one_smul, sub_eq_add_neg]
    edist_boundary_ge := by
      intro y t ht z hz
      rw [riemannianEDist_flatClosedBall_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri := norm_sub_norm_le (flatClosedBallVal n z) (flatClosedBallVal n (toFun (y, t)))
      rw [(mem_boundary_flatClosedBall_iff n z).mp hz, htoFun_norm y t ht, norm_sub_rev] at htri
      linarith
    edist_base := by
      intro y t ht
      rw [riemannianEDist_flatClosedBall_eq_ofReal]
      congr 1
      have hy1 : ‖flatClosedBallVal n y.1‖ = 1 := (mem_boundary_flatClosedBall_iff n y.1).mp y.2
      change ‖flatClosedBallVal n (toFun (y, t)) - flatClosedBallVal n y.1‖ = t.1 0
      rw [htoFun_val y t ht,
        show (1 - t.1 0) • flatClosedBallVal n y.1 - flatClosedBallVal n y.1 =
          (-t.1 0) • flatClosedBallVal n y.1 by rw [sub_smul, one_smul]; simp,
        norm_smul, hy1, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg t.2] }

/-- Constructive Fermi collar witness on `FlatClosedBall n` with collar radius `r₀ = 1 / 2`. -/
theorem isFermiCollar_flatClosedBall (n : ℕ) :
    IsFermiCollar n (FlatClosedBall n) (1 / 2 : ℝ) :=
  isFermiCollar_iff.mpr ⟨by norm_num, fun _ ↦ ⟨flatClosedBallFermiCollar n⟩⟩

private lemma hasMFDerivAt_zero_of_radial_geodesic {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    {p : M} {r : ℝ} (hr0 : 0 < r)
    {toFun : TangentSpace (𝓡∂ (n + 1)) p → M}
    (htoFun_md : ContMDiffOn 𝓘(ℝ, TangentSpace (𝓡∂ (n + 1)) p) (𝓡∂ (n + 1)) ∞ toFun
      (Metric.ball 0 r))
    (hradial : ∀ v : TangentSpace (𝓡∂ (n + 1)) p,
      IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) (fun t : ℝ ↦ toFun (t • v))
        {t : ℝ | t • v ∈ Metric.ball (0 : TangentSpace (𝓡∂ (n + 1)) p) r} p v) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace (𝓡∂ (n + 1)) p) (𝓡∂ (n + 1)) toFun 0
      ((NormedSpace.fromTangentSpace (0 : TangentSpace (𝓡∂ (n + 1)) p)).toContinuousLinearMap) := by
  let V := TangentSpace (𝓡∂ (n + 1)) p
  have hd : MDifferentiableAt 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun 0 :=
    (htoFun_md.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).mdifferentiableAt (by simp)
  have happly (v : V) : mfderiv 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun 0 v = v := by
    have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t : ℝ ↦ t • v) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt
      rw [one_smul] at h
      exact hasMFDerivAt_iff_hasFDerivAt.2 h
    have hexp : HasMFDerivAt 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun ((0 : ℝ) • v)
        (mfderiv 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun 0) := by
      rw [zero_smul]; exact hd.hasMFDerivAt
    let s := {t : ℝ | t • v ∈ Metric.ball (0 : V) r}
    have hs_open : IsOpen s := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
    have h0s : (0 : ℝ) ∈ s := by
      change (0 : ℝ) • v ∈ Metric.ball (0 : V) r
      rw [zero_smul]
      exact Metric.mem_ball_self hr0
    have hgeo := (hradial v).hasMFDerivAt_zero (hs_open.mem_nhds h0s)
    have h1 := ((hexp.comp 0 hray).mfderiv).symm.trans hgeo.mfderiv
    have hv : ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 = v := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    have hcomp :
        (mfderiv 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun 0 ∘L (1 : ℝ →L[ℝ] ℝ).smulRight v) 1 =
          mfderiv 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun 0 v := by
      rw [ContinuousLinearMap.comp_apply]
      exact congrArg _ hv
    exact hcomp.symm.trans ((DFunLike.congr_fun h1 (1 : ℝ)).trans hv)
  have hmf : mfderiv 𝓘(ℝ, V) (𝓡∂ (n + 1)) toFun 0 =
      (NormedSpace.fromTangentSpace (0 : V)).toContinuousLinearMap := by
    ext v
    exact (happly v).trans (NormedSpace.fromTangentSpace_apply (0 : V) v).symm
  rw [← hmf]
  exact hd.hasMFDerivAt

private def flatClosedBallTangentEquiv {n : ℕ} (p : FlatClosedBall n) :
    TangentSpace (𝓡∂ (n + 1)) p ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((isLocalRiemannianIsometry_flatClosedBallVal n).isInvertible_mfderiv p).choose.trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (flatClosedBallVal n p))

private lemma flatClosedBallTangentEquiv_apply {n : ℕ} (p : FlatClosedBall n)
    (v : TangentSpace (𝓡∂ (n + 1)) p) :
    flatClosedBallTangentEquiv p v =
      NormedSpace.fromTangentSpace (flatClosedBallVal n p)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) p v) := by
  let hloc := isLocalRiemannianIsometry_flatClosedBallVal n
  have he := (hloc.isInvertible_mfderiv p).choose_spec
  exact congrArg (NormedSpace.fromTangentSpace (flatClosedBallVal n p))
    (ContinuousLinearMap.ext_iff.mp he v)

private lemma norm_flatClosedBallTangentEquiv {n : ℕ} (p : FlatClosedBall n)
    (v : TangentSpace (𝓡∂ (n + 1)) p) :
    ‖flatClosedBallTangentEquiv p v‖ = ‖v‖ := by
  have hsq : ‖flatClosedBallTangentEquiv p v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      flatClosedBallTangentEquiv_apply, NormedSpace.fromTangentSpace_apply]
    exact (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv p v v
  nlinarith [norm_nonneg (flatClosedBallTangentEquiv p v), norm_nonneg v]

private lemma norm_flatClosedBallTangentEquiv_symm {n : ℕ} (p : FlatClosedBall n)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(flatClosedBallTangentEquiv p).symm w‖ = ‖w‖ := by
  simpa using (norm_flatClosedBallTangentEquiv p ((flatClosedBallTangentEquiv p).symm w)).symm

private def flatClosedBallNormalChart {n : ℕ} (p : FlatClosedBall n)
    {r : ℝ} (hr0 : 0 < r) (hpr : ‖flatClosedBallVal n p‖ + r ≤ 1) :
    NormalChartAt n (FlatClosedBall n) p r :=
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let V := TangentSpace (𝓡∂ (n + 1)) p
  have _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcont_val : Continuous (flatClosedBallVal n) :=
    (contMDiff_flatClosedBallVal n (k := 0)).continuous
  let A : V ≃L[ℝ] E := flatClosedBallTangentEquiv p
  let toFunBall (v : V) : Metric.closedBall (0 : E) 1 :=
    if h : ‖v‖ < r then
      ⟨flatClosedBallVal n p + A v, mem_closedBall_zero_iff.mpr (by
        have hlt := norm_add_le (flatClosedBallVal n p) (A v)
        rw [norm_flatClosedBallTangentEquiv] at hlt; linarith)⟩
    else ⟨flatClosedBallVal n p, mem_closedBall_zero_iff.mpr (norm_flatClosedBallVal_le n p)⟩
  let toFun (v : V) : FlatClosedBall n :=
    TauCeti.WithMetric.toWithMetric (flatClosedBallMetric n) (toFunBall v)
  let invFun (q : FlatClosedBall n) : V := A.symm (flatClosedBallVal n q - flatClosedBallVal n p)
  have htoFun_ball (v : V) (hv : ‖v‖ < r) :
      flatClosedBallVal n (toFun v) = flatClosedBallVal n p + A v := by
    dsimp only [toFun]
    rw [flatClosedBallVal_toWithMetric]
    dsimp only [toFunBall]
    split_ifs
    rfl
  have htoFun_md : ContMDiffOn 𝓘(ℝ, V) (𝓡∂ (n + 1)) ∞ toFun (Metric.ball 0 r) := by
    refine (TauCeti.WithMetric.contMDiff_toWithMetric
      (g := flatClosedBallMetric n)).comp_contMDiffOn (f := toFunBall) ?_
    rw [TauCeti.contMDiffOn_iff_comp_subtypeVal_closedBall]
    refine ((contDiff_const (c := flatClosedBallVal n p)).add
      A.contDiff).contMDiff.contMDiffOn.congr fun v hv ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hv
    dsimp only [Function.comp_apply, toFunBall]
    split_ifs with h
    · rfl
    · exact absurd hv h
  have hradial : ∀ v : V,
      IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) (fun t : ℝ ↦ toFun (t • v))
        {t : ℝ | t • v ∈ Metric.ball (0 : V) r} p v := fun v ↦ by
    let s := {t : ℝ | t • v ∈ Metric.ball (0 : V) r}
    have hs_open : IsOpen s := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
    have h0s : (0 : ℝ) ∈ s := by
      change (0 : ℝ) • v ∈ Metric.ball (0 : V) r
      rw [zero_smul]
      exact Metric.mem_ball_self hr0
    refine isGeodesicCurveOnFrom_flatClosedBall_line hs_open.uniqueDiffOn h0s p v ?_ ?_
    · have hsmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun t : ℝ ↦ t • v) :=
        contMDiff_id.smul contMDiff_const
      exact (htoFun_md.comp hsmul.contMDiffOn fun _ ht ↦ ht).of_le (by simp)
    · intro t ht
      rw [mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at ht
      rw [htoFun_ball _ ht, map_smul, flatClosedBallTangentEquiv_apply]
  { toPartialDiffeomorph :=
      { toFun := toFun
        invFun := invFun
        source := Metric.ball 0 r
        target := {q : FlatClosedBall n |
          Manifold.riemannianEDist (𝓡∂ (n + 1)) p q < ENNReal.ofReal r}
        map_source' := fun v hv ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hv
          rw [mem_ofPred_eq, riemannianEDist_flatClosedBall_eq_ofReal,
            ENNReal.ofReal_lt_ofReal_iff hr0, norm_sub_rev, htoFun_ball v hv,
            add_sub_cancel_left, norm_flatClosedBallTangentEquiv]
          exact hv
        map_target' := fun q hq ↦ by
          rw [mem_ofPred_eq, riemannianEDist_flatClosedBall_eq_ofReal,
            ENNReal.ofReal_lt_ofReal_iff hr0, norm_sub_rev] at hq
          rw [Metric.mem_ball, dist_zero_right]
          change ‖(flatClosedBallTangentEquiv p).symm
            (flatClosedBallVal n q - flatClosedBallVal n p)‖ < r
          rwa [norm_flatClosedBallTangentEquiv_symm]
        left_inv' := fun v hv ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hv
          change A.symm (flatClosedBallVal n (toFun v) - flatClosedBallVal n p) = v
          rw [htoFun_ball v hv, add_sub_cancel_left, A.symm_apply_apply]
        right_inv' := fun q hq ↦ by
          rw [mem_ofPred_eq, riemannianEDist_flatClosedBall_eq_ofReal,
            ENNReal.ofReal_lt_ofReal_iff hr0, norm_sub_rev] at hq
          have hnorm : ‖invFun q‖ < r := by
            change ‖(flatClosedBallTangentEquiv p).symm
              (flatClosedBallVal n q - flatClosedBallVal n p)‖ < r
            rwa [norm_flatClosedBallTangentEquiv_symm]
          apply (flatClosedBallVal_injective n)
          rw [htoFun_ball _ hnorm]
          change flatClosedBallVal n p +
            A (A.symm (flatClosedBallVal n q - flatClosedBallVal n p)) = flatClosedBallVal n q
          rw [A.apply_symm_apply, add_sub_cancel]
        open_source := Metric.isOpen_ball
        open_target := by
          have hset : {q : FlatClosedBall n |
              Manifold.riemannianEDist (𝓡∂ (n + 1)) p q < ENNReal.ofReal r} =
              {q | ‖flatClosedBallVal n q - flatClosedBallVal n p‖ < r} := by
            ext q
            simp only [mem_ofPred_eq, riemannianEDist_flatClosedBall_eq_ofReal,
              ENNReal.ofReal_lt_ofReal_iff hr0, norm_sub_rev]
          rw [hset]
          exact isOpen_lt (hcont_val.sub continuous_const).norm continuous_const
        contMDiffOn_toFun := htoFun_md
        contMDiffOn_invFun :=
          (A.symm.contDiff.contMDiff.comp
            ((contMDiff_flatClosedBallVal n).sub contMDiff_const)).contMDiffOn }
    source_eq := rfl
    target_eq := rfl
    map_zero := by
      apply (flatClosedBallVal_injective n)
      have h0 : ‖(0 : V)‖ < r := by rw [norm_zero]; exact hr0
      change flatClosedBallVal n (toFun 0) = flatClosedBallVal n p
      rw [htoFun_ball 0 h0, map_zero, add_zero]
    hasMFDerivAt_zero := hasMFDerivAt_zero_of_radial_geodesic hr0 htoFun_md hradial
    radial_geodesic := fun v _ ↦ hradial v }

/-- **Euclidean unit ball witness**: `FlatClosedBall n` satisfies bounded geometry `(BG^{k+})`
for every dimension `n : ℕ` and every regularity order `k : ℕ`, with uniform collar radius
`r₀ = 1 / 2`. -/
theorem isBoundedGeometry_flatClosedBall (n k : ℕ) :
    IsBoundedGeometry n (FlatClosedBall n) k := by
  refine isBoundedGeometry_iff.mpr ⟨⟨1 / 2, by norm_num, isFermiCollar_flatClosedBall n,
    fun p _ r hr0 _ hdist ↦ ?_⟩, curvatureDerivsBounded_iff.mpr
    ⟨fun j _ ↦ ⟨0, fun x ↦ by simp⟩,
     fun j _ ↦ by
       cases j with
       | zero => exact ⟨Real.sqrt n, fun y ↦ by simp⟩
       | succ j => exact ⟨0, fun y ↦ by simp⟩⟩⟩
  have hpr : ‖flatClosedBallVal n p‖ + r ≤ 1 := by
    let x₀ := flatClosedBallVal n p
    by_cases hx0 : x₀ = 0
    · let u : EuclideanSpace ℝ (Fin (n + 1)) := PiLp.single 2 (0 : Fin (n + 1)) (1 : ℝ)
      have hu1 : ‖u‖ = 1 := by rw [PiLp.norm_single, norm_one]
      let y := flatClosedBallMk n u hu1.le
      have hyb : y ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) :=
        (mem_boundary_flatClosedBall_iff n y).mpr (by simp [y, hu1])
      have hd := hdist y hyb
      rw [riemannianEDist_flatClosedBall_eq_ofReal,
        ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hd
      simp [x₀, y, hx0, hu1] at hd
      linarith [show ‖flatClosedBallVal n p‖ = 0 by simp [x₀, hx0]]
    · let u := ‖x₀‖⁻¹ • x₀
      have hu1 : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      let y := flatClosedBallMk n u hu1.le
      have hyb : y ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n) :=
        (mem_boundary_flatClosedBall_iff n y).mpr (by simp [y, hu1])
      have hd := hdist y hyb
      rw [riemannianEDist_flatClosedBall_eq_ofReal,
        ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hd
      have hdiff : flatClosedBallVal n p - flatClosedBallVal n y = (‖x₀‖ - 1) • u := by
        have hmul : (‖x₀‖ - 1) * ‖x₀‖⁻¹ = 1 - ‖x₀‖⁻¹ := by
          field_simp [norm_ne_zero_iff.mpr hx0]
        rw [show flatClosedBallVal n y = u from flatClosedBallVal_mk n u hu1.le]
        simp only [u, x₀, smul_smul, hmul, sub_smul, one_smul]
      rw [hdiff, norm_smul, hu1, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (norm_flatClosedBallVal_le n p)), neg_sub] at hd
      linarith
  exact isNormalChartAt_iff.mpr ⟨hr0, ⟨flatClosedBallNormalChart p hr0 hpr⟩⟩

end FlatClosedBallBoundedGeometry

end RiemannianGeometry

end
