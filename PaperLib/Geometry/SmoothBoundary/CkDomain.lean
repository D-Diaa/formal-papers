module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $C^k$ Bounded Domains, Local Graph Charts, and Rescaled Tubular Metrics

This module establishes (under standard Lean axioms) the geometric foundations for $C^k$ bounded
Euclidean domains, three-dimensional cylinders, local boundary graph charts, tubular coordinates,
and rescaled pullback metrics:

1. **$C^n$ bounded domains** (`SmoothBoundary.IsCkBoundedDomain`): local $C^n$ defining-function
   regularity on `EuclideanSpace ℝ (Fin d)`, equivalence at $n = \infty$ with
   `TauCeti.PDE.IsSmoothBoundedDomain`, monotonicity in regularity, compactness of closure and
   frontier, open Euclidean balls, and closed-ball non-example.
2. **Disks and cylinders** (`SmoothBoundary.disk2`, `SmoothBoundary.closedDisk2`,
   `SmoothBoundary.cylinder3`, `SmoothBoundary.openCylinder3`,
   `SmoothBoundary.openCylinder3Opens`): closedness, openness, boundedness, compactness, convexity,
   closure identity, and containment of the unit sphere.
3. **Orthonormal frames, local graph charts, and curvature**
   (`SmoothBoundary.IsOrthonormalFrameAt`, `SmoothBoundary.proj2CLM`, `SmoothBoundary.proj2`,
   `SmoothBoundary.localGraphMap`, `SmoothBoundary.localTubularChart`,
   `SmoothBoundary.rescaledTubularChart`, `SmoothBoundary.IsLocalGraphChart`,
   `SmoothBoundary.boundarySecondFundamentalForm`, `SmoothBoundary.localSecondFundamentalForm`,
   `SmoothBoundary.localMeanCurvature`, `SmoothBoundary.IsNondegenerateCriticalPointOn`):
   positively oriented orthonormal frames, local boundary graph coordinates, inward normal
   identification via `TauCeti.PDE.boundaryInwardUnitNormal`, boundary second fundamental form,
   local second fundamental form, mean curvature, and nondegenerate boundary critical points.
4. **Rescaled pullback metric and first-order variation**
   (`SmoothBoundary.pullbackMetricMatrix`, `SmoothBoundary.rescaledPullbackMetric`,
   `SmoothBoundary.explicitRescaledMetric`, `SmoothBoundary.firstOrderMetricVariation`): exact
   derivative of the rescaled tubular chart, closed-form matrix formula for the rescaled pullback
   metric, symmetry, positive definiteness, first-order linearization at $\lambda = 0$ in terms of
   the second fundamental form, and the quadratic paraboloid curvature check.

## Main declarations

* `SmoothBoundary.IsCkBoundedDomain`, `SmoothBoundary.isCkBoundedDomain_top_iff`,
  `SmoothBoundary.isCkBoundedDomain_ball`, `SmoothBoundary.not_isCkBoundedDomain_closedBall`.
* `SmoothBoundary.disk2`, `SmoothBoundary.closedDisk2`, `SmoothBoundary.cylinder3`,
  `SmoothBoundary.openCylinder3`, `SmoothBoundary.openCylinder3Opens`,
  `SmoothBoundary.isCompact_cylinder3`, `SmoothBoundary.convex_openCylinder3`,
  `SmoothBoundary.closure_openCylinder3_eq`, `SmoothBoundary.sphere_subset_cylinder3`.
* `SmoothBoundary.IsOrthonormalFrameAt`, `SmoothBoundary.proj2CLM`, `SmoothBoundary.proj2`,
  `SmoothBoundary.localGraphMap`, `SmoothBoundary.localTubularChart`,
  `SmoothBoundary.rescaledTubularChart`, `SmoothBoundary.IsLocalGraphChart`,
  `SmoothBoundary.boundarySecondFundamentalForm`, `SmoothBoundary.localSecondFundamentalForm`,
  `SmoothBoundary.localMeanCurvature`, `SmoothBoundary.IsNondegenerateCriticalPointOn`.
* `SmoothBoundary.pullbackMetricMatrix`, `SmoothBoundary.rescaledPullbackMetric`,
  `SmoothBoundary.explicitRescaledMetric`, `SmoothBoundary.firstOrderMetricVariation`,
  `SmoothBoundary.fderiv_rescaledTubularChart_single`,
  `SmoothBoundary.rescaledPullbackMetric_eq_explicit`,
  `SmoothBoundary.explicitRescaledMetric_posDef`,
  `SmoothBoundary.hasDerivAt_rescaledPullbackMetric_zero`,
  `SmoothBoundary.localSecondFundamentalForm_paraboloid`,
  `SmoothBoundary.localMeanCurvature_paraboloid`.
-/

public section

noncomputable section

namespace SmoothBoundary

open Matrix
open scoped ContDiff Topology

/-! ### $C^n$ bounded domains in $\mathbb{R}^d$ -/

section CkBoundedDomains

variable {d : ℕ}

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin d)` is a $C^n$ bounded domain if it is open, bounded,
and every boundary point `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a $C^n$ local
defining function `φ` on `V` with `gradient φ x₀ ≠ 0` such that `x ∈ Ω ↔ φ x < 0` on `V`. -/
def IsCkBoundedDomain (n : WithTop ℕ∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ n φ V ∧ gradient φ x₀ ≠ 0 ∧
          ∀ x ∈ V, (x ∈ Ω ↔ φ x < 0)

/-- Definitional unfolding of `IsCkBoundedDomain`. -/
theorem isCkBoundedDomain_def (n : WithTop ℕ∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsCkBoundedDomain n Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ n φ V ∧ gradient φ x₀ ≠ 0 ∧
              ∀ x ∈ V, (x ∈ Ω ↔ φ x < 0)) := by
  rw [IsCkBoundedDomain]

/-- Characterization of `IsCkBoundedDomain`. -/
@[simp]
theorem isCkBoundedDomain_iff {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsCkBoundedDomain n Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ n φ V ∧ gradient φ x₀ ≠ 0 ∧
              ∀ x ∈ V, (x ∈ Ω ↔ φ x < 0) := by
  rw [isCkBoundedDomain_def]

/-- A $C^n$ bounded domain is open. -/
theorem IsCkBoundedDomain.isOpen {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCkBoundedDomain n Ω) : IsOpen Ω :=
  (isCkBoundedDomain_iff.mp hΩ).1

/-- A $C^n$ bounded domain is bounded. -/
theorem IsCkBoundedDomain.isBounded {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCkBoundedDomain n Ω) : Bornology.IsBounded Ω :=
  (isCkBoundedDomain_iff.mp hΩ).2.1

/-- Monotonicity of $C^n$ bounded domain regularity with respect to the regularity index. -/
theorem IsCkBoundedDomain.of_le {m n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCkBoundedDomain n Ω) (hmn : m ≤ n) : IsCkBoundedDomain m Ω := by
  obtain ⟨hopen, hbdd, hcharts⟩ := isCkBoundedDomain_iff.mp hΩ
  refine isCkBoundedDomain_iff.mpr ⟨hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hx₀V, hφ, hgrad, hsub⟩ := hcharts x₀ hx₀
  exact ⟨V, φ, hV, hx₀V, hφ.of_le hmn, hgrad, hsub⟩

/-- The closure of a $C^n$ bounded domain is compact. -/
theorem IsCkBoundedDomain.isCompact_closure {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCkBoundedDomain n Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The frontier of a $C^n$ bounded domain is compact. -/
theorem IsCkBoundedDomain.isCompact_frontier {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCkBoundedDomain n Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- A $C^\infty$ bounded domain in the local defining-function sense is equivalent to
`TauCeti.PDE.IsSmoothBoundedDomain`. -/
theorem isCkBoundedDomain_top_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsCkBoundedDomain ∞ Ω ↔ TauCeti.PDE.IsSmoothBoundedDomain Ω := by
  constructor
  · intro hΩ
    obtain ⟨hopen, hbdd, hcharts⟩ := isCkBoundedDomain_iff.mp hΩ
    refine TauCeti.PDE.isSmoothBoundedDomain_iff.mpr ⟨hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨V, φ, hV, hx₀V, hφ, hgrad, hsub⟩ := hcharts x₀ hx₀
    have hφx₀ : φ x₀ = 0 := by
      have hx₀_not : x₀ ∉ Ω := by
        simpa [frontier, hopen.interior_eq] using hx₀.2
      have hge : 0 ≤ φ x₀ := not_lt.mp (fun hlt ↦ hx₀_not ((hsub x₀ hx₀V).mpr hlt))
      have hle : φ x₀ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hcont : ContinuousAt φ x₀ := hφ.continuousOn.continuousAt (hV.mem_nhds hx₀V)
        have hnhds : V ∩ {x | 0 < φ x} ∈ 𝓝 x₀ :=
          Filter.inter_mem (hV.mem_nhds hx₀V) (hcont.preimage_mem_nhds (Ioi_mem_nhds hpos))
        obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ := mem_closure_iff_nhds.mp hx₀.1 _ hnhds
        dsimp at hypos
        have hylt : φ y < 0 := (hsub y hyV).mp hyΩ
        linarith
      exact le_antisymm hle hge
    obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
    let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ b x * φ x
    have htsupp : tsupport b ⊆ V := by
      intro x hx
      rw [b.tsupport_eq] at hx
      exact hballV (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
        (by dsimp [b]; linarith)))
    have hψ_smooth : ContDiff ℝ ∞ ψ := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ V
      · exact (b.contDiff.contDiffAt.mul (hφ.contDiffAt (hV.mem_nhds hx)))
      · have hxnot : x ∉ tsupport b := fun h ↦ hx (htsupp h)
        have heq : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hxnot] with y hy
          have hby : b y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [ψ, hby]
        exact contDiffAt_const.congr_of_eventuallyEq heq
    let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (ε / 4)
    have hWV : W ⊆ V := fun x hx ↦
      hballV (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx) (by linarith)))
    have hψ_eq_W : ∀ x ∈ W, ψ x = φ x := fun x hx ↦ by
      have hbx : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [ψ, hbx]
    have hx₀W : x₀ ∈ W := Metric.mem_ball_self (by positivity)
    have hψ_ev : ψ =ᶠ[𝓝 x₀] φ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx₀W) hψ_eq_W
    have hgradψ : gradient ψ x₀ = gradient φ x₀ := by
      simp only [gradient, hψ_ev.fderiv_eq]
    refine ⟨W, ψ, Metric.isOpen_ball, hx₀W, hψ_smooth, by rw [hψ_eq_W x₀ hx₀W, hφx₀],
      hgradψ ▸ hgrad, ?_⟩
    ext x
    constructor
    · rintro ⟨hxW, hxΩ⟩
      exact ⟨hxW, show ψ x < 0 by rw [hψ_eq_W x hxW]; exact (hsub x (hWV hxW)).mp hxΩ⟩
    · rintro ⟨hxW, hxlt⟩
      exact ⟨hxW, (hsub x (hWV hxW)).mpr (by simpa [hψ_eq_W x hxW] using hxlt)⟩
  · intro hΩ
    obtain ⟨hopen, hbdd, hcharts⟩ := TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ
    refine isCkBoundedDomain_iff.mpr ⟨hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨V, φ, hV, hx₀V, hφ, _, hgrad, hsub⟩ := hcharts x₀ hx₀
    refine ⟨V, φ, hV, hx₀V, hφ.contDiffOn, hgrad, fun x hxV ↦ ?_⟩
    have hmem : x ∈ V ∩ Ω ↔ x ∈ V ∩ {y | φ y < 0} := by rw [hsub]
    simpa [hxV] using hmem

/-- Every open Euclidean ball of positive radius is a $C^n$ bounded domain for any `n`. -/
theorem isCkBoundedDomain_ball (n : WithTop ℕ∞) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    IsCkBoundedDomain n (Metric.ball x₀ R) := by
  refine isCkBoundedDomain_iff.mpr ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun x hx ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - x₀‖ ^ 2 - R ^ 2
  have hφ_eq : φ = fun y ↦ inner ℝ (y - x₀) (y - x₀) - R ^ 2 := by
    ext y; simp [φ]
  have hφ_cd : ContDiff ℝ n φ := by
    rw [hφ_eq]
    exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub
      contDiff_const
  have hsub : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      y ∈ Metric.ball x₀ R ↔ φ y < 0 := by
    intro y _
    simp only [Metric.mem_ball, dist_eq_norm, φ, sub_neg]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (y - x₀)],
      fun h ↦ by nlinarith [norm_nonneg (y - x₀)]⟩
  have hnorm : ‖x - x₀‖ = R := by
    have hle : ‖x - x₀‖ ≤ R := by
      have hxcl : x ∈ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall hx.1
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxcl
    have hge : R ≤ ‖x - x₀‖ := by
      have hxnot : x ∉ Metric.ball x₀ R := by
        simpa [frontier, Metric.isOpen_ball.interior_eq] using hx.2
      exact not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hxnot)
    exact le_antisymm hle hge
  have hgrad : gradient φ x ≠ 0 := by
    have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2) x := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2) =
          fun y ↦ inner ℝ (y - x₀) (y - x₀) := by
        ext y; exact (real_inner_self_eq_norm_sq (y - x₀)).symm
      rw [hfn]
      exact ((differentiableAt_id.sub (differentiableAt_const x₀)).inner ℝ
        (differentiableAt_id.sub (differentiableAt_const x₀)))
    have hgeq : gradient φ x = (2 : ℝ) • (x - x₀) := by
      have hsubfn : φ = (fun y ↦ ‖y - x₀‖ ^ 2) - fun _ ↦ R ^ 2 := rfl
      rw [hsubfn, TauCeti.gradient_sub hdiff (differentiableAt_const _),
        TauCeti.gradient_norm_sq_sub]
      simp [gradient]
    rw [hgeq]
    refine smul_ne_zero (two_ne_zero (α := ℝ)) fun hzero ↦ ?_
    rw [hzero, norm_zero] at hnorm
    linarith
  exact ⟨Set.univ, φ, isOpen_univ, Set.mem_univ x, hφ_cd.contDiffOn, hgrad, hsub⟩

/-- A closed Euclidean ball of positive radius in positive dimension is not a $C^n$ bounded domain
(since it is not open). -/
theorem not_isCkBoundedDomain_closedBall (hd : 0 < d) (n : WithTop ℕ∞)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ¬ IsCkBoundedDomain n (Metric.closedBall x₀ R) := by
  intro hdom
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℝ (Fin d) := x₀ + R • e
  have hy : y ∈ Metric.closedBall x₀ R := by
    simp only [Metric.mem_closedBall, dist_eq_norm, y, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, he, mul_one, le_rfl]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hdom.isOpen y hy
  let z : EuclideanSpace ℝ (Fin d) := x₀ + (R + ε / 2) • e
  have hzball : z ∈ Metric.ball y ε := by
    have hzy : z - y = (ε / 2) • e := by
      simp only [z, y]; rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
    rw [Metric.mem_ball, dist_eq_norm, hzy, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), he, mul_one]
    linarith
  have hzcl : ‖z - x₀‖ ≤ R := by simpa [dist_eq_norm] using hsub hzball
  have hznorm : ‖z - x₀‖ = R + ε / 2 := by
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R + ε / 2), he, mul_one]
  linarith

end CkBoundedDomains

/-! ### Orthonormal frames and coordinate projection -/

section FramesAndProjection

/-- A triple `(b₁, b₂, N)` of vectors in `EuclideanSpace ℝ (Fin 3)` is a positively oriented
orthonormal frame if each vector has unit norm, the three vectors are pairwise orthogonal, and
`b₁ × b₂ = N`. -/
def IsOrthonormalFrameAt (b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖b₁‖ = 1 ∧ ‖b₂‖ = 1 ∧ ‖N‖ = 1 ∧
    inner ℝ b₁ b₂ = 0 ∧ inner ℝ b₁ N = 0 ∧ inner ℝ b₂ N = 0 ∧
    b₁ 1 * b₂ 2 - b₁ 2 * b₂ 1 = N 0 ∧
    b₁ 2 * b₂ 0 - b₁ 0 * b₂ 2 = N 1 ∧
    b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 = N 2

/-- Definitional unfolding of `IsOrthonormalFrameAt`. -/
theorem isOrthonormalFrameAt_def (b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) :
    IsOrthonormalFrameAt b₁ b₂ N =
      (‖b₁‖ = 1 ∧ ‖b₂‖ = 1 ∧ ‖N‖ = 1 ∧
        inner ℝ b₁ b₂ = 0 ∧ inner ℝ b₁ N = 0 ∧ inner ℝ b₂ N = 0 ∧
        b₁ 1 * b₂ 2 - b₁ 2 * b₂ 1 = N 0 ∧
        b₁ 2 * b₂ 0 - b₁ 0 * b₂ 2 = N 1 ∧
        b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 = N 2) := by
  rw [IsOrthonormalFrameAt]

/-- Equivalence characterization of `IsOrthonormalFrameAt`. -/
@[simp]
theorem isOrthonormalFrameAt_iff {b₁ b₂ N : EuclideanSpace ℝ (Fin 3)} :
    IsOrthonormalFrameAt b₁ b₂ N ↔
      ‖b₁‖ = 1 ∧ ‖b₂‖ = 1 ∧ ‖N‖ = 1 ∧
        inner ℝ b₁ b₂ = 0 ∧ inner ℝ b₁ N = 0 ∧ inner ℝ b₂ N = 0 ∧
        b₁ 1 * b₂ 2 - b₁ 2 * b₂ 1 = N 0 ∧
        b₁ 2 * b₂ 0 - b₁ 0 * b₂ 2 = N 1 ∧
        b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 = N 2 := by
  rw [isOrthonormalFrameAt_def]

/-- The standard basis of `EuclideanSpace ℝ (Fin 3)` forms a positively oriented orthonormal
frame. -/
theorem isOrthonormalFrameAt_standard :
    IsOrthonormalFrameAt
      (EuclideanSpace.single (0 : Fin 3) 1)
      (EuclideanSpace.single (1 : Fin 3) 1)
      (EuclideanSpace.single (2 : Fin 3) 1) := by
  refine isOrthonormalFrameAt_iff.mpr
    ⟨by simp, by simp, by simp, ?_, ?_, ?_, by simp, by simp, by simp⟩ <;>
    simp [EuclideanSpace.inner_single_left]

/-- Continuous linear projection from `EuclideanSpace ℝ (Fin 3)` onto its first two coordinates in
`EuclideanSpace ℝ (Fin 2)`. -/
def proj2CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ v i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Definitional unfolding of `proj2CLM`. -/
theorem proj2CLM_def :
    proj2CLM =
      LinearMap.toContinuousLinearMap
        { toFun := fun v : EuclideanSpace ℝ (Fin 3) ↦
            WithLp.toLp 2 (fun i : Fin 2 ↦ v i.castSucc)
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun _ _ ↦ by ext i; rfl } := by
  rw [proj2CLM]

/-- Coordinate evaluation of `proj2CLM`. -/
@[simp]
theorem proj2CLM_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    proj2CLM v i = v i.castSucc := by
  rw [proj2CLM_def]; rfl

/-- Projection of a vector in `EuclideanSpace ℝ (Fin 3)` onto its first two coordinates. -/
def proj2 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  proj2CLM v

/-- Definitional unfolding of `proj2`. -/
theorem proj2_def : proj2 = fun v ↦ proj2CLM v := by
  ext v i; rfl

/-- Evaluation of `proj2`. -/
@[simp]
theorem proj2_apply (v : EuclideanSpace ℝ (Fin 3)) : proj2 v = proj2CLM v := by
  rw [proj2_def]

private theorem norm_proj2CLM_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖proj2CLM v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private theorem norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private theorem proj2CLM_single_zero :
    proj2CLM (EuclideanSpace.single (0 : Fin 3) 1) = EuclideanSpace.single (0 : Fin 2) 1 := by
  ext i
  fin_cases i <;> simp

private theorem proj2CLM_single_one :
    proj2CLM (EuclideanSpace.single (1 : Fin 3) 1) = EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i
  fin_cases i <;> simp

private theorem proj2CLM_single_two :
    proj2CLM (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
  ext i
  fin_cases i <;> simp

end FramesAndProjection

/-! ### Disks $D_r$ and cylinders $Z_r = \overline{D}_r \times [-r, r]$ -/

section DisksAndCylinders

/-- The open disk of radius `r` centered at the origin in `EuclideanSpace ℝ (Fin 2)`. -/
def disk2 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 r

/-- Definitional unfolding of `disk2`. -/
theorem disk2_def (r : ℝ) : disk2 r = Metric.ball 0 r := by
  rw [disk2]

/-- Membership characterization for `disk2`. -/
@[simp]
theorem mem_disk2_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ disk2 r ↔ ‖x‖ < r := by
  rw [disk2_def, Metric.mem_ball, dist_zero_right]

/-- The closed disk of radius `r` centered at the origin in `EuclideanSpace ℝ (Fin 2)`. -/
def closedDisk2 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 r

/-- Definitional unfolding of `closedDisk2`. -/
theorem closedDisk2_def (r : ℝ) : closedDisk2 r = Metric.closedBall 0 r := by
  rw [closedDisk2]

/-- Membership characterization for `closedDisk2`. -/
@[simp]
theorem mem_closedDisk2_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedDisk2 r ↔ ‖x‖ ≤ r := by
  rw [closedDisk2_def, Metric.mem_closedBall, dist_zero_right]

/-- The closed cylinder $\overline{D}_r \times [-r, r]$ in `EuclideanSpace ℝ (Fin 3)`. -/
def cylinder3 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (v 0) ^ 2 + (v 1) ^ 2 ≤ r ^ 2 ∧ |v 2| ≤ r}

/-- Definitional unfolding of `cylinder3`. -/
theorem cylinder3_def (r : ℝ) :
    cylinder3 r = {v : EuclideanSpace ℝ (Fin 3) | (v 0) ^ 2 + (v 1) ^ 2 ≤ r ^ 2 ∧ |v 2| ≤ r} := by
  rw [cylinder3]

/-- Membership characterization for `cylinder3`. -/
@[simp]
theorem mem_cylinder3_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ cylinder3 r ↔ (v 0) ^ 2 + (v 1) ^ 2 ≤ r ^ 2 ∧ |v 2| ≤ r := by
  rw [cylinder3_def]; rfl

/-- The open cylinder $D_r \times (-r, r)$ in `EuclideanSpace ℝ (Fin 3)`. -/
def openCylinder3 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (v 0) ^ 2 + (v 1) ^ 2 < r ^ 2 ∧ |v 2| < r}

/-- Definitional unfolding of `openCylinder3`. -/
theorem openCylinder3_def (r : ℝ) :
    openCylinder3 r =
      {v : EuclideanSpace ℝ (Fin 3) | (v 0) ^ 2 + (v 1) ^ 2 < r ^ 2 ∧ |v 2| < r} := by
  rw [openCylinder3]

/-- Membership characterization for `openCylinder3`. -/
@[simp]
theorem mem_openCylinder3_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ openCylinder3 r ↔ (v 0) ^ 2 + (v 1) ^ 2 < r ^ 2 ∧ |v 2| < r := by
  rw [openCylinder3_def]; rfl

/-- The closed cylinder `cylinder3 r` is closed. -/
theorem isClosed_cylinder3 (r : ℝ) : IsClosed (cylinder3 r) := by
  rw [cylinder3_def, Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0) ^ 2 + (v 1) ^ 2) :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)
    exact isClosed_le hcont continuous_const
  · exact isClosed_le (EuclideanSpace.proj (2 : Fin 3)).continuous.abs continuous_const

/-- The closed cylinder `cylinder3 r` is bounded. -/
theorem isBounded_cylinder3 (r : ℝ) : Bornology.IsBounded (cylinder3 r) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := 2 * |r|)).subset fun v hv ↦ ?_
  obtain ⟨hxy, hz⟩ := mem_cylinder3_iff.mp hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz2 : (v 2) ^ 2 ≤ r ^ 2 := by
    nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
  have hnorm2 : ‖v‖ ^ 2 ≤ (2 * |r|) ^ 2 := by
    rw [norm_sq_fin3]
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg v, abs_nonneg r]

/-- The closed cylinder `cylinder3 r` is compact. -/
theorem isCompact_cylinder3 (r : ℝ) : IsCompact (cylinder3 r) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cylinder3 r) (isBounded_cylinder3 r)

/-- The open cylinder `openCylinder3 r` is open. -/
theorem isOpen_openCylinder3 (r : ℝ) : IsOpen (openCylinder3 r) := by
  rw [openCylinder3_def, Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0) ^ 2 + (v 1) ^ 2) :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)
    exact isOpen_lt hcont continuous_const
  · exact isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous.abs continuous_const

/-- The open cylinder `openCylinder3 r` bundled as a `TopologicalSpace.Opens`. -/
def openCylinder3Opens (r : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨openCylinder3 r, isOpen_openCylinder3 r⟩

/-- Definitional unfolding of `openCylinder3Opens`. -/
theorem openCylinder3Opens_def (r : ℝ) :
    openCylinder3Opens r = ⟨openCylinder3 r, isOpen_openCylinder3 r⟩ := by
  rw [openCylinder3Opens]

/-- Underlying set of `openCylinder3Opens r`. -/
@[simp]
theorem coe_openCylinder3Opens (r : ℝ) :
    (openCylinder3Opens r : Set (EuclideanSpace ℝ (Fin 3))) = openCylinder3 r := by
  rw [openCylinder3Opens_def]; rfl

/-- Membership characterization for `openCylinder3Opens`. -/
@[simp]
theorem mem_openCylinder3Opens_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ openCylinder3Opens r ↔ (v 0) ^ 2 + (v 1) ^ 2 < r ^ 2 ∧ |v 2| < r :=
  mem_openCylinder3_iff

/-- The open cylinder `openCylinder3 r` is contained in the closed cylinder `cylinder3 r`. -/
theorem openCylinder3_subset_cylinder3 (r : ℝ) : openCylinder3 r ⊆ cylinder3 r := fun _ hv ↦ by
  obtain ⟨hxy, hz⟩ := mem_openCylinder3_iff.mp hv
  exact mem_cylinder3_iff.mpr ⟨le_of_lt hxy, le_of_lt hz⟩

/-- The open cylinder `openCylinder3 r` is bounded. -/
theorem isBounded_openCylinder3 (r : ℝ) : Bornology.IsBounded (openCylinder3 r) :=
  (isBounded_cylinder3 r).subset (openCylinder3_subset_cylinder3 r)

/-- The open cylinder `openCylinder3 r` is convex. -/
theorem convex_openCylinder3 (r : ℝ) : Convex ℝ (openCylinder3 r) := by
  have heq : openCylinder3 r =
      (proj2CLM ⁻¹' Metric.ball 0 r) ∩
        ((EuclideanSpace.proj (2 : Fin 3)) ⁻¹' Metric.ball 0 r) := by
    ext v
    simp only [mem_openCylinder3_iff, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball,
      dist_zero_right, EuclideanSpace.proj, PiLp.proj_apply, Real.norm_eq_abs]
    constructor
    · rintro ⟨hxy, hz⟩
      have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hz
      refine ⟨?_, hz⟩
      have hsq : ‖proj2CLM v‖ ^ 2 < r ^ 2 := by simpa [norm_proj2CLM_sq] using hxy
      nlinarith [norm_nonneg (proj2CLM v)]
    · rintro ⟨hxy, hz⟩
      have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hz
      refine ⟨?_, hz⟩
      rw [← norm_proj2CLM_sq]
      nlinarith [norm_nonneg (proj2CLM v)]
  rw [heq]
  exact ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) r).linear_preimage proj2CLM.toLinearMap).inter
    ((convex_ball (0 : ℝ) r).linear_preimage (EuclideanSpace.proj (2 : Fin 3)).toLinearMap)

/-- For positive radius `r`, the closure of `openCylinder3 r` equals `cylinder3 r`. -/
theorem closure_openCylinder3_eq {r : ℝ} (hr : 0 < r) :
    closure (openCylinder3 r) = cylinder3 r := by
  refine subset_antisymm
    (closure_minimal (openCylinder3_subset_cylinder3 r) (isClosed_cylinder3 r)) ?_
  intro v hv
  obtain ⟨hxy, hz⟩ := mem_cylinder3_iff.mp hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖v‖ + 1)))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let t : ℝ := 1 - δ
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  refine ⟨t • v, ?_, ?_⟩
  · rw [mem_openCylinder3_iff]
    constructor
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have hfactor : (t * v 0) ^ 2 + (t * v 1) ^ 2 = t ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      rw [hfactor]
      have ht2 : t ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_pos_of_pos hr]
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg (v 2)]
  · have hsub : v - t • v = δ • v := by
      rw [show t = 1 - δ from rfl, sub_smul, one_smul, sub_sub_cancel]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    have hδle : δ ≤ ε / (2 * (‖v‖ + 1)) := min_le_right _ _
    have hpos : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
    have h1 : δ * (‖v‖ + 1) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right hδle (le_of_lt hpos)
      have hcancel : ε / (2 * (‖v‖ + 1)) * (‖v‖ + 1) = ε / 2 := by
        field_simp [ne_of_gt hpos]
      linarith
    nlinarith

/-- For `0 ≤ r`, the origin belongs to `cylinder3 r`. -/
theorem zero_mem_cylinder3 {r : ℝ} (hr : 0 ≤ r) : (0 : EuclideanSpace ℝ (Fin 3)) ∈ cylinder3 r := by
  rw [mem_cylinder3_iff]
  simp [hr]

/-- The unit sphere in `EuclideanSpace ℝ (Fin 3)` is contained in `cylinder3 2`. -/
theorem sphere_subset_cylinder3 :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ cylinder3 2 := by
  intro v hv
  rw [Metric.mem_sphere, dist_zero_right] at hv
  rw [mem_cylinder3_iff]
  have hnorm : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := by
    rw [← norm_sq_fin3, hv, one_pow]
  refine ⟨by nlinarith [sq_nonneg (v 2)], ?_⟩
  have hv2 : (v 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have habs : |v 2| ≤ 1 := by nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
  linarith

end DisksAndCylinders

/-! ### Local graph charts, tubular charts, curvature, and critical points -/

section LocalChartsAndCurvature

/-- The local boundary graph map $x \mapsto p + x_0 b_1 + x_1 b_2 + \varphi(x) N$. -/
def localGraphMap (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  p + x 0 • b₁ + x 1 • b₂ + φ x • N

/-- Definitional unfolding of `localGraphMap`. -/
theorem localGraphMap_def (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    localGraphMap p b₁ b₂ N φ = fun x ↦ p + x 0 • b₁ + x 1 • b₂ + φ x • N := by
  ext x i; rfl

/-- Evaluation of `localGraphMap`. -/
@[simp]
theorem localGraphMap_apply (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    localGraphMap p b₁ b₂ N φ x = p + x 0 • b₁ + x 1 • b₂ + φ x • N := by
  rw [localGraphMap_def]

/-- The local tubular chart $v \mapsto f[p, \pi_2(v)] + v_2 N$. -/
def localTubularChart (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  localGraphMap p b₁ b₂ N φ (proj2CLM v) + v 2 • N

/-- Definitional unfolding of `localTubularChart`. -/
theorem localTubularChart_def (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    localTubularChart p b₁ b₂ N φ =
      fun v ↦ localGraphMap p b₁ b₂ N φ (proj2CLM v) + v 2 • N := by
  ext v i; rfl

/-- Evaluation of `localTubularChart`. -/
@[simp]
theorem localTubularChart_apply (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    localTubularChart p b₁ b₂ N φ v = localGraphMap p b₁ b₂ N φ (proj2CLM v) + v 2 • N := by
  rw [localTubularChart_def]

/-- The $\lambda$-rescaled local tubular chart $v \mapsto F[p, \lambda v]$. -/
def rescaledTubularChart (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  localTubularChart p b₁ b₂ N φ (lam • v)

/-- Definitional unfolding of `rescaledTubularChart`. -/
theorem rescaledTubularChart_def (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ) :
    rescaledTubularChart p b₁ b₂ N φ lam =
      fun v ↦ localTubularChart p b₁ b₂ N φ (lam • v) := by
  ext v i; rfl

/-- Evaluation of `rescaledTubularChart`. -/
@[simp]
theorem rescaledTubularChart_apply (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rescaledTubularChart p b₁ b₂ N φ lam v = localTubularChart p b₁ b₂ N φ (lam • v) := by
  rw [rescaledTubularChart_def]

/-- Predicate expressing that `(b₁, b₂, N, r, φ)` is a $C^n$ local boundary graph chart of `Ω`
at `p ∈ frontier Ω`. -/
def IsLocalGraphChart (n : WithTop ℕ∞) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  p ∈ frontier Ω ∧ 0 < r ∧ IsOrthonormalFrameAt b₁ b₂ N ∧
    TauCeti.PDE.HasInwardUnitNormalAt Ω N p ∧ ContDiffOn ℝ n φ (disk2 r) ∧
    φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
    ∀ x ∈ disk2 r, localGraphMap p b₁ b₂ N φ x ∈ frontier Ω

/-- Definitional unfolding of `IsLocalGraphChart`. -/
theorem isLocalGraphChart_def (n : WithTop ℕ∞) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsLocalGraphChart n Ω p b₁ b₂ N r φ =
      (p ∈ frontier Ω ∧ 0 < r ∧ IsOrthonormalFrameAt b₁ b₂ N ∧
        TauCeti.PDE.HasInwardUnitNormalAt Ω N p ∧ ContDiffOn ℝ n φ (disk2 r) ∧
        φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
        ∀ x ∈ disk2 r, localGraphMap p b₁ b₂ N φ x ∈ frontier Ω) := by
  rw [IsLocalGraphChart]

/-- Equivalence characterization of `IsLocalGraphChart`. -/
@[simp]
theorem isLocalGraphChart_iff {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {p b₁ b₂ N : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsLocalGraphChart n Ω p b₁ b₂ N r φ ↔
      p ∈ frontier Ω ∧ 0 < r ∧ IsOrthonormalFrameAt b₁ b₂ N ∧
        TauCeti.PDE.HasInwardUnitNormalAt Ω N p ∧ ContDiffOn ℝ n φ (disk2 r) ∧
        φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
        ∀ x ∈ disk2 r, localGraphMap p b₁ b₂ N φ x ∈ frontier Ω := by
  rw [isLocalGraphChart_def]

/-- For a smooth bounded domain in $\mathbb{R}^3$, the normal vector `N` of any local graph chart
at `p` agrees with the canonical inward unit normal `TauCeti.PDE.boundaryInwardUnitNormal Ω p`. -/
theorem IsLocalGraphChart.normal_eq_boundaryInwardUnitNormal
    {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {p b₁ b₂ N : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : IsCkBoundedDomain ∞ Ω) (hchart : IsLocalGraphChart n Ω p b₁ b₂ N r φ) :
    N = TauCeti.PDE.boundaryInwardUnitNormal Ω p := by
  have hsmooth : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω) := by
    rw [hΩ.isOpen.interior_eq]
    exact isCkBoundedDomain_top_iff.mp hΩ
  have hp : p ∈ frontier (interior Ω) := by
    rw [hΩ.isOpen.interior_eq]
    exact (isLocalGraphChart_iff.mp hchart).1
  have hN : TauCeti.PDE.HasInwardUnitNormalAt (interior Ω) N p := by
    rw [hΩ.isOpen.interior_eq]
    exact (isLocalGraphChart_iff.mp hchart).2.2.2.1
  exact (TauCeti.PDE.hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal
    (by decide : 2 ≤ 3) hsmooth hp).mp hN

/-- The boundary second fundamental form (Weingarten / shape-operator bilinear form)
$h^{\partial\Omega}_x(v, w) = -\langle D_v N^{\partial\Omega}(x), w \rangle$ of `frontier Ω`
associated with the canonical inward unit normal `TauCeti.PDE.boundaryInwardUnitNormal Ω`. -/
def boundarySecondFundamentalForm (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -inner ℝ (fderivWithin ℝ (TauCeti.PDE.boundaryInwardUnitNormal Ω) (frontier Ω) x v) w

/-- Definitional unfolding of `boundarySecondFundamentalForm`. -/
theorem boundarySecondFundamentalForm_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    boundarySecondFundamentalForm Ω = fun x v w ↦
      -inner ℝ (fderivWithin ℝ (TauCeti.PDE.boundaryInwardUnitNormal Ω) (frontier Ω) x v) w := by
  rfl

/-- Pointwise evaluation of `boundarySecondFundamentalForm`. -/
@[simp]
theorem boundarySecondFundamentalForm_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x v w : EuclideanSpace ℝ (Fin 3)) :
    boundarySecondFundamentalForm Ω x v w =
      -inner ℝ (fderivWithin ℝ (TauCeti.PDE.boundaryInwardUnitNormal Ω) (frontier Ω) x v) w := by
  rw [boundarySecondFundamentalForm_def]

/-- The second fundamental form matrix at the origin in local graph coordinates, given by the
coordinate Hessian of `φ` at `0`. -/
def localSecondFundamentalForm (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `localSecondFundamentalForm`. -/
theorem localSecondFundamentalForm_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    localSecondFundamentalForm φ =
      Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [localSecondFundamentalForm]

/-- Entry evaluation of `localSecondFundamentalForm`. -/
@[simp]
theorem localSecondFundamentalForm_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) :
    localSecondFundamentalForm φ i j =
      fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [localSecondFundamentalForm_def]; rfl

/-- The mean curvature at the origin in local graph coordinates, defined as the trace of the
local second fundamental form. -/
def localMeanCurvature (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (localSecondFundamentalForm φ).trace

/-- Definitional unfolding of `localMeanCurvature`. -/
theorem localMeanCurvature_def :
    localMeanCurvature = fun φ ↦ (localSecondFundamentalForm φ).trace := by
  ext φ; rfl

/-- Evaluation of `localMeanCurvature`. -/
@[simp]
theorem localMeanCurvature_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    localMeanCurvature φ = (localSecondFundamentalForm φ).trace := by
  rw [localMeanCurvature_def]

/-- A point `p` is a nondegenerate critical point of `H` on `frontier Ω` if there exists a $C^2$
local graph chart at `p` in which the pulled-back function is $C^2$ at the origin with vanishing
first derivative and invertible coordinate Hessian at the origin. -/
def IsNondegenerateCriticalPointOn (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
    IsLocalGraphChart 2 Ω p b₁ b₂ N r φ ∧
    ContDiffAt ℝ 2 (fun x ↦ H (localGraphMap p b₁ b₂ N φ x)) 0 ∧
    fderiv ℝ (H ∘ localGraphMap p b₁ b₂ N φ) 0 = 0 ∧
    (Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ (H ∘ localGraphMap p b₁ b₂ N φ)) 0
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0

/-- Definitional unfolding of `IsNondegenerateCriticalPointOn`. -/
theorem isNondegenerateCriticalPointOn_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (H : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    IsNondegenerateCriticalPointOn Ω H p =
      (∃ (b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsLocalGraphChart 2 Ω p b₁ b₂ N r φ ∧
        ContDiffAt ℝ 2 (fun x ↦ H (localGraphMap p b₁ b₂ N φ x)) 0 ∧
        fderiv ℝ (H ∘ localGraphMap p b₁ b₂ N φ) 0 = 0 ∧
        (Matrix.of fun i j : Fin 2 ↦
          fderiv ℝ (fderiv ℝ (H ∘ localGraphMap p b₁ b₂ N φ)) 0
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0) := by
  rw [IsNondegenerateCriticalPointOn]

/-- Equivalence characterization of `IsNondegenerateCriticalPointOn`. -/
@[simp]
theorem isNondegenerateCriticalPointOn_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {H : EuclideanSpace ℝ (Fin 3) → ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    IsNondegenerateCriticalPointOn Ω H p ↔
      ∃ (b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsLocalGraphChart 2 Ω p b₁ b₂ N r φ ∧
        ContDiffAt ℝ 2 (fun x ↦ H (localGraphMap p b₁ b₂ N φ x)) 0 ∧
        fderiv ℝ (H ∘ localGraphMap p b₁ b₂ N φ) 0 = 0 ∧
        (Matrix.of fun i j : Fin 2 ↦
          fderiv ℝ (fderiv ℝ (H ∘ localGraphMap p b₁ b₂ N φ)) 0
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0 := by
  rw [isNondegenerateCriticalPointOn_def]

end LocalChartsAndCurvature

/-! ### Rescaled pullback metric and first-order variation -/

section RescaledMetric

/-- The Euclidean pullback metric matrix of a map `Φ : ℝ³ → ℝ³` at `v`. -/
def pullbackMetricMatrix (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (fderiv ℝ Φ v (EuclideanSpace.single i 1))
      (fderiv ℝ Φ v (EuclideanSpace.single j 1))

/-- Definitional unfolding of `pullbackMetricMatrix`. -/
theorem pullbackMetricMatrix_def (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    pullbackMetricMatrix Φ v =
      Matrix.of fun i j ↦
        inner ℝ (fderiv ℝ Φ v (EuclideanSpace.single i 1))
          (fderiv ℝ Φ v (EuclideanSpace.single j 1)) := by
  rw [pullbackMetricMatrix]

/-- Entry evaluation of `pullbackMetricMatrix`. -/
@[simp]
theorem pullbackMetricMatrix_apply (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    pullbackMetricMatrix Φ v i j =
      inner ℝ (fderiv ℝ Φ v (EuclideanSpace.single i 1))
        (fderiv ℝ Φ v (EuclideanSpace.single j 1)) := by
  rw [pullbackMetricMatrix_def]; rfl

/-- The rescaled pullback metric $\lambda^{-2} (F^\lambda)^* g_{\mathrm{Eucl}}$ at `v`. -/
def rescaledPullbackMetric (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (lam ^ 2)⁻¹ • pullbackMetricMatrix (rescaledTubularChart p b₁ b₂ N φ lam) v

/-- Definitional unfolding of `rescaledPullbackMetric`. -/
theorem rescaledPullbackMetric_def (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rescaledPullbackMetric p b₁ b₂ N φ lam v =
      (lam ^ 2)⁻¹ • pullbackMetricMatrix (rescaledTubularChart p b₁ b₂ N φ lam) v := by
  rw [rescaledPullbackMetric]

/-- Entry evaluation of `rescaledPullbackMetric`. -/
@[simp]
theorem rescaledPullbackMetric_apply (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    rescaledPullbackMetric p b₁ b₂ N φ lam v i j =
      (lam ^ 2)⁻¹ *
        inner ℝ
          (fderiv ℝ (rescaledTubularChart p b₁ b₂ N φ lam) v (EuclideanSpace.single i 1))
          (fderiv ℝ (rescaledTubularChart p b₁ b₂ N φ lam) v (EuclideanSpace.single j 1)) := by
  rw [rescaledPullbackMetric_def, Matrix.smul_apply, pullbackMetricMatrix_apply, smul_eq_mul]

/-- The explicit $3 \times 3$ rescaled pullback metric matrix determined by the first partial
derivatives `(d₁, d₂)` of the local boundary graph function. -/
def explicitRescaledMetric (d₁ d₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then d₁ * d₁
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then d₁ * d₂
    else if i = 1 ∧ j = 1 then d₂ * d₂
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then d₁
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then d₂
    else 0

/-- Definitional unfolding of `explicitRescaledMetric`. -/
theorem explicitRescaledMetric_def (d₁ d₂ : ℝ) :
    explicitRescaledMetric d₁ d₂ =
      1 + Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then d₁ * d₁
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then d₁ * d₂
        else if i = 1 ∧ j = 1 then d₂ * d₂
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then d₁
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then d₂
        else 0 := by
  rw [explicitRescaledMetric]

/-- Entry evaluation of `explicitRescaledMetric`. -/
@[simp]
theorem explicitRescaledMetric_apply (d₁ d₂ : ℝ) (i j : Fin 3) :
    explicitRescaledMetric d₁ d₂ i j =
      (if i = j then (1 : ℝ) else 0) +
        (if i = 0 ∧ j = 0 then d₁ * d₁
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then d₁ * d₂
        else if i = 1 ∧ j = 1 then d₂ * d₂
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then d₁
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then d₂
        else 0) := by
  rw [explicitRescaledMetric_def]
  simp [Matrix.one_apply]

/-- The first-order variation matrix $q_0(v)$ of the rescaled pullback metric at $\lambda = 0$,
linear in the $2 \times 2$ second fundamental form `h` and the horizontal coordinates of `v`. -/
def firstOrderMetricVariation (h : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then h 0 0 * v 0 + h 0 1 * v 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then h 1 0 * v 0 + h 1 1 * v 1
    else 0

/-- Definitional unfolding of `firstOrderMetricVariation`. -/
theorem firstOrderMetricVariation_def (h : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    firstOrderMetricVariation h v =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then h 0 0 * v 0 + h 0 1 * v 1
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then h 1 0 * v 0 + h 1 1 * v 1
        else 0 := by
  rw [firstOrderMetricVariation]

/-- Entry evaluation of `firstOrderMetricVariation`. -/
@[simp]
theorem firstOrderMetricVariation_apply (h : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    firstOrderMetricVariation h v i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then h 0 0 * v 0 + h 0 1 * v 1
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then h 1 0 * v 0 + h 1 1 * v 1
      else 0 := by
  rw [firstOrderMetricVariation_def]; rfl

/-- Exact coordinate Fréchet derivatives of the rescaled tubular chart along standard basis
vectors `EuclideanSpace.single k 1`. -/
theorem fderiv_rescaledTubularChart_single
    (p b₁ b₂ N : EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (hφ : DifferentiableAt ℝ φ (proj2CLM (lam • v))) (k : Fin 3) :
    fderiv ℝ (rescaledTubularChart p b₁ b₂ N φ lam) v (EuclideanSpace.single k 1) =
      match k with
      | 0 => lam • (b₁ + fderiv ℝ φ (proj2CLM (lam • v)) (EuclideanSpace.single 0 1) • N)
      | 1 => lam • (b₂ + fderiv ℝ φ (proj2CLM (lam • v)) (EuclideanSpace.single 1 1) • N)
      | 2 => lam • N := by
  let L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (lam • (EuclideanSpace.proj (0 : Fin 3))).smulRight b₁
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (lam • (EuclideanSpace.proj (1 : Fin 3))).smulRight b₂
  let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (lam • (EuclideanSpace.proj (2 : Fin 3))).smulRight N
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) := lam • proj2CLM
  have hfn : rescaledTubularChart p b₁ b₂ N φ lam =
      fun w ↦ p + L₀ w + L₁ w + φ (P w) • N + L₂ w := by
    ext w j
    simp [rescaledTubularChart_apply, localTubularChart_apply, localGraphMap_apply,
      L₀, L₁, L₂, P, map_smul]
  have hP : HasFDerivAt P P v := P.hasFDerivAt
  have hφP : HasFDerivAt (fun w ↦ φ (P w)) ((fderiv ℝ φ (P v)).comp P) v := by
    have hx : P v = proj2CLM (lam • v) := by simp [P, map_smul]
    exact (hφ.hasFDerivAt.congr_fderiv (by rw [hx])).comp v hP
  have hφN : HasFDerivAt (fun w ↦ φ (P w) • N)
      (((fderiv ℝ φ (P v)).comp P).smulRight N) v :=
    hφP.smul_const N
  have htot : HasFDerivAt (rescaledTubularChart p b₁ b₂ N φ lam)
      (0 + L₀ + L₁ + ((fderiv ℝ φ (P v)).comp P).smulRight N + L₂) v := by
    rw [hfn]
    exact ((((hasFDerivAt_const p v).add L₀.hasFDerivAt).add L₁.hasFDerivAt).add hφN).add
      L₂.hasFDerivAt
  rw [htot.fderiv]
  have hPv : P v = proj2CLM (lam • v) := by simp [P, map_smul]
  fin_cases k
  · simp [L₀, L₁, L₂, P, hPv, proj2CLM_single_zero, smul_add, smul_smul]
  · simp [L₀, L₁, L₂, P, hPv, proj2CLM_single_one, smul_add, smul_smul]
  · simp [L₀, L₁, L₂, P, hPv, proj2CLM_single_two]

/-- Closed-form matrix formula for the rescaled pullback metric in an orthonormal frame. -/
theorem rescaledPullbackMetric_eq_explicit
    {p b₁ b₂ N : EuclideanSpace ℝ (Fin 3)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalFrameAt b₁ b₂ N) (hlam : lam ≠ 0)
    (hφ : DifferentiableAt ℝ φ (proj2CLM (lam • v))) :
    rescaledPullbackMetric p b₁ b₂ N φ lam v =
      explicitRescaledMetric
        (fderiv ℝ φ (proj2CLM (lam • v)) (EuclideanSpace.single 0 1))
        (fderiv ℝ φ (proj2CLM (lam • v)) (EuclideanSpace.single 1 1)) := by
  obtain ⟨hb₁, hb₂, hN, hb₁b₂, hb₁N, hb₂N, _, _, _⟩ := isOrthonormalFrameAt_iff.mp hframe
  have hb₁_self : inner ℝ b₁ b₁ = 1 := by rw [real_inner_self_eq_norm_sq, hb₁, one_pow]
  have hb₂_self : inner ℝ b₂ b₂ = 1 := by rw [real_inner_self_eq_norm_sq, hb₂, one_pow]
  have hN_self : inner ℝ N N = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hb₂b₁ : inner ℝ b₂ b₁ = 0 := by rw [real_inner_comm, hb₁b₂]
  have hNb₁ : inner ℝ N b₁ = 0 := by rw [real_inner_comm, hb₁N]
  have hNb₂ : inner ℝ N b₂ = 0 := by rw [real_inner_comm, hb₂N]
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  ext i j
  rw [rescaledPullbackMetric_apply, explicitRescaledMetric_apply,
    fderiv_rescaledTubularChart_single p b₁ b₂ N φ lam v hφ i,
    fderiv_rescaledTubularChart_single p b₁ b₂ N φ lam v hφ j]
  set d₁ := fderiv ℝ φ (proj2CLM (lam • v)) (EuclideanSpace.single 0 1)
  set d₂ := fderiv ℝ φ (proj2CLM (lam • v)) (EuclideanSpace.single 1 1)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      RCLike.conj_to_real, hb₁_self, hb₂_self, hN_self, hb₁b₂, hb₂b₁, hb₁N, hNb₁, hb₂N, hNb₂,
      Fin.isValue, and_true, true_or, or_true, and_self, ↓reduceIte,
      Fin.reduceEq, and_false, or_self] <;>
    field_simp [hlam2] <;>
    ring

/-- The explicit rescaled metric matrix is symmetric. -/
theorem explicitRescaledMetric_isSymm (d₁ d₂ : ℝ) :
    (explicitRescaledMetric d₁ d₂).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, explicitRescaledMetric_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- At `(d₁, d₂) = (0, 0)`, the explicit rescaled metric matrix is the identity matrix. -/
theorem explicitRescaledMetric_zero : explicitRescaledMetric 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [explicitRescaledMetric_apply]

/-- The explicit rescaled metric matrix is positive definite for all `(d₁, d₂)`. -/
theorem explicitRescaledMetric_posDef (d₁ d₂ : ℝ) :
    (explicitRescaledMetric d₁ d₂).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact explicitRescaledMetric_isSymm d₁ d₂
  · have hquad : star w ⬝ᵥ (explicitRescaledMetric d₁ d₂).mulVec w =
        w 0 ^ 2 + w 1 ^ 2 + (d₁ * w 0 + d₂ * w 1 + w 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
        explicitRescaledMetric_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        and_true, true_or, or_true, and_false, or_self]
      ring
    rw [hquad]
    have hnonneg : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + (d₁ * w 0 + d₂ * w 1 + w 2) ^ 2 := by positivity
    refine lt_of_le_of_ne hnonneg fun hzero ↦ hw ?_
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (d₁ * w 0 + d₂ * w 1 + w 2)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (d₁ * w 0 + d₂ * w 1 + w 2)]
    have hw2 : w 2 = 0 := by
      have hsq : (d₁ * w 0 + d₂ * w 1 + w 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have : d₁ * w 0 + d₂ * w 1 + w 2 = 0 := sq_eq_zero_iff.mp hsq
      rw [hw0, hw1] at this
      linarith
    ext i
    fin_cases i <;> simp [hw0, hw1, hw2]

/-- The first-order metric variation matrix is symmetric. -/
theorem firstOrderMetricVariation_isSymm (h : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (firstOrderMetricVariation h v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, firstOrderMetricVariation_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- For a $C^2$ graph function `φ` with `fderiv ℝ φ 0 = 0`, the entrywise derivative at
`lam = 0` of `lam ↦ explicitRescaledMetric (∂₁ φ (lam • proj2 v)) (∂₂ φ (lam • proj2 v))` equals
`firstOrderMetricVariation (localSecondFundamentalForm φ) v`. -/
theorem hasDerivAt_rescaledPullbackMetric_zero
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hφ' : fderiv ℝ φ 0 = 0) (v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    HasDerivAt
      (fun lam : ℝ ↦
        explicitRescaledMetric
          (fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single 0 1))
          (fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single 1 1)) i j)
      (firstOrderMetricVariation (localSecondFundamentalForm φ) v i j) 0 := by
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ φ 0 :=
    hφ.isSymmSndFDerivAt (by simp)
  have hx_decomp : proj2CLM v =
      v 0 • EuclideanSpace.single (0 : Fin 2) 1 + v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext k
    fin_cases k <;> simp
  have hderiv_coord : ∀ a : Fin 2,
      HasDerivAt (fun lam : ℝ ↦ fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single a 1))
        (localSecondFundamentalForm φ a 0 * v 0 + localSecondFundamentalForm φ a 1 * v 1) 0 := by
    intro a
    have hray : HasDerivAt (fun lam : ℝ ↦ lam • proj2CLM v) (proj2CLM v) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (proj2CLM v)
    have hcomp : HasDerivAt (fun lam : ℝ ↦ fderiv ℝ φ (lam • proj2CLM v))
        (fderiv ℝ (fderiv ℝ φ) 0 (proj2CLM v)) 0 := by
      have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) ((0 : ℝ) • proj2CLM v) := by
        rw [zero_smul]
        exact hdiff_fderiv.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hray
    let evalA : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
    have heval : HasDerivAt
        (fun lam : ℝ ↦ fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single a 1))
        ((fderiv ℝ (fderiv ℝ φ) 0 (proj2CLM v)) (EuclideanSpace.single a 1)) 0 :=
      evalA.hasFDerivAt.comp_hasDerivAt 0 hcomp
    have hval : (fderiv ℝ (fderiv ℝ φ) 0 (proj2CLM v)) (EuclideanSpace.single a 1) =
        localSecondFundamentalForm φ a 0 * v 0 + localSecondFundamentalForm φ a 1 * v 1 := by
      rw [hx_decomp, map_add, map_smul, map_smul]
      simp only [add_apply, smul_apply, smul_eq_mul, localSecondFundamentalForm_apply]
      rw [hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single a 1),
        hsymm.eq (EuclideanSpace.single 1 1) (EuclideanSpace.single a 1)]
      ring
    simpa [hval] using heval
  have hg₀ := hderiv_coord 0
  have hg₁ := hderiv_coord 1
  have hmul : ∀ a b : Fin 2,
      HasDerivAt
        (fun lam : ℝ ↦
          fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single a 1) *
            fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single b 1))
        0 0 := by
    intro a b
    have h := (hderiv_coord a).fun_mul (hderiv_coord b)
    have hzero :
        (localSecondFundamentalForm φ a 0 * v 0 + localSecondFundamentalForm φ a 1 * v 1) *
            fderiv ℝ φ ((0 : ℝ) • proj2CLM v) (EuclideanSpace.single b 1) +
          fderiv ℝ φ ((0 : ℝ) • proj2CLM v) (EuclideanSpace.single a 1) *
            (localSecondFundamentalForm φ b 0 * v 0 + localSecondFundamentalForm φ b 1 * v 1) =
          0 := by
      simp [hφ']
    rwa [hzero] at h
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      explicitRescaledMetric_apply, firstOrderMetricVariation_apply,
      Fin.isValue, and_true, true_or, or_true, and_self, ↓reduceIte,
      Fin.reduceEq, and_false, or_self, zero_add, add_zero]
  · simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hmul 0 0)
  · exact hmul 0 1
  · exact hg₀
  · exact hmul 0 1
  · simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hmul 1 1)
  · exact hg₁
  · exact hg₀
  · exact hg₁
  · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)

/-- Matrix form of the derivative at `lam = 0` of the rescaled pullback metric. -/
theorem deriv_rescaledPullbackMetric_zero
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hφ' : fderiv ℝ φ 0 = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.of (fun i j : Fin 3 ↦
      deriv (fun lam : ℝ ↦
        explicitRescaledMetric
          (fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single 0 1))
          (fderiv ℝ φ (lam • proj2CLM v) (EuclideanSpace.single 1 1)) i j) 0) =
      firstOrderMetricVariation (localSecondFundamentalForm φ) v := by
  ext i j
  exact (hasDerivAt_rescaledPullbackMetric_zero hφ hφ' v i j).deriv

/-- Concrete second-order sphere check: for the paraboloid
`φ(x) = (2 * R)⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2)` with `0 < R`, the local second fundamental form is
`R⁻¹ • 1`. -/
theorem localSecondFundamentalForm_paraboloid {R : ℝ} (hR : 0 < R) :
    localSecondFundamentalForm
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * R)⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2)) =
      R⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 * R)⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2)
  have hφ_eq : φ = fun x ↦ (2 * R)⁻¹ * inner ℝ x x := by
    ext x
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [φ, Fin.sum_univ_two]
  have hfderiv : fderiv ℝ φ =
      fun x ↦ R⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) := by
    ext x w
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ y y)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      refine h.congr_fderiv ?_
      ext u
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
    have hφ_at : HasFDerivAt φ
        (R⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      rw [hφ_eq]
      have h := hinner.const_mul (2 * R)⁻¹
      refine h.congr_fderiv ?_
      ext u
      simp only [smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hR]
    rw [hφ_at.fderiv]
  let toDualMap :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    R⁻¹ • toDualMap.toContinuousLinearMap
  have hfderiv_eq : fderiv ℝ φ = fun x ↦ L x := by
    ext x w
    rw [hfderiv]
    rfl
  have h2 : fderiv ℝ (fderiv ℝ φ) 0 = L := by
    rw [hfderiv_eq]
    exact L.hasFDerivAt.fderiv
  ext i j
  rw [localSecondFundamentalForm_apply]
  change fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    (R⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
  rw [h2]
  fin_cases i <;> fin_cases j <;>
    simp [L, toDualMap, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Concrete second-order sphere check: for the paraboloid
`φ(x) = (2 * R)⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2)` with `0 < R`, the local mean curvature is `2 / R`. -/
theorem localMeanCurvature_paraboloid {R : ℝ} (hR : 0 < R) :
    localMeanCurvature
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * R)⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2)) =
      2 / R := by
  rw [localMeanCurvature_apply, localSecondFundamentalForm_paraboloid hR, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

end RescaledMetric

end SmoothBoundary
