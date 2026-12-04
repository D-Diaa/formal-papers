module

public import PaperLib.Geometry.DiscreteDifferential.PiecewiseFlat.RicciFlow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positively 1-Homogeneous Implicit Constraints and Piecewise Flat Witnesses

Positively `1`-homogeneous radial rescaling of local implicit solutions for `0`-homogeneous
scalar equations and vector-valued internal-flatness constraints on finite 3-dimensional
tetrahedral complexes, together with explicit unit right-corner and single-tetrahedron complex
witnesses.

## Main definitions

- `PaperLib.PiecewiseFlat.radialScale`, `PaperLib.PiecewiseFlat.radialProj`,
  `PaperLib.PiecewiseFlat.posHomogeneousImplicitConstraint`,
  `PaperLib.PiecewiseFlat.rightCornerTetMetric`, `PaperLib.PiecewiseFlat.tetEdgeEndpoints`,
  `PaperLib.PiecewiseFlat.singleTetComplex`.

## Main results

- `PaperLib.PiecewiseFlat.radialScale_smul`, `PaperLib.PiecewiseFlat.radialProj_smul`,
  `PaperLib.PiecewiseFlat.posHomogeneousImplicitConstraint_zero`,
  `PaperLib.PiecewiseFlat.isInvertible_coprod_inr`,
  `PaperLib.PiecewiseFlat.exists_posHomogeneous_implicitScalarConstraint`,
  `PaperLib.PiecewiseFlat.TetrahedralComplex3D.exists_posHomogeneous_internalFlatness`.
- `PaperLib.PiecewiseFlat.rightCornerTetMetric_of_zero_mem`,
  `PaperLib.PiecewiseFlat.rightCornerTetMetric_of_zero_not_mem`,
  `PaperLib.PiecewiseFlat.rightCornerTetMetric_pos`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerFaceMinor_rightCornerTetMetric`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerDet_rightCornerTetMetric`,
  `PaperLib.PiecewiseFlat.isEuclideanTetMetric_rightCornerTetMetric`,
  `PaperLib.PiecewiseFlat.tetVolume_rightCornerTetMetric`,
  `PaperLib.PiecewiseFlat.tetDihedralAngle_rightCornerTetMetric_leg`,
  `PaperLib.PiecewiseFlat.tetDihedralAngle_rightCornerTetMetric_hyp`.
- `PaperLib.PiecewiseFlat.tetEdgeEndpoints_spec`,
  `PaperLib.PiecewiseFlat.tetEdgeEndpoints_fst_lt_snd`,
  `PaperLib.PiecewiseFlat.tetEdgeEndpoints_fst_ne_snd`,
  `PaperLib.PiecewiseFlat.singleTetComplex_edgeSrc`,
  `PaperLib.PiecewiseFlat.singleTetComplex_edgeTgt`,
  `PaperLib.PiecewiseFlat.singleTetComplex_tetVert`,
  `PaperLib.PiecewiseFlat.singleTetComplex_tetEdge`,
  `PaperLib.PiecewiseFlat.isSimplicial_singleTetComplex`,
  `PaperLib.PiecewiseFlat.isEuclideanMetric_singleTetComplex_rightCorner`,
  `PaperLib.PiecewiseFlat.vertexDualVolume_singleTetComplex_rightCorner`,
  `PaperLib.PiecewiseFlat.edgeDualVolume_singleTetComplex_rightCorner`,
  `PaperLib.PiecewiseFlat.fderiv_reggeAction_singleTetComplex`.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, Springer, 2012,
  DOI `10.1007/978-1-4419-9982-5`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  ISBN `978-3-540-64324-1`, DOI `10.1007/978-3-662-12494-9`.
- J. Cheeger, W. Müller, and R. Schrader, *On the curvature of piecewise flat spaces*, Comm. Math.
  Phys. **92** (1984), 405–454, DOI `10.1007/bf01210729`.
- T. Regge, *General relativity without coordinates*, Nuovo Cimento **19** (1961), 558–571,
  DOI `10.1007/bf02733251`.
-/

public section

open scoped Topology ContDiff

namespace PaperLib.PiecewiseFlat

/-! ### 1. Positively `1`-Homogeneous Implicit Scalar and Internal-Flatness Constraints -/

section ImplicitHomogeneousConstraint

/-- Linear radial scale functional `s(x) = (∑ i, x i) / (∑ i, x₀ i)` normalizing `x₀` to `1`. -/
noncomputable def radialScale {κ : Type*} [Fintype κ] (x₀ x : κ → ℝ) : ℝ :=
  (∑ i : κ, x i) / (∑ i : κ, x₀ i)

@[simp] theorem radialScale_zero {κ : Type*} [Fintype κ] (x₀ : κ → ℝ) :
    radialScale x₀ 0 = 0 := by
  simp [radialScale]

/-- `PaperLib.PiecewiseFlat.radialScale` is homogeneous of degree `1` under scalar
multiplication. -/
theorem radialScale_smul {κ : Type*} [Fintype κ] (x₀ : κ → ℝ) (c : ℝ) (x : κ → ℝ) :
    radialScale x₀ (c • x) = c * radialScale x₀ x := by
  simp only [radialScale, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Radial projection `x ↦ (radialScale x₀ x)⁻¹ • x` onto the affine hyperplane through `x₀`. -/
noncomputable def radialProj {κ : Type*} [Fintype κ] (x₀ x : κ → ℝ) : κ → ℝ :=
  (radialScale x₀ x)⁻¹ • x

@[simp] theorem radialProj_zero {κ : Type*} [Fintype κ] (x₀ : κ → ℝ) :
    radialProj x₀ 0 = 0 := by
  simp [radialProj]

/-- `PaperLib.PiecewiseFlat.radialProj` is invariant under positive scalar rescaling. -/
theorem radialProj_smul {κ : Type*} [Fintype κ] (x₀ : κ → ℝ) {c : ℝ} (hc : 0 < c)
    (x : κ → ℝ) :
    radialProj x₀ (c • x) = radialProj x₀ x := by
  simp only [radialProj, radialScale_smul, mul_inv]
  rw [mul_comm c⁻¹, mul_smul, inv_smul_smul₀ hc.ne']

private noncomputable def radialScaleCLM {κ : Type*} [Fintype κ] (x₀ : κ → ℝ) :
    (κ → ℝ) →L[ℝ] ℝ :=
  (∑ i : κ, x₀ i)⁻¹ • ∑ i : κ, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i

private lemma radialScale_eq_clm {κ : Type*} [Fintype κ] (x₀ : κ → ℝ) :
    radialScale x₀ = radialScaleCLM x₀ := by
  ext y
  simp [radialScale, radialScaleCLM, div_eq_inv_mul, sum_apply]

private lemma radialScale_self {κ : Type*} [Fintype κ] {x₀ : κ → ℝ} (hx₀ : 0 < ∑ i : κ, x₀ i) :
    radialScale x₀ x₀ = 1 :=
  div_self hx₀.ne'

private lemma radialProj_self {κ : Type*} [Fintype κ] {x₀ : κ → ℝ} (hx₀ : 0 < ∑ i : κ, x₀ i) :
    radialProj x₀ x₀ = x₀ := by
  simp [radialProj, radialScale_self hx₀]

private lemma hasStrictFDerivAt_radialScale {κ : Type*} [Fintype κ] (x₀ x : κ → ℝ) :
    HasStrictFDerivAt (radialScale x₀) (radialScaleCLM x₀) x := by
  rw [radialScale_eq_clm]
  exact (radialScaleCLM x₀).hasStrictFDerivAt

private lemma hasStrictFDerivAt_radialProj {κ : Type*} [Fintype κ] {x₀ : κ → ℝ}
    (hx₀ : 0 < ∑ i : κ, x₀ i) :
    HasStrictFDerivAt (radialProj x₀)
      (ContinuousLinearMap.id ℝ (κ → ℝ) - (radialScaleCLM x₀).smulRight x₀) x₀ := by
  have hs := hasStrictFDerivAt_radialScale x₀ x₀
  have hs1 : radialScale x₀ x₀ = 1 := radialScale_self hx₀
  have hinv : HasStrictFDerivAt (fun x ↦ (radialScale x₀ x)⁻¹) (-(radialScaleCLM x₀)) x₀ := by
    have hinv0 : HasStrictDerivAt Inv.inv (-(1 ^ 2)⁻¹) (radialScale x₀ x₀) :=
      hs1.symm ▸ hasStrictDerivAt_inv one_ne_zero
    simpa [Function.comp_def] using hinv0.comp_hasStrictFDerivAt x₀ hs
  have hid : HasStrictFDerivAt (fun x : κ → ℝ ↦ x) (ContinuousLinearMap.id ℝ (κ → ℝ)) x₀ :=
    hasStrictFDerivAt_id x₀
  have hsmul := hinv.smul hid
  refine hsmul.congr_fderiv ?_
  ext v i
  simp [hs1, sub_eq_add_neg]

private lemma contDiffAt_radialScale {κ : Type*} [Fintype κ] {n : ℕ∞ω} {x₀ x : κ → ℝ} :
    ContDiffAt ℝ n (radialScale x₀) x := by
  rw [radialScale_eq_clm]
  exact (radialScaleCLM x₀).contDiff.contDiffAt

private lemma contDiffAt_radialProj {κ : Type*} [Fintype κ] {n : ℕ∞ω} {x₀ x : κ → ℝ}
    (hx : radialScale x₀ x ≠ 0) :
    ContDiffAt ℝ n (radialProj x₀) x :=
  (contDiffAt_radialScale.inv hx).smul contDiffAt_id

/-- The partial derivative `s₀ • id` in the second factor of `A.coprod (s₀ • id)` is invertible
whenever `s₀ ≠ 0`. -/
theorem isInvertible_coprod_inr {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (A : E₀ →L[ℝ] ℝ) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ((A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) ∘L
      ContinuousLinearMap.inr ℝ E₀ ℝ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := s₀⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
  · ext
    simp [hs₀]

/-- Explicit positively `1`-homogeneous implicit scalar constraint function constructed by
radially projecting onto the hyperplane `{x | ∑ i, x i = ∑ i, x₀ i}` and scaling the local
implicit solution `HasStrictFDerivAt.implicitFunctionOfProdDomain`. -/
noncomputable def posHomogeneousImplicitConstraint
    {κ : Type*} [Fintype κ] {g : ((κ → ℝ) × ℝ) → ℝ} {x₀ : κ → ℝ} {b₀ : ℝ}
    {A : (κ → ℝ) →L[ℝ] ℝ} {s₀ : ℝ}
    (hg : HasStrictFDerivAt g (A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) (x₀, b₀))
    (hs₀ : s₀ ≠ 0) : (κ → ℝ) → ℝ :=
  fun x ↦ radialScale x₀ x *
    hg.implicitFunctionOfProdDomain (isInvertible_coprod_inr A hs₀) (radialProj x₀ x)

/-- `PaperLib.PiecewiseFlat.posHomogeneousImplicitConstraint` vanishes at `0`. -/
@[simp] theorem posHomogeneousImplicitConstraint_zero
    {κ : Type*} [Fintype κ] {g : ((κ → ℝ) × ℝ) → ℝ} {x₀ : κ → ℝ} {b₀ : ℝ}
    {A : (κ → ℝ) →L[ℝ] ℝ} {s₀ : ℝ}
    (hg : HasStrictFDerivAt g (A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) (x₀, b₀))
    (hs₀ : s₀ ≠ 0) :
    posHomogeneousImplicitConstraint hg hs₀ 0 = 0 := by
  simp [posHomogeneousImplicitConstraint]

private lemma coprod_apply_self_eq_zero_of_homog
    {κ : Type*} [Finite κ] {g : ((κ → ℝ) × ℝ) → ℝ} {x₀ : κ → ℝ} {b₀ : ℝ}
    {A : (κ → ℝ) →L[ℝ] ℝ} {s₀ : ℝ}
    (hg : HasStrictFDerivAt g (A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) (x₀, b₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x b, g (c • x, c * b) = g (x, b)) :
    A x₀ + s₀ * b₀ = 0 := by
  have := Fintype.ofFinite κ
  let γ : ℝ → (κ → ℝ) × ℝ := fun t ↦ (t • x₀, t * b₀)
  have hγ : HasDerivAt γ (x₀, b₀) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • x₀) x₀ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x₀
    have h2 : HasDerivAt (fun t : ℝ ↦ t * b₀) b₀ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const b₀
    exact h1.prodMk h2
  have hgγ : HasDerivAt (g ∘ γ) (A x₀ + s₀ * b₀) 1 := by
    have hg' : HasFDerivAt g (A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) (γ 1) := by
      simpa [γ] using hg.hasFDerivAt
    simpa [γ] using hg'.comp_hasDerivAt (1 : ℝ) hγ
  have hconst : g ∘ γ =ᶠ[𝓝 (1 : ℝ)] fun _ : ℝ ↦ g (x₀, b₀) := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hhom t ht x₀ b₀
  have hzero : HasDerivAt (fun _ : ℝ ↦ g (x₀, b₀)) 0 1 := hasDerivAt_const (1 : ℝ) (g (x₀, b₀))
  exact (hgγ.congr_of_eventuallyEq hconst.symm).unique hzero

/-- **Positively `1`-homogeneous implicit scalar constraint theorem**: given a `0`-homogeneous
scalar constraint `g (x, b) = 0` strictly differentiable at `(x₀, b₀)` with `0 < ∑ i, x₀ i` and
nonzero partial derivative `s₀ ≠ 0` in `b`, `Φ := posHomogeneousImplicitConstraint hg hs₀` satisfies
1) global positive `1`-homogeneity `Φ (c • x) = c * Φ x` (`0 < c`),
2) exact evaluation `Φ (c • x₀) = c * b₀` (and `Φ x₀ = b₀`),
3) local zero locus `∀ᶠ x in 𝓝 (c • x₀), g (x, Φ x) = 0` (`0 < c`, including `c = 1`), and
4) exact Fréchet derivative `HasFDerivAt Φ (-s₀⁻¹ • A) x₀`. -/
theorem exists_posHomogeneous_implicitScalarConstraint
    {κ : Type*} [Fintype κ] {g : ((κ → ℝ) × ℝ) → ℝ} {x₀ : κ → ℝ} (hx₀ : 0 < ∑ i : κ, x₀ i)
    {b₀ : ℝ} {A : (κ → ℝ) →L[ℝ] ℝ} {s₀ : ℝ}
    (hg : HasStrictFDerivAt g (A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) (x₀, b₀))
    (hs₀ : s₀ ≠ 0) (hg₀ : g (x₀, b₀) = 0)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x b, g (c • x, c * b) = g (x, b)) :
    let Φ := posHomogeneousImplicitConstraint hg hs₀
    (∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x) ∧
      (Φ x₀ = b₀) ∧
      (∀ c : ℝ, 0 < c → Φ (c • x₀) = c * b₀) ∧
      (∀ᶠ x in 𝓝 x₀, g (x, Φ x) = 0) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝 (c • x₀), g (x, Φ x) = 0) ∧
      HasFDerivAt Φ (-s₀⁻¹ • A) x₀ := by
  have hinv := isInvertible_coprod_inr A hs₀
  let Φ₀ := hg.implicitFunctionOfProdDomain hinv
  let Φ := posHomogeneousImplicitConstraint hg hs₀
  have hΦ_eq (x : κ → ℝ) : Φ x = radialScale x₀ x * Φ₀ (radialProj x₀ x) := rfl
  have hΦ_hom : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x := by
    intro c hc x
    rw [hΦ_eq, radialScale_smul, radialProj_smul x₀ hc, hΦ_eq, mul_assoc]
  have hΦ₀_at : Φ₀ x₀ = b₀ :=
    eq_of_tendsto_nhds (hg.tendsto_implicitFunctionOfProdDomain hinv)
  have hΦ_at : Φ x₀ = b₀ := by
    rw [hΦ_eq, radialScale_self hx₀, one_mul, radialProj_self hx₀, hΦ₀_at]
  have hΦ_at_smul : ∀ c : ℝ, 0 < c → Φ (c • x₀) = c * b₀ := fun c hc ↦ by
    rw [hΦ_hom c hc x₀, hΦ_at]
  have hΦ₀_sol : ∀ᶠ y in 𝓝 x₀, g (y, Φ₀ y) = 0 := by
    filter_upwards [hg.eventually_apply_implicitFunctionOfProdDomain hinv] with y hy
    simpa [hg₀] using hy
  have hΦ_sol : ∀ᶠ x in 𝓝 x₀, g (x, Φ x) = 0 := by
    have hs_pos : ∀ᶠ x in 𝓝 x₀, 0 < radialScale x₀ x :=
      (hasStrictFDerivAt_radialScale x₀ x₀).continuousAt.tendsto.eventually
        (by rw [radialScale_self hx₀]; exact eventually_gt_nhds zero_lt_one)
    have hp_sol : ∀ᶠ x in 𝓝 x₀, g (radialProj x₀ x, Φ₀ (radialProj x₀ x)) = 0 :=
      (hasStrictFDerivAt_radialProj hx₀).continuousAt.tendsto.eventually
        (by simpa [radialProj_self hx₀] using hΦ₀_sol)
    filter_upwards [hs_pos, hp_sol] with x hxs hxsol
    have hrx : (radialScale x₀ x • radialProj x₀ x, radialScale x₀ x * Φ₀ (radialProj x₀ x)) =
        (x, Φ x) := by
      refine Prod.ext ?_ rfl
      simp [radialProj, smul_smul, mul_inv_cancel₀ hxs.ne']
    rw [← hrx, hhom (radialScale x₀ x) hxs (radialProj x₀ x) (Φ₀ (radialProj x₀ x)), hxsol]
  have hΦ_sol_smul : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝 (c • x₀), g (x, Φ x) = 0 := by
    intro c hc
    let Sinv : (κ → ℝ) → (κ → ℝ) := fun x ↦ c⁻¹ • x
    have hcont : ContinuousAt Sinv (c • x₀) := (continuous_const_smul c⁻¹).continuousAt
    have hpre : ∀ᶠ x in 𝓝 (c • x₀), g (c⁻¹ • x, Φ (c⁻¹ • x)) = 0 :=
      hcont.tendsto.eventually (by simpa [Sinv, smul_smul, inv_mul_cancel₀ hc.ne'] using hΦ_sol)
    filter_upwards [hpre] with x hx
    have hrewrite : (x, Φ x) = (c • (c⁻¹ • x), c * Φ (c⁻¹ • x)) := by
      refine Prod.ext ?_ ?_
      · simp [smul_smul, mul_inv_cancel₀ hc.ne']
      · rw [← hΦ_hom c hc (c⁻¹ • x), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hrewrite, hhom c hc, hx]
  have hΦ_fderiv : HasFDerivAt Φ (-s₀⁻¹ • A) x₀ := by
    have hs := hasStrictFDerivAt_radialScale x₀ x₀
    have hp := hasStrictFDerivAt_radialProj hx₀
    have hΦ₀_d := hg.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
    have hΦ₀_d' : HasStrictFDerivAt Φ₀ (-s₀⁻¹ • A) x₀ := by
      refine hΦ₀_d.congr_fderiv ?_
      have hinv_eq : ((A.coprod (s₀ • ContinuousLinearMap.id ℝ ℝ)) ∘L
          ContinuousLinearMap.inr ℝ (κ → ℝ) ℝ).inverse =
          s₀⁻¹ • ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.inverse_eq (by ext; simp [hs₀]) (by ext; simp [hs₀])
      rw [hinv_eq]
      ext v
      simp
    have hΦ₀_at_ν : HasStrictFDerivAt Φ₀ (-s₀⁻¹ • A) (radialProj x₀ x₀) := by
      rw [radialProj_self hx₀]
      exact hΦ₀_d'
    have hcomp_Φ₀ : HasStrictFDerivAt (fun x ↦ Φ₀ (radialProj x₀ x))
        ((-s₀⁻¹ • A).comp (ContinuousLinearMap.id ℝ (κ → ℝ) -
          (radialScaleCLM x₀).smulRight x₀)) x₀ :=
      hΦ₀_at_ν.comp x₀ hp
    have hprod := (hs.mul hcomp_Φ₀).hasFDerivAt
    have heuler : A x₀ + s₀ * b₀ = 0 := coprod_apply_self_eq_zero_of_homog hg hhom
    refine hprod.congr_fderiv ?_
    ext v
    have heuler' : -s₀⁻¹ * A x₀ = b₀ := by
      have hAx : A x₀ = -(s₀ * b₀) := eq_neg_of_add_eq_zero_left heuler
      rw [hAx]
      field_simp
    simp only [radialScale_self hx₀, radialProj_self hx₀, hΦ₀_at, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_sub, map_smul, one_smul]
    calc
      -s₀⁻¹ * A v - radialScaleCLM x₀ v * (-s₀⁻¹ * A x₀) + b₀ * radialScaleCLM x₀ v
        = -s₀⁻¹ * A v - radialScaleCLM x₀ v * b₀ + b₀ * radialScaleCLM x₀ v := by rw [heuler']
      _ = -s₀⁻¹ * A v := by ring
  exact ⟨hΦ_hom, hΦ_at, hΦ_at_smul, hΦ_sol, hΦ_sol_smul, hΦ_fderiv⟩

namespace TetrahedralComplex3D

/-- **Vector-valued positive `1`-homogeneity of implicit internal-flatness constraints** on a
tetrahedral complex `C` with edge partition `E_ext ⊕ E_int ≃ E` (`Nonempty E_ext`): if `(x₀, y₀)`
defines an admissible Euclidean metric with `ε_int(x₀, y₀) = 0` and invertible internal Jacobian
`D_2 ε_int(x₀, y₀)`, then there exists a `C^1` map `Φ : (E_ext → ℝ) → (E_int → ℝ)` on an open cone
containing `x₀` such that `Φ x₀ = y₀`, `Φ (c • x) = c • Φ x` (`0 < c`), the lifted metric is
Euclidean, and `ε_int(x, Φ x) = 0`. -/
theorem exists_posHomogeneous_internalFlatness
    {V E T E_ext E_int : Type*} [Finite E] [DecidableEq E] [Fintype T]
    [Fintype E_ext] [Nonempty E_ext] [Fintype E_int]
    (C : TetrahedralComplex3D V E T) (equiv : E_ext ⊕ E_int ≃ E)
    (x₀ : E_ext → ℝ) (y₀ : E_int → ℝ)
    (hE : C.IsEuclideanMetric (Sum.elim x₀ y₀ ∘ equiv.symm))
    (hF_int : ∀ e : E_int, C.deficitAngle (Sum.elim x₀ y₀ ∘ equiv.symm) (equiv (Sum.inr e)) = 0)
    (hinv : (fderiv ℝ (fun p : (E_ext → ℝ) × (E_int → ℝ) ↦
        fun e : E_int ↦ C.deficitAngle (Sum.elim p.1 p.2 ∘ equiv.symm) (equiv (Sum.inr e)))
          (x₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ (E_ext → ℝ) (E_int → ℝ)).IsInvertible) :
    ∃ (U : Set (E_ext → ℝ)) (Φ : (E_ext → ℝ) → (E_int → ℝ)),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ c : ℝ, 0 < c → ∀ x ∈ U, c • x ∈ U) ∧
        ContDiffOn ℝ 1 Φ U ∧ Φ x₀ = y₀ ∧
        (∀ c : ℝ, 0 < c → ∀ x ∈ U, Φ (c • x) = c • Φ x) ∧
        (∀ x ∈ U, C.IsEuclideanMetric (Sum.elim x (Φ x) ∘ equiv.symm)) ∧
        (∀ x ∈ U, ∀ e : E_int,
          C.deficitAngle (Sum.elim x (Φ x) ∘ equiv.symm) (equiv (Sum.inr e)) = 0) := by
  have := Fintype.ofFinite E
  let liftCLM : (E_ext → ℝ) × (E_int → ℝ) →L[ℝ] (E → ℝ) :=
    ContinuousLinearMap.pi fun e ↦ match equiv.symm e with
      | Sum.inl a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _)
      | Sum.inr b => (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)
  have hliftCLM (p : (E_ext → ℝ) × (E_int → ℝ)) : liftCLM p = Sum.elim p.1 p.2 ∘ equiv.symm := by
    ext e
    dsimp [liftCLM]
    cases equiv.symm e <;> simp
  let εint : ((E_ext → ℝ) × (E_int → ℝ)) → (E_int → ℝ) :=
    fun p e ↦ C.deficitAngle (Sum.elim p.1 p.2 ∘ equiv.symm) (equiv (Sum.inr e))
  have hcd_εint : ContDiffAt ℝ 1 εint (x₀, y₀) := by
    refine contDiffAt_pi.mpr fun e ↦ ?_
    have hcomp : (fun p : (E_ext → ℝ) × (E_int → ℝ) ↦ εint p e) =
        (fun ℓ ↦ C.deficitAngle ℓ (equiv (Sum.inr e))) ∘ liftCLM := by
      ext p
      simp [εint, hliftCLM]
    have hcd0 : ContDiffAt ℝ 1 (fun ℓ ↦ C.deficitAngle ℓ (equiv (Sum.inr e)))
        (liftCLM (x₀, y₀)) := by
      rw [hliftCLM]
      exact C.contDiffAt_deficitAngle (n := 1) hE (equiv (Sum.inr e))
    rw [hcomp]
    exact hcd0.comp (x₀, y₀) liftCLM.contDiff.contDiffAt
  let Φ₀ : (E_ext → ℝ) → (E_int → ℝ) := hcd_εint.implicitFunction one_ne_zero hinv
  have hΦ₀_at : Φ₀ x₀ = y₀ := hcd_εint.implicitFunction_apply_self one_ne_zero hinv
  have hΦ₀_cd : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 Φ₀ x :=
    (hcd_εint.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)
  have hΦ₀_sol : ∀ᶠ x in 𝓝 x₀, εint (x, Φ₀ x) = 0 := by
    have h0 : εint (x₀, y₀) = 0 := by
      ext e
      exact hF_int e
    filter_upwards [hcd_εint.eventually_apply_implicitFunction one_ne_zero hinv] with x hx
    simpa [h0] using hx
  have hΦ₀_eucl : ∀ᶠ x in 𝓝 x₀,
      C.IsEuclideanMetric (Sum.elim x (Φ₀ x) ∘ equiv.symm) := by
    have hcont_pair : ContinuousAt (fun x : E_ext → ℝ ↦ liftCLM (x, Φ₀ x)) x₀ :=
      liftCLM.continuous.continuousAt.comp
        (continuousAt_id.prodMk
          (hcd_εint.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt)
    have hopen : ∀ᶠ ℓ in 𝓝 (Sum.elim x₀ y₀ ∘ equiv.symm), C.IsEuclideanMetric ℓ :=
      C.isOpen_isEuclideanMetric.mem_nhds hE
    have hev := hcont_pair.tendsto.eventually (by rwa [hliftCLM, hΦ₀_at])
    filter_upwards [hev] with x hx
    rwa [hliftCLM] at hx
  obtain ⟨B, hB_sub, hB_open, hx₀B⟩ := mem_nhds_iff.mp (hΦ₀_cd.and (hΦ₀_sol.and hΦ₀_eucl))
  have hx₀_sum : 0 < ∑ i : E_ext, x₀ i := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hi := hE.edge_pos (equiv (Sum.inl i))
    simpa using hi
  let s : (E_ext → ℝ) → ℝ := radialScale x₀
  let ν : (E_ext → ℝ) → (E_ext → ℝ) := radialProj x₀
  let U : Set (E_ext → ℝ) := {x | 0 < s x} ∩ ν ⁻¹' B
  let Φ : (E_ext → ℝ) → (E_int → ℝ) := fun x ↦ s x • Φ₀ (ν x)
  have hs_cont : Continuous s := by
    change Continuous (radialScale x₀)
    rw [radialScale_eq_clm]
    exact (radialScaleCLM x₀).continuous
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxs, hxB⟩
    have hν_cont : ContinuousAt ν x := (contDiffAt_radialProj (n := 1) hxs.ne').continuousAt
    have h1 : {y | 0 < s y} ∈ 𝓝 x := (isOpen_lt continuous_const hs_cont).mem_nhds hxs
    have h2 : ν ⁻¹' B ∈ 𝓝 x := hν_cont.preimage_mem_nhds (hB_open.mem_nhds hxB)
    exact Filter.inter_mem h1 h2
  have hx₀U : x₀ ∈ U :=
    ⟨by simp [s, radialScale_self hx₀_sum], by simp [ν, radialProj_self hx₀_sum, hx₀B]⟩
  have hU_cone : ∀ c : ℝ, 0 < c → ∀ x ∈ U, c • x ∈ U := by
    intro c hc x ⟨hxs, hxB⟩
    exact ⟨by simpa [s, radialScale_smul] using mul_pos hc hxs,
      by simpa [ν, radialProj_smul x₀ hc] using hxB⟩
  have hΦ_cd : ContDiffOn ℝ 1 Φ U := by
    intro x ⟨hxs, hxB⟩
    have hΦ₀_at_ν : ContDiffAt ℝ 1 Φ₀ (ν x) := (hB_sub hxB).1
    have hν_cd : ContDiffAt ℝ 1 ν x := contDiffAt_radialProj hxs.ne'
    exact (contDiffAt_radialScale.smul (hΦ₀_at_ν.comp x hν_cd)).contDiffWithinAt
  have hΦ_at : Φ x₀ = y₀ := by
    simp [Φ, s, ν, radialScale_self hx₀_sum, radialProj_self hx₀_sum, hΦ₀_at]
  have hΦ_hom : ∀ c : ℝ, 0 < c → ∀ x ∈ U, Φ (c • x) = c • Φ x := by
    intro c hc x _
    simp only [Φ, s, ν, radialScale_smul, radialProj_smul x₀ hc, mul_smul]
  have hlift_eq (x : E_ext → ℝ) (hxs : 0 < s x) :
      Sum.elim x (Φ x) ∘ equiv.symm = s x • (Sum.elim (ν x) (Φ₀ (ν x)) ∘ equiv.symm) := by
    ext e
    cases h : equiv.symm e with
    | inl a =>
      simp only [Function.comp_apply, h, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, ν, radialProj]
      rw [← mul_assoc, mul_inv_cancel₀ hxs.ne', one_mul]
    | inr b =>
      simp [h, Φ]
  refine ⟨U, Φ, hU_open, hx₀U, hU_cone, hΦ_cd, hΦ_at, hΦ_hom, ?_, ?_⟩
  · intro x ⟨hxs, hxB⟩
    rw [hlift_eq x hxs]
    exact (hB_sub hxB).2.2.smul hxs
  · intro x ⟨hxs, hxB⟩ e
    rw [hlift_eq x hxs, C.deficitAngle_smul hxs.ne']
    exact congrArg (fun f : E_int → ℝ ↦ f e) (hB_sub hxB).2.1

end TetrahedralComplex3D

end ImplicitHomogeneousConstraint

/-! ### 2. Right-Corner Tetrahedron and Single-Tetrahedron Complex Witnesses -/

section Witnesses

/-- Unit right-corner Euclidean tetrahedron metric: legs `{0, 1}`, `{0, 2}`, `{0, 3}` have length
`1` and hypotenuse edges `{1, 2}`, `{1, 3}`, `{2, 3}` have length `√2`. -/
noncomputable def rightCornerTetMetric : TetEdge → ℝ := fun e ↦
  if (0 : Fin 4) ∈ e.1 then 1 else Real.sqrt 2

/-- Any leg edge of `rightCornerTetMetric` incident to vertex `0` has length `1`. -/
theorem rightCornerTetMetric_of_zero_mem {e : TetEdge} (h : (0 : Fin 4) ∈ e.1) :
    rightCornerTetMetric e = 1 := by
  simp [rightCornerTetMetric, h]

/-- Any hypotenuse edge of `rightCornerTetMetric` not incident to vertex `0` has length `√2`. -/
theorem rightCornerTetMetric_of_zero_not_mem {e : TetEdge} (h : (0 : Fin 4) ∉ e.1) :
    rightCornerTetMetric e = Real.sqrt 2 := by
  simp [rightCornerTetMetric, h]

/-- Every edge of `rightCornerTetMetric` has strictly positive length. -/
theorem rightCornerTetMetric_pos (e : TetEdge) : 0 < rightCornerTetMetric e := by
  unfold rightCornerTetMetric
  split_ifs <;> positivity

private lemma rightCornerTetMetric_sq :
    tetEdgeLenSq rightCornerTetMetric 0 1 = 1 ∧
      tetEdgeLenSq rightCornerTetMetric 0 2 = 1 ∧
      tetEdgeLenSq rightCornerTetMetric 0 3 = 1 ∧
      tetEdgeLenSq rightCornerTetMetric 1 2 = 2 ∧
      tetEdgeLenSq rightCornerTetMetric 1 3 = 2 ∧
      tetEdgeLenSq rightCornerTetMetric 2 3 = 2 ∧
      tetEdgeLenSq rightCornerTetMetric 1 0 = 1 ∧
      tetEdgeLenSq rightCornerTetMetric 2 0 = 1 ∧
      tetEdgeLenSq rightCornerTetMetric 3 0 = 1 ∧
      tetEdgeLenSq rightCornerTetMetric 2 1 = 2 ∧
      tetEdgeLenSq rightCornerTetMetric 3 1 = 2 ∧
      tetEdgeLenSq rightCornerTetMetric 3 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [tetEdgeLenSq_of_ne _ (by decide)]; unfold rightCornerTetMetric) <;>
    norm_num [coe_mkTetEdge, Sym2.mem_iff]

/-- Principal face minors of `rightCornerTetMetric`: `D_0 = -12` and `D_1 = D_2 = D_3 = -4`. -/
theorem tetCayleyMengerFaceMinor_rightCornerTetMetric (k : Fin 4) :
    tetCayleyMengerFaceMinor rightCornerTetMetric k = if k = 0 then -12 else -4 := by
  obtain ⟨h01, h02, _, h12, h13, h23, _, h20, h30, _, h31, _⟩ := rightCornerTetMetric_sq
  fin_cases k
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 1) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12, h23, h31]
    norm_num
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 0) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h02, h23, h30]
    norm_num
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 0) (b := 1) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h01, h13, h30]
    norm_num
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h01, h12, h20]
    norm_num

/-- Cayley–Menger determinant of `rightCornerTetMetric` equals `8`. -/
theorem tetCayleyMengerDet_rightCornerTetMetric :
    tetCayleyMengerDet rightCornerTetMetric = 8 := by
  obtain ⟨h01, h02, h03, h12, h13, h23, _, _, _, _, _, _⟩ := rightCornerTetMetric_sq
  have hjac := tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add rightCornerTetMetric
    (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcof : tetCayleyMengerCofactor rightCornerTetMetric 2 3 = 0 := by
    rw [tetCayleyMengerCofactor_eq_poly _ (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h01, h02, h03, h23, h12, h13]
    norm_num
  have hlen : rightCornerTetMetric (mkTetEdge 0 1 (by decide)) = 1 := by
    unfold rightCornerTetMetric
    norm_num
  rw [tetCayleyMengerFaceMinor_rightCornerTetMetric,
    tetCayleyMengerFaceMinor_rightCornerTetMetric, hcof, hlen] at hjac
  norm_num at hjac
  linarith

/-- Positive witness: `rightCornerTetMetric` belongs to `IsEuclideanTetMetric`. -/
theorem isEuclideanTetMetric_rightCornerTetMetric :
    IsEuclideanTetMetric rightCornerTetMetric := by
  refine ⟨fun e ↦ ?_, fun k ↦ ?_, ?_⟩
  · unfold rightCornerTetMetric
    split_ifs <;> positivity
  · rw [tetCayleyMengerFaceMinor_rightCornerTetMetric]
    split_ifs <;> norm_num
  · rw [tetCayleyMengerDet_rightCornerTetMetric]
    norm_num

/-- The unit right-corner tetrahedron metric has volume `1 / 6`. -/
theorem tetVolume_rightCornerTetMetric : tetVolume rightCornerTetMetric = 1 / 6 := by
  rw [tetVolume_def, tetCayleyMengerDet_rightCornerTetMetric,
    show (8 : ℝ) / 288 = (1 / 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Every leg edge `{0, m}` (`m ≠ 0`) of `rightCornerTetMetric` has interior dihedral angle
`π / 2`. -/
theorem tetDihedralAngle_rightCornerTetMetric_leg {m : Fin 4} (hm : m ≠ 0) :
    tetDihedralAngle rightCornerTetMetric (mkTetEdge 0 m hm.symm) = Real.pi / 2 := by
  obtain ⟨h01, h02, h03, h12, h13, h23, _, _, _, h21, h31, h32⟩ := rightCornerTetMetric_sq
  fin_cases m
  · exact absurd rfl hm
  · rw [tetDihedralAngle_mkTetEdge _ (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      tetDihedralAngleOpp_def, tetDihedralCosOpp_def,
      tetCayleyMengerCofactor_eq_poly _ (i := 0) (j := 1) (k := 2) (l := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h01, h02, h03, h23, h12, h13]
    norm_num [Real.arccos_zero]
  · rw [tetDihedralAngle_mkTetEdge _ (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      tetDihedralAngleOpp_def, tetDihedralCosOpp_def,
      tetCayleyMengerCofactor_eq_poly _ (i := 0) (j := 2) (k := 1) (l := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h02, h01, h03, h13, h21, h23]
    norm_num [Real.arccos_zero]
  · rw [tetDihedralAngle_mkTetEdge _ (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      tetDihedralAngleOpp_def, tetDihedralCosOpp_def,
      tetCayleyMengerCofactor_eq_poly _ (i := 0) (j := 3) (k := 1) (l := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h03, h01, h02, h12, h31, h32]
    norm_num [Real.arccos_zero]

/-- Every hypotenuse edge `{m, n}` (`m ≠ 0`, `n ≠ 0`, `m ≠ n`) of `rightCornerTetMetric` has
interior dihedral angle `arccos (1 / √3)`. -/
theorem tetDihedralAngle_rightCornerTetMetric_hyp {m n : Fin 4}
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) :
    tetDihedralAngle rightCornerTetMetric (mkTetEdge m n hmn) =
      Real.arccos (1 / Real.sqrt 3) := by
  obtain ⟨h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32⟩ := rightCornerTetMetric_sq
  have hsqrt48 : (4 : ℝ) / Real.sqrt 48 = 1 / Real.sqrt 3 := by
    rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    field_simp
  fin_cases m <;> fin_cases n <;> first
    | exact absurd rfl hm
    | exact absurd rfl hn
    | exact absurd rfl hmn
    | (rw [tetDihedralAngle_mkTetEdge _ (k := 0) (l := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        tetDihedralAngleOpp_def, tetDihedralCosOpp_def,
        tetCayleyMengerFaceMinor_rightCornerTetMetric,
        tetCayleyMengerFaceMinor_rightCornerTetMetric,
        tetCayleyMengerCofactor_eq_poly _ (i := 1) (j := 2) (k := 0) (l := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h12, h10, h13, h03, h20, h23]; norm_num [hsqrt48])
    | (rw [tetDihedralAngle_mkTetEdge _ (k := 0) (l := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        tetDihedralAngleOpp_def, tetDihedralCosOpp_def,
        tetCayleyMengerFaceMinor_rightCornerTetMetric,
        tetCayleyMengerFaceMinor_rightCornerTetMetric,
        tetCayleyMengerCofactor_eq_poly _ (i := 1) (j := 3) (k := 0) (l := 2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h13, h10, h12, h02, h30, h32]; norm_num [hsqrt48])
    | (rw [tetDihedralAngle_mkTetEdge _ (k := 0) (l := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        tetDihedralAngleOpp_def, tetDihedralCosOpp_def,
        tetCayleyMengerFaceMinor_rightCornerTetMetric,
        tetCayleyMengerFaceMinor_rightCornerTetMetric,
        tetCayleyMengerCofactor_eq_poly _ (i := 2) (j := 3) (k := 0) (l := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h23, h20, h21, h01, h30, h31]; norm_num [hsqrt48])

/-- Ordered endpoint pair `(min, max)` of a tetrahedral edge `e : TetEdge`. -/
def tetEdgeEndpoints (e : TetEdge) : Fin 4 × Fin 4 :=
  have hne : (Finset.univ.filter (fun v : Fin 4 ↦ v ∈ e.1)).Nonempty := by
    rcases e with ⟨x, hx⟩
    revert hx
    refine Sym2.ind (fun a b _ ↦ ⟨a, by simp⟩) x
  ((Finset.univ.filter (fun v : Fin 4 ↦ v ∈ e.1)).min' hne,
    (Finset.univ.filter (fun v : Fin 4 ↦ v ∈ e.1)).max' hne)

/-- Endpoints returned by `tetEdgeEndpoints` recover the unordered edge `s(i, j)`. -/
theorem tetEdgeEndpoints_spec {i j : Fin 4} (hij : i ≠ j) :
    s((tetEdgeEndpoints (mkTetEdge i j hij)).1, (tetEdgeEndpoints (mkTetEdge i j hij)).2) =
      s(i, j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (revert hij; decide)

/-- The first endpoint returned by `tetEdgeEndpoints` is strictly smaller than the second. -/
theorem tetEdgeEndpoints_fst_lt_snd (e : TetEdge) :
    (tetEdgeEndpoints e).1 < (tetEdgeEndpoints e).2 := by
  rcases e with ⟨x, hx⟩
  revert hx
  refine Sym2.ind (fun a b hab ↦ ?_) x
  have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hab
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | (revert hab; decide)

/-- The two endpoints returned by `tetEdgeEndpoints` are distinct. -/
theorem tetEdgeEndpoints_fst_ne_snd (e : TetEdge) :
    (tetEdgeEndpoints e).1 ≠ (tetEdgeEndpoints e).2 :=
  (tetEdgeEndpoints_fst_lt_snd e).ne

/-- The canonical single-tetrahedron 3-dimensional complex on `Fin 4`, `TetEdge`, `Unit`. -/
@[expose] def singleTetComplex : TetrahedralComplex3D (Fin 4) TetEdge Unit where
  edgeSrc e := (tetEdgeEndpoints e).1
  edgeTgt e := (tetEdgeEndpoints e).2
  tetVert _ i := i
  tetEdge _ e := e
  tetEdge_endpoints _ _ _ hij := tetEdgeEndpoints_spec hij
  exists_tet_of_vert v := ⟨(), v, rfl⟩
  exists_tet_of_edge e := ⟨(), e, rfl⟩

/-- Source vertex of an edge in `singleTetComplex`. -/
theorem singleTetComplex_edgeSrc (e : TetEdge) :
    singleTetComplex.edgeSrc e = (tetEdgeEndpoints e).1 := rfl

/-- Target vertex of an edge in `singleTetComplex`. -/
theorem singleTetComplex_edgeTgt (e : TetEdge) :
    singleTetComplex.edgeTgt e = (tetEdgeEndpoints e).2 := rfl

/-- Vertex map of the unique tetrahedron in `singleTetComplex`. -/
@[simp, grind =] theorem singleTetComplex_tetVert (t : Unit) (i : Fin 4) :
    singleTetComplex.tetVert t i = i := rfl

/-- Edge map of the unique tetrahedron in `singleTetComplex`. -/
@[simp, grind =] theorem singleTetComplex_tetEdge (t : Unit) (e : TetEdge) :
    singleTetComplex.tetEdge t e = e := rfl

/-- `singleTetComplex` is a strict simplicial 3-complex. -/
theorem isSimplicial_singleTetComplex : singleTetComplex.IsSimplicial :=
  singleTetComplex.isSimplicial_iff_injective.mpr fun _ _ _ h ↦ h

/-- `rightCornerTetMetric` is an admissible Euclidean metric on `singleTetComplex`. -/
theorem isEuclideanMetric_singleTetComplex_rightCorner :
    singleTetComplex.IsEuclideanMetric rightCornerTetMetric := by
  intro t
  rw [TetrahedralComplex3D.localMetric_def]
  exact isEuclideanTetMetric_rightCornerTetMetric

/-- Every vertex of `singleTetComplex` under `rightCornerTetMetric` has positive dual volume
`1 / 24`. -/
theorem vertexDualVolume_singleTetComplex_rightCorner (v : Fin 4) :
    singleTetComplex.vertexDualVolume rightCornerTetMetric v = 1 / 24 := by
  rw [TetrahedralComplex3D.vertexDualVolume_def, Fintype.sum_unique,
    TetrahedralComplex3D.localMetric_def]
  change (1 / 4 : ℝ) * ∑ i : Fin 4,
      (if i = v then tetVolume rightCornerTetMetric else 0) = 1 / 24
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tetVolume_rightCornerTetMetric]
  norm_num

/-- Every edge of `singleTetComplex` under `rightCornerTetMetric` has positive capped dual volume
`1 / 24`. -/
theorem edgeDualVolume_singleTetComplex_rightCorner (e : TetEdge) :
    singleTetComplex.edgeDualVolume rightCornerTetMetric e = 1 / 24 := by
  rw [TetrahedralComplex3D.edgeDualVolume_def,
    vertexDualVolume_singleTetComplex_rightCorner,
    vertexDualVolume_singleTetComplex_rightCorner]
  norm_num

/-- Witness check of the Regge variational identity on `singleTetComplex` at
`rightCornerTetMetric`. -/
theorem fderiv_reggeAction_singleTetComplex (δ : TetEdge → ℝ) :
    fderiv ℝ singleTetComplex.reggeAction rightCornerTetMetric δ =
      ∑ e : TetEdge, singleTetComplex.deficitAngle rightCornerTetMetric e * δ e :=
  singleTetComplex.fderiv_reggeAction_apply isEuclideanMetric_singleTetComplex_rightCorner δ

end Witnesses

end PaperLib.PiecewiseFlat
