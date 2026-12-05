module

public import PaperLib.Optimization.FirstOrder.PairwiseConditionalGradient.SelfConcordant
public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Self-Concordant Barriers, Hessian Metrics, Dikin Ellipsoids, and Dikin-Amenability

Paper-independent, universe-polymorphic theory of local Riemannian/Hessian metrics, Dikin
ellipsoids, local symmetrizations, Loewner equivalence, relative convexity/smoothness, matrix
directional derivatives, and the hierarchy of self-concordance and Dikin-amenability conditions
on convex subsets of `EuclideanSpace ℝ ι`, proven under standard Lean axioms:

1. **Local geometry, Dikin ellipsoids, local symmetrization, and Loewner equivalence**:
   `Optimization.localInner`, `Optimization.localNorm`, `Optimization.dikinEllipsoid`,
   `Optimization.localSymmetrization`, `Optimization.dikinProposal`,
   `Optimization.IsLoewnerEquivOn`, `Optimization.AreLoewnerEquivOn`, and
   `Optimization.IsRelativelyConvexSmoothOn`, with Cauchy–Schwarz, triangle inequality, convexity
   and scaling of Dikin ellipsoids, involution symmetry of local symmetrization, and equivalence
   laws for Loewner equivalence.
2. **Matrix directional derivatives and Frobenius norm**:
   `Optimization.matDeriv`, `Optimization.matSecondDeriv`, `Optimization.frobeniusSq`, and
   `Optimization.frobeniusNormMat`, with the entrywise sum-of-squares identity and nonnegativity.
3. **Self-concordance hierarchy and Dikin-amenability**:
   `Optimization.IsBoundaryBlowUp`, `Optimization.IsSelfConcordantBarrier`,
   `Optimization.IsNuSelfConcordantBarrier`, `Optimization.IsSelfConcordantMetric`,
   `Optimization.IsNuSelfConcordantMetric`, `Optimization.IsHighlySelfConcordantBarrier`,
   `Optimization.IsStrongSCMetric`, `Optimization.IsLowerTraceSCMetric`,
   `Optimization.IsStrongLowerTraceSCMetric`, `Optimization.IsAverageSCMetric`,
   `Optimization.IsStrongAverageSCMetric`, `Optimization.IsNuBarSymmetric`,
   `Optimization.IsDikinAmenable`, and `Optimization.IsNuDikinAmenable`, together with the
   barrier-parameter dual-norm equivalence, strong-to-standard metric implications, symmetry
   monotonicity, and the one-dimensional logarithmic barrier witness on the nonnegative half-line.

## Main declarations

- `Optimization.localInner`, `Optimization.localNorm`, `Optimization.dikinEllipsoid`,
  `Optimization.localSymmetrization`, `Optimization.dikinProposal`,
  `Optimization.IsLoewnerEquivOn`, `Optimization.AreLoewnerEquivOn`,
  `Optimization.IsRelativelyConvexSmoothOn`.
- `Optimization.matDeriv`, `Optimization.matSecondDeriv`, `Optimization.frobeniusSq`,
  `Optimization.frobeniusNormMat`, `Optimization.frobeniusSq_eq_sum_sq`.
- `Optimization.IsBoundaryBlowUp`, `Optimization.IsSelfConcordantBarrier`,
  `Optimization.IsNuSelfConcordantBarrier`, `Optimization.IsSelfConcordantMetric`,
  `Optimization.IsNuSelfConcordantMetric`, `Optimization.IsHighlySelfConcordantBarrier`,
  `Optimization.IsStrongSCMetric`, `Optimization.IsLowerTraceSCMetric`,
  `Optimization.IsStrongLowerTraceSCMetric`, `Optimization.IsAverageSCMetric`,
  `Optimization.IsStrongAverageSCMetric`, `Optimization.IsNuBarSymmetric`,
  `Optimization.IsDikinAmenable`, `Optimization.IsNuDikinAmenable`.
- `Optimization.localInner_le_mul_localNorm_of_posSemidef`,
  `Optimization.localNorm_add_le_of_posSemidef`,
  `Optimization.localNorm_hessianMat_eq_hessianLocalNorm`,
  `Optimization.convex_dikinEllipsoid_of_posSemidef`, `Optimization.dikinEllipsoid_smul`,
  `Optimization.barrierParam_iff_dualNorm_sq`,
  `Optimization.IsStrongLowerTraceSCMetric.isLowerTraceSCMetric`,
  `Optimization.IsStrongAverageSCMetric.isAverageSCMetric`,
  `Optimization.IsNuBarSymmetric.mono`,
  `Optimization.isNuSelfConcordantBarrier_negLog_halfLine`,
  `Optimization.isNuBarSymmetric_hessianMat_negLog_halfLine`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology
open PaperLib.Optimization

namespace Optimization

/-! ### 1. Local Geometry, Dikin Ellipsoids, Local Symmetrization, and Loewner Equivalence -/

section LocalGeometry

variable {ι : Type*} [Fintype ι]

/-- Local bilinear form `⟨u, v⟩_{g(x)} = uᵀ g(x) v` induced by a matrix field `g` at `x`. -/
def localInner (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x u v : EuclideanSpace ℝ ι) : ℝ :=
  u.ofLp ⬝ᵥ (g x *ᵥ v.ofLp)

theorem localInner_def (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x u v : EuclideanSpace ℝ ι) :
    localInner g x u v = u.ofLp ⬝ᵥ (g x *ᵥ v.ofLp) := by rfl

@[simp, grind =] theorem localInner_zero_left (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x v : EuclideanSpace ℝ ι) : localInner g x 0 v = 0 := by simp [localInner_def]

@[simp, grind =] theorem localInner_zero_right (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u : EuclideanSpace ℝ ι) : localInner g x u 0 = 0 := by simp [localInner_def]

@[simp, grind =] theorem localInner_neg_left (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u v : EuclideanSpace ℝ ι) : localInner g x (-u) v = -localInner g x u v := by
  simp [localInner_def]

@[simp, grind =] theorem localInner_neg_right (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u v : EuclideanSpace ℝ ι) : localInner g x u (-v) = -localInner g x u v := by
  simp [localInner_def, Matrix.mulVec_neg]

@[simp, grind =] theorem localInner_smul_left (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    localInner g x (c • u) v = c * localInner g x u v := by simp [localInner_def, smul_dotProduct]

@[simp, grind =] theorem localInner_smul_right (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    localInner g x u (c • v) = c * localInner g x u v := by
  simp [localInner_def, Matrix.mulVec_smul, dotProduct_smul]

theorem localInner_add_left (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u₁ u₂ v : EuclideanSpace ℝ ι) :
    localInner g x (u₁ + u₂) v = localInner g x u₁ v + localInner g x u₂ v := by
  simp [localInner_def, add_dotProduct]

theorem localInner_add_right (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u v₁ v₂ : EuclideanSpace ℝ ι) :
    localInner g x u (v₁ + v₂) = localInner g x u v₁ + localInner g x u v₂ := by
  simp [localInner_def, Matrix.mulVec_add, dotProduct_add]

/-- Symmetry of `Optimization.localInner` when `g x` is symmetric. -/
theorem localInner_comm_of_isSymm {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hSymm : (g x).IsSymm) (u v : EuclideanSpace ℝ ι) :
    localInner g x u v = localInner g x v u := by
  rw [localInner_def, localInner_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hSymm.eq, dotProduct_comm]

/-- Nonnegativity of `localInner g x v v` when `g x` is positive semidefinite. -/
theorem localInner_self_nonneg_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ localInner g x v v := by
  rw [localInner_def]; simpa using hpsd.dotProduct_mulVec_nonneg v.ofLp

/-- Local seminorm `‖v‖_{g(x)} = √(vᵀ g(x) v)` induced by a matrix field `g` at `x`. -/
def localNorm (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x v : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (localInner g x v v)

theorem localNorm_def (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x v : EuclideanSpace ℝ ι) :
    localNorm g x v = Real.sqrt (localInner g x v v) := by rfl

theorem localNorm_sq_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (v : EuclideanSpace ℝ ι) :
    (localNorm g x v) ^ 2 = localInner g x v v :=
  Real.sq_sqrt (localInner_self_nonneg_of_posSemidef hpsd v)

theorem localNorm_nonneg (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x v : EuclideanSpace ℝ ι) :
    0 ≤ localNorm g x v := Real.sqrt_nonneg _

@[simp, grind =] theorem localNorm_zero (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : localNorm g x 0 = 0 := by simp [localNorm_def]

@[simp, grind =] theorem localNorm_neg (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x v : EuclideanSpace ℝ ι) : localNorm g x (-v) = localNorm g x v := by simp [localNorm_def]

@[simp, grind =] theorem localNorm_smul (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    localNorm g x (c • v) = |c| * localNorm g x v := by
  rw [localNorm_def, localNorm_def, localInner_smul_left, localInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem localNorm_sub_comm (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x u v : EuclideanSpace ℝ ι) : localNorm g x (u - v) = localNorm g x (v - u) := by
  rw [← neg_sub v u, localNorm_neg]

private lemma localInner_sq_le_mul_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (u v : EuclideanSpace ℝ ι) :
    (localInner g x u v) ^ 2 ≤ localInner g x u u * localInner g x v v := by
  have hSymm : (g x).IsSymm := hpsd.isHermitian
  have hquad : ∀ t : ℝ, 0 ≤ localInner g x u u + 2 * t * localInner g x u v +
      t ^ 2 * localInner g x v v := fun t ↦ by
    have h0 := localInner_self_nonneg_of_posSemidef hpsd (u + t • v)
    rw [localInner_add_left, localInner_add_right, localInner_add_right,
      localInner_smul_left, localInner_smul_right, localInner_smul_left, localInner_smul_right,
      localInner_comm_of_isSymm hSymm v u] at h0
    linarith
  rcases (localInner_self_nonneg_of_posSemidef hpsd v).eq_or_lt with hc0 | hcpos
  · rw [← hc0, mul_zero]
    by_contra hne
    have hb : localInner g x u v ≠ 0 := fun hb0 ↦ hne (by simp [hb0])
    have h1 := hquad (-(localInner g x u u + 1) / (2 * localInner g x u v))
    rw [← hc0, mul_zero, add_zero] at h1
    have h2 : 2 * (-(localInner g x u u + 1) / (2 * localInner g x u v)) *
        localInner g x u v = -(localInner g x u u + 1) := by field_simp [hb]
    linarith
  · have h1 := hquad (-(localInner g x u v) / localInner g x v v)
    have h2 : localInner g x u u + 2 * (-(localInner g x u v) / localInner g x v v) *
        localInner g x u v + (-(localInner g x u v) / localInner g x v v) ^ 2 *
        localInner g x v v =
        (localInner g x u u * localInner g x v v - (localInner g x u v) ^ 2) /
          localInner g x v v := by field_simp [hcpos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Absolute Cauchy–Schwarz inequality for `Optimization.localInner` under PSD metrics. -/
theorem abs_localInner_le_mul_localNorm_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (u v : EuclideanSpace ℝ ι) :
    |localInner g x u v| ≤ localNorm g x u * localNorm g x v := by
  rw [localNorm_def, localNorm_def,
    ← Real.sqrt_mul (localInner_self_nonneg_of_posSemidef hpsd u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (localInner_sq_le_mul_of_posSemidef hpsd u v)

/-- Cauchy–Schwarz inequality for `Optimization.localInner` under positive semidefiniteness. -/
theorem localInner_le_mul_localNorm_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (u v : EuclideanSpace ℝ ι) :
    localInner g x u v ≤ localNorm g x u * localNorm g x v :=
  (le_abs_self _).trans (abs_localInner_le_mul_localNorm_of_posSemidef hpsd u v)

/-- Triangle inequality for `Optimization.localNorm` under positive semidefiniteness. -/
theorem localNorm_add_le_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (u v : EuclideanSpace ℝ ι) :
    localNorm g x (u + v) ≤ localNorm g x u + localNorm g x v := by
  have hSymm : (g x).IsSymm := hpsd.isHermitian
  have hnonneg : 0 ≤ localNorm g x u + localNorm g x v :=
    add_nonneg (localNorm_nonneg g x u) (localNorm_nonneg g x v)
  rw [← Real.sqrt_sq hnonneg, localNorm_def]
  apply Real.sqrt_le_sqrt
  rw [localInner_add_left, localInner_add_right, localInner_add_right,
    localInner_comm_of_isSymm hSymm v u]
  have hcs := localInner_le_mul_localNorm_of_posSemidef hpsd u v
  have hu := localNorm_sq_of_posSemidef hpsd u
  have hv := localNorm_sq_of_posSemidef hpsd v
  nlinarith

/-- Compatibility of `Optimization.localNorm (hessianMat φ)` with `Optimization.hessianLocalNorm`.
-/
theorem localNorm_hessianMat_eq_hessianLocalNorm [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    localNorm (hessianMat φ) x v = hessianLocalNorm φ x v := by
  rw [localNorm_def, localInner_def, hessianLocalNorm_def]

/-- Closed Dikin ellipsoid `{y | ‖y - x‖_{g(x)} ≤ r}` of radius `r` centered at `x`. -/
def dikinEllipsoid (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  {y | localNorm g x (y - x) ≤ r}

theorem dikinEllipsoid_def (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ ι) : dikinEllipsoid g r x = {y | localNorm g x (y - x) ≤ r} := by rfl

@[simp, grind =] theorem mem_dikinEllipsoid_iff {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {r : ℝ} {x y : EuclideanSpace ℝ ι} :
    y ∈ dikinEllipsoid g r x ↔ localNorm g x (y - x) ≤ r := Iff.rfl

theorem self_mem_dikinEllipsoid {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ ι) : x ∈ dikinEllipsoid g r x := by
  simpa [mem_dikinEllipsoid_iff] using hr

theorem dikinEllipsoid_mono {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (x : EuclideanSpace ℝ ι) : dikinEllipsoid g r₁ x ⊆ dikinEllipsoid g r₂ x :=
  fun _ hy ↦ le_trans hy h

theorem dikinEllipsoid_symm (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x y : EuclideanSpace ℝ ι) :
    (2 : ℝ) • x - y ∈ dikinEllipsoid g r x ↔ y ∈ dikinEllipsoid g r x := by
  have hsub : (2 : ℝ) • x - y - x = -(y - x) := by module
  rw [mem_dikinEllipsoid_iff, mem_dikinEllipsoid_iff, hsub, localNorm_neg]

/-- Convexity of `Optimization.dikinEllipsoid` when `g x` is positive semidefinite. -/
theorem convex_dikinEllipsoid_of_posSemidef {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hpsd : (g x).PosSemidef) (r : ℝ) :
    Convex ℝ (dikinEllipsoid g r x) := by
  intro y hy z hz a b ha hb hab
  rw [mem_dikinEllipsoid_iff] at hy hz ⊢
  have hcomb : a • y + b • z - x = a • (y - x) + b • (z - x) := by
    calc a • y + b • z - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by module
  rw [hcomb]
  calc localNorm g x (a • (y - x) + b • (z - x))
      ≤ localNorm g x (a • (y - x)) + localNorm g x (b • (z - x)) :=
        localNorm_add_le_of_posSemidef hpsd _ _
    _ = a * localNorm g x (y - x) + b * localNorm g x (z - x) := by
        rw [localNorm_smul, localNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Scaling a metric by `c > 0` scales the Dikin ellipsoid radius by `1 / √c`. -/
theorem dikinEllipsoid_smul (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {c : ℝ} (hc : 0 < c) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    dikinEllipsoid (fun y ↦ c • g y) r x = dikinEllipsoid g (r / Real.sqrt c) x := by
  ext y
  rw [mem_dikinEllipsoid_iff, mem_dikinEllipsoid_iff, localNorm_def, localNorm_def,
    localInner_def, localInner_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Real.sqrt_mul hc.le, le_div_iff₀' (Real.sqrt_pos.mpr hc)]

/-- Gaussian Dikin walk proposal `𝓝(x, (r² / d) g(x)⁻¹)` on `EuclideanSpace ℝ ι`. -/
def dikinProposal [DecidableEq ι] (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian x (((r ^ 2) / (Fintype.card ι : ℝ)) • (g x)⁻¹)

theorem dikinProposal_def [DecidableEq ι] (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ ι) : dikinProposal g r x =
      ProbabilityTheory.multivariateGaussian x (((r ^ 2) / (Fintype.card ι : ℝ)) • (g x)⁻¹) := by
  rfl

@[simp, grind =] theorem dikinProposal_apply [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (r : ℝ) (x : EuclideanSpace ℝ ι)
    (s : Set (EuclideanSpace ℝ ι)) : dikinProposal g r x s =
      ProbabilityTheory.multivariateGaussian x
        (((r ^ 2) / (Fintype.card ι : ℝ)) • (g x)⁻¹) s := by rfl

/-- Relative `(α, β)`-convexity and smoothness of `f` with respect to a metric `g` on `S`:
`f` is `C²` on `S` and `α • g x ≤ ∇²f(x) ≤ β • g x` for every `x ∈ S`. -/
def IsRelativelyConvexSmoothOn [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (S : Set (EuclideanSpace ℝ ι)) (α β : ℝ) : Prop :=
  ContDiffOn ℝ 2 f S ∧ ∀ x ∈ S, α • g x ≤ hessianMat f x ∧ hessianMat f x ≤ β • g x

theorem isRelativelyConvexSmoothOn_def [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (S : Set (EuclideanSpace ℝ ι)) (α β : ℝ) :
    IsRelativelyConvexSmoothOn f g S α β = (ContDiffOn ℝ 2 f S ∧
      ∀ x ∈ S, α • g x ≤ hessianMat f x ∧ hessianMat f x ≤ β • g x) := by rfl

@[simp, grind =] theorem isRelativelyConvexSmoothOn_iff [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} {α β : ℝ} : IsRelativelyConvexSmoothOn f g S α β ↔
      ContDiffOn ℝ 2 f S ∧ ∀ x ∈ S, α • g x ≤ hessianMat f x ∧ hessianMat f x ≤ β • g x := Iff.rfl

end LocalGeometry

section SymmetrizationAndLoewner

/-- Local symmetrization `K ∩ (2x - K)` of a set `K` around `x`. -/
def localSymmetrization {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (x : E) : Set E :=
  K ∩ ((fun y ↦ (2 : ℝ) • x - y) '' K)

theorem localSymmetrization_def {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (x : E) :
    localSymmetrization K x = K ∩ ((fun y ↦ (2 : ℝ) • x - y) '' K) := by rfl

@[simp, grind =] theorem mem_localSymmetrization_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {x y : E} : y ∈ localSymmetrization K x ↔ y ∈ K ∧ (2 : ℝ) • x - y ∈ K := by
  rw [localSymmetrization_def, Set.mem_inter_iff, Set.mem_image]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨(2 : ℝ) • x - y, h, by module⟩⟩
  rintro ⟨z, hz, rfl⟩
  have hinv : (2 : ℝ) • x - ((2 : ℝ) • x - z) = z := by module
  rwa [hinv]

theorem self_mem_localSymmetrization {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {x : E} (hx : x ∈ K) : x ∈ localSymmetrization K x := by
  have hsub : (2 : ℝ) • x - x = x := by module
  rw [mem_localSymmetrization_iff, hsub]; exact ⟨hx, hx⟩

theorem localSymmetrization_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (x y : E) :
    (2 : ℝ) • x - y ∈ localSymmetrization K x ↔ y ∈ localSymmetrization K x := by
  have hinv : (2 : ℝ) • x - ((2 : ℝ) • x - y) = y := by module
  rw [mem_localSymmetrization_iff, mem_localSymmetrization_iff, hinv, and_comm]

theorem localSymmetrization_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K₁ K₂ : Set E) (x : E) :
    localSymmetrization (K₁ ∩ K₂) x = localSymmetrization K₁ x ∩ localSymmetrization K₂ x := by
  ext y; simp only [mem_localSymmetrization_iff, Set.mem_inter_iff]; tauto

variable {ι : Type*}

private lemma smul_le_smul_of_nonneg_left_loewner {A B : Matrix ι ι ℝ}
    (hAB : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢; rw [← smul_sub]; exact hAB.smul hc

/-- Quantitative Loewner equivalence `c₁ • g₂ x ≤ g₁ x ≤ c₂ • g₂ x` on `S` with `c₁, c₂ > 0`. -/
def IsLoewnerEquivOn (g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (S : Set (EuclideanSpace ℝ ι)) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ S, c₁ • g₂ x ≤ g₁ x ∧ g₁ x ≤ c₂ • g₂ x

theorem isLoewnerEquivOn_def (g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (S : Set (EuclideanSpace ℝ ι)) (c₁ c₂ : ℝ) : IsLoewnerEquivOn g₁ g₂ S c₁ c₂ =
      (0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ S, c₁ • g₂ x ≤ g₁ x ∧ g₁ x ≤ c₂ • g₂ x) := by rfl

@[simp, grind =] theorem isLoewnerEquivOn_iff {g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} {c₁ c₂ : ℝ} : IsLoewnerEquivOn g₁ g₂ S c₁ c₂ ↔
      0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ S, c₁ • g₂ x ≤ g₁ x ∧ g₁ x ≤ c₂ • g₂ x := Iff.rfl

/-- Symmetry of quantitative Loewner equivalence with reciprocal constants `c₂⁻¹` and `c₁⁻¹`. -/
theorem IsLoewnerEquivOn.symm {g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} {c₁ c₂ : ℝ} (h : IsLoewnerEquivOn g₁ g₂ S c₁ c₂) :
    IsLoewnerEquivOn g₂ g₁ S c₂⁻¹ c₁⁻¹ := by
  rcases h with ⟨hc₁, hc₂, hle⟩
  refine ⟨inv_pos.mpr hc₂, inv_pos.mpr hc₁, fun x hx ↦ ?_⟩
  rcases hle x hx with ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩
  · have h1 := smul_le_smul_of_nonneg_left_loewner hhi (inv_nonneg.mpr hc₂.le)
    rwa [smul_smul, inv_mul_cancel₀ hc₂.ne', one_smul] at h1
  · have h2 := smul_le_smul_of_nonneg_left_loewner hlo (inv_nonneg.mpr hc₁.le)
    rwa [smul_smul, inv_mul_cancel₀ hc₁.ne', one_smul] at h2

/-- Transitivity of quantitative Loewner equivalence with multiplied constants. -/
theorem IsLoewnerEquivOn.trans {g₁ g₂ g₃ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} {c₁ c₂ d₁ d₂ : ℝ}
    (h₁₂ : IsLoewnerEquivOn g₁ g₂ S c₁ c₂) (h₂₃ : IsLoewnerEquivOn g₂ g₃ S d₁ d₂) :
    IsLoewnerEquivOn g₁ g₃ S (c₁ * d₁) (c₂ * d₂) := by
  rcases h₁₂ with ⟨hc₁, hc₂, hle₁₂⟩; rcases h₂₃ with ⟨hd₁, hd₂, hle₂₃⟩
  refine ⟨mul_pos hc₁ hd₁, mul_pos hc₂ hd₂, fun x hx ↦ ?_⟩
  rcases hle₁₂ x hx with ⟨hlo₁, hhi₁⟩; rcases hle₂₃ x hx with ⟨hlo₂, hhi₂⟩
  exact ⟨by rw [mul_smul]; exact le_trans (smul_le_smul_of_nonneg_left_loewner hlo₂ hc₁.le) hlo₁,
    by rw [mul_smul]; exact le_trans hhi₁ (smul_le_smul_of_nonneg_left_loewner hhi₂ hc₂.le)⟩

/-- Existential Loewner equivalence between two matrix fields `g₁` and `g₂` on `S`. -/
def AreLoewnerEquivOn (g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (S : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∃ c₁ c₂, IsLoewnerEquivOn g₁ g₂ S c₁ c₂

theorem areLoewnerEquivOn_def (g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (S : Set (EuclideanSpace ℝ ι)) :
    AreLoewnerEquivOn g₁ g₂ S = ∃ c₁ c₂, IsLoewnerEquivOn g₁ g₂ S c₁ c₂ := by rfl

@[simp, grind =] theorem areLoewnerEquivOn_iff {g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} :
    AreLoewnerEquivOn g₁ g₂ S ↔ ∃ c₁ c₂, IsLoewnerEquivOn g₁ g₂ S c₁ c₂ := Iff.rfl

theorem AreLoewnerEquivOn.refl (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (S : Set (EuclideanSpace ℝ ι)) : AreLoewnerEquivOn g g S :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ ↦ by simp⟩

theorem AreLoewnerEquivOn.symm {g₁ g₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)} (h : AreLoewnerEquivOn g₁ g₂ S) :
    AreLoewnerEquivOn g₂ g₁ S := by
  rcases h with ⟨c₁, c₂, h12⟩; exact ⟨c₂⁻¹, c₁⁻¹, h12.symm⟩

theorem AreLoewnerEquivOn.trans {g₁ g₂ g₃ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {S : Set (EuclideanSpace ℝ ι)}
    (h₁₂ : AreLoewnerEquivOn g₁ g₂ S) (h₂₃ : AreLoewnerEquivOn g₂ g₃ S) :
    AreLoewnerEquivOn g₁ g₃ S := by
  rcases h₁₂ with ⟨c₁, c₂, hc⟩; rcases h₂₃ with ⟨d₁, d₂, hd⟩
  exact ⟨c₁ * d₁, c₂ * d₂, hc.trans hd⟩

end SymmetrizationAndLoewner

/-! ### 2. Matrix Directional Derivatives and Frobenius Norm -/

section MatrixDerivatives

variable {ι : Type*}

/-- First directional Fréchet derivative `Dg(x)[h]` of a matrix field `g`. -/
def matDeriv (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x h : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  fderiv ℝ g x h

theorem matDeriv_def (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x h : EuclideanSpace ℝ ι) :
    matDeriv g x h = fderiv ℝ g x h := by rfl

@[simp, grind =] theorem matDeriv_apply (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x h : EuclideanSpace ℝ ι) (i j : ι) : matDeriv g x h i j = (fderiv ℝ g x h) i j := by rfl

/-- Second directional Fréchet derivative `D²g(x)[h₁, h₂]` of a matrix field `g`. -/
def matSecondDeriv (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x h₁ h₂ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  fderiv ℝ (fderiv ℝ g) x h₁ h₂

theorem matSecondDeriv_def (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x h₁ h₂ : EuclideanSpace ℝ ι) :
    matSecondDeriv g x h₁ h₂ = fderiv ℝ (fderiv ℝ g) x h₁ h₂ := by rfl

@[simp, grind =] theorem matSecondDeriv_apply (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x h₁ h₂ : EuclideanSpace ℝ ι) (i j : ι) :
    matSecondDeriv g x h₁ h₂ i j = (fderiv ℝ (fderiv ℝ g) x h₁ h₂) i j := by rfl

end MatrixDerivatives

section FrobeniusNorm

variable {ι : Type*} [Fintype ι]

/-- Squared Frobenius norm `‖A‖_F² = tr(Aᵀ A)` of a square real matrix `A`. -/
def frobeniusSq (A : Matrix ι ι ℝ) : ℝ := (Aᵀ * A).trace

theorem frobeniusSq_def (A : Matrix ι ι ℝ) : frobeniusSq A = (Aᵀ * A).trace := by rfl

/-- Entrywise sum-of-squares formula for `Optimization.frobeniusSq`. -/
theorem frobeniusSq_eq_sum_sq (A : Matrix ι ι ℝ) : frobeniusSq A = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [frobeniusSq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

theorem frobeniusSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobeniusSq A := by
  rw [frobeniusSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem frobeniusSq_zero : frobeniusSq (0 : Matrix ι ι ℝ) = 0 := by
  simp [frobeniusSq_def]

@[simp, grind =] theorem frobeniusSq_neg (A : Matrix ι ι ℝ) :
    frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq_def]

/-- Frobenius norm `‖A‖_F = √(tr(Aᵀ A))` of a square real matrix `A`. -/
def frobeniusNormMat (A : Matrix ι ι ℝ) : ℝ := Real.sqrt (frobeniusSq A)

theorem frobeniusNormMat_def (A : Matrix ι ι ℝ) :
    frobeniusNormMat A = Real.sqrt (frobeniusSq A) := by rfl

theorem frobeniusNormMat_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobeniusNormMat A := Real.sqrt_nonneg _

@[simp, grind =] theorem frobeniusNormMat_zero : frobeniusNormMat (0 : Matrix ι ι ℝ) = 0 := by
  simp [frobeniusNormMat_def]

@[simp, grind =] theorem frobeniusNormMat_neg (A : Matrix ι ι ℝ) :
    frobeniusNormMat (-A) = frobeniusNormMat A := by simp [frobeniusNormMat_def]

theorem frobeniusNormMat_sq (A : Matrix ι ι ℝ) : (frobeniusNormMat A) ^ 2 = frobeniusSq A :=
  Real.sq_sqrt (frobeniusSq_nonneg A)

end FrobeniusNorm

/-! ### 3. Self-Concordance Hierarchy and Dikin-Amenability -/

section SelfConcordanceHierarchy

/-- Boundary blow-up of a barrier `φ` on `K`: `φ(x) → +∞` as `x ∈ interior K` approaches any
point `x₀ ∈ frontier K`. -/
def IsBoundaryBlowUp {E : Type*} [TopologicalSpace E] (K : Set E) (φ : E → ℝ) : Prop :=
  ∀ x₀ ∈ frontier K, Filter.Tendsto φ (nhdsWithin x₀ (interior K)) Filter.atTop

theorem isBoundaryBlowUp_def {E : Type*} [TopologicalSpace E] (K : Set E) (φ : E → ℝ) :
    IsBoundaryBlowUp K φ =
      ∀ x₀ ∈ frontier K, Filter.Tendsto φ (nhdsWithin x₀ (interior K)) Filter.atTop := by rfl

@[simp, grind =] theorem isBoundaryBlowUp_iff {E : Type*} [TopologicalSpace E]
    {K : Set E} {φ : E → ℝ} : IsBoundaryBlowUp K φ ↔
      ∀ x₀ ∈ frontier K, Filter.Tendsto φ (nhdsWithin x₀ (interior K)) Filter.atTop := Iff.rfl

section FintypeOnly

variable {ι : Type*} [Fintype ι]

/-- Standard self-concordant barrier on a convex set `K`: `K` is convex, `φ` is standard
self-concordant on `interior K`, and `φ` blows up at `frontier K`. -/
def IsSelfConcordantBarrier (K : Set (EuclideanSpace ℝ ι)) (φ : EuclideanSpace ℝ ι → ℝ) : Prop :=
  Convex ℝ K ∧ IsStandardSelfConcordantOn φ (interior K) ∧ IsBoundaryBlowUp K φ

theorem isSelfConcordantBarrier_def (K : Set (EuclideanSpace ℝ ι)) (φ : EuclideanSpace ℝ ι → ℝ) :
    IsSelfConcordantBarrier K φ =
      (Convex ℝ K ∧ IsStandardSelfConcordantOn φ (interior K) ∧ IsBoundaryBlowUp K φ) := by rfl

@[simp, grind =] theorem isSelfConcordantBarrier_iff {K : Set (EuclideanSpace ℝ ι)}
    {φ : EuclideanSpace ℝ ι → ℝ} : IsSelfConcordantBarrier K φ ↔
      Convex ℝ K ∧ IsStandardSelfConcordantOn φ (interior K) ∧ IsBoundaryBlowUp K φ := Iff.rfl

/-- `ν̄`-symmetry of a metric `g` on a convex set `K`: `ν̄ ≥ 0`, `g` is positive semidefinite on
`interior K`, and the unit and `√ν̄`-Dikin ellipsoids sandwich `K ∩ (2x - K)` on `interior K`. -/
def IsNuBarSymmetric (K : Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (νbar : ℝ) : Prop :=
  0 ≤ νbar ∧ Convex ℝ K ∧ (∀ x ∈ interior K, (g x).PosSemidef) ∧
    ∀ x ∈ interior K, dikinEllipsoid g 1 x ⊆ localSymmetrization K x ∧
      localSymmetrization K x ⊆ dikinEllipsoid g (Real.sqrt νbar) x

theorem isNuBarSymmetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (νbar : ℝ) : IsNuBarSymmetric K g νbar =
      (0 ≤ νbar ∧ Convex ℝ K ∧ (∀ x ∈ interior K, (g x).PosSemidef) ∧
        ∀ x ∈ interior K, dikinEllipsoid g 1 x ⊆ localSymmetrization K x ∧
          localSymmetrization K x ⊆ dikinEllipsoid g (Real.sqrt νbar) x) := by rfl

@[simp, grind =] theorem isNuBarSymmetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {νbar : ℝ} : IsNuBarSymmetric K g νbar ↔
      0 ≤ νbar ∧ Convex ℝ K ∧ (∀ x ∈ interior K, (g x).PosSemidef) ∧
        ∀ x ∈ interior K, dikinEllipsoid g 1 x ⊆ localSymmetrization K x ∧
          localSymmetrization K x ⊆ dikinEllipsoid g (Real.sqrt νbar) x := Iff.rfl

/-- Monotonicity of `Optimization.IsNuBarSymmetric` in the symmetry parameter `ν̄`. -/
theorem IsNuBarSymmetric.mono {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {νbar₁ νbar₂ : ℝ}
    (h : IsNuBarSymmetric K g νbar₁) (hle : νbar₁ ≤ νbar₂) : IsNuBarSymmetric K g νbar₂ := by
  rcases h with ⟨h0, hconv, hpsd, hinc⟩
  refine ⟨h0.trans hle, hconv, hpsd, fun x hx ↦ ?_⟩
  exact ⟨(hinc x hx).1, (hinc x hx).2.trans (dikinEllipsoid_mono (Real.sqrt_le_sqrt hle) x)⟩

end FintypeOnly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ν`-self-concordant barrier on `K`: a self-concordant barrier satisfying
`2 ⟨∇φ(x), h⟩ - ‖h‖_{∇²φ(x)}² ≤ ν` on `interior K`. -/
def IsNuSelfConcordantBarrier (K : Set (EuclideanSpace ℝ ι))
    (φ : EuclideanSpace ℝ ι → ℝ) (ν : ℝ) : Prop :=
  IsSelfConcordantBarrier K φ ∧ ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
    2 * ⟪gradient φ x, h⟫_ℝ - (localNorm (hessianMat φ) x h) ^ 2 ≤ ν

theorem isNuSelfConcordantBarrier_def (K : Set (EuclideanSpace ℝ ι))
    (φ : EuclideanSpace ℝ ι → ℝ) (ν : ℝ) : IsNuSelfConcordantBarrier K φ ν =
      (IsSelfConcordantBarrier K φ ∧ ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
        2 * ⟪gradient φ x, h⟫_ℝ - (localNorm (hessianMat φ) x h) ^ 2 ≤ ν) := by rfl

@[simp, grind =] theorem isNuSelfConcordantBarrier_iff {K : Set (EuclideanSpace ℝ ι)}
    {φ : EuclideanSpace ℝ ι → ℝ} {ν : ℝ} : IsNuSelfConcordantBarrier K φ ν ↔
      IsSelfConcordantBarrier K φ ∧ ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
        2 * ⟪gradient φ x, h⟫_ℝ - (localNorm (hessianMat φ) x h) ^ 2 ≤ ν := Iff.rfl

/-- Self-concordant matrix metric `g` on a convex set `K`: `C¹` and PSD on `interior K`,
satisfying `-2 ‖h‖_{g(x)} g(x) ≤ Dg(x)[h] ≤ 2 ‖h‖_{g(x)} g(x)` and Loewner-equivalent on
`interior K` to the Hessian of a self-concordant barrier on `K`. -/
def IsSelfConcordantMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  Convex ℝ K ∧ ContDiffOn ℝ 1 g (interior K) ∧ (∀ x ∈ interior K, (g x).PosSemidef) ∧
    (∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
      -(2 * localNorm g x h) • g x ≤ matDeriv g x h ∧
        matDeriv g x h ≤ (2 * localNorm g x h) • g x) ∧
    ∃ φ : EuclideanSpace ℝ ι → ℝ,
      IsSelfConcordantBarrier K φ ∧ AreLoewnerEquivOn (hessianMat φ) g (interior K)

theorem isSelfConcordantMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : IsSelfConcordantMetric K g =
      (Convex ℝ K ∧ ContDiffOn ℝ 1 g (interior K) ∧ (∀ x ∈ interior K, (g x).PosSemidef) ∧
        (∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          -(2 * localNorm g x h) • g x ≤ matDeriv g x h ∧
            matDeriv g x h ≤ (2 * localNorm g x h) • g x) ∧
        ∃ φ : EuclideanSpace ℝ ι → ℝ,
          IsSelfConcordantBarrier K φ ∧ AreLoewnerEquivOn (hessianMat φ) g (interior K)) := by rfl

@[simp, grind =] theorem isSelfConcordantMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} : IsSelfConcordantMetric K g ↔
      Convex ℝ K ∧ ContDiffOn ℝ 1 g (interior K) ∧ (∀ x ∈ interior K, (g x).PosSemidef) ∧
        (∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          -(2 * localNorm g x h) • g x ≤ matDeriv g x h ∧
            matDeriv g x h ≤ (2 * localNorm g x h) • g x) ∧
        ∃ φ : EuclideanSpace ℝ ι → ℝ,
          IsSelfConcordantBarrier K φ ∧ AreLoewnerEquivOn (hessianMat φ) g (interior K) := Iff.rfl

/-- `ν`-self-concordant metric on `K`: a self-concordant metric Loewner-equivalent on `interior K`
to the Hessian of a `ν`-self-concordant barrier on `K`. -/
def IsNuSelfConcordantMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ν : ℝ) : Prop :=
  IsSelfConcordantMetric K g ∧ ∃ φ : EuclideanSpace ℝ ι → ℝ,
    IsNuSelfConcordantBarrier K φ ν ∧ AreLoewnerEquivOn (hessianMat φ) g (interior K)

theorem isNuSelfConcordantMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ν : ℝ) : IsNuSelfConcordantMetric K g ν =
      (IsSelfConcordantMetric K g ∧ ∃ φ : EuclideanSpace ℝ ι → ℝ,
        IsNuSelfConcordantBarrier K φ ν ∧ AreLoewnerEquivOn (hessianMat φ) g (interior K)) := by
  rfl

@[simp, grind =] theorem isNuSelfConcordantMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {ν : ℝ} : IsNuSelfConcordantMetric K g ν ↔
      IsSelfConcordantMetric K g ∧ ∃ φ : EuclideanSpace ℝ ι → ℝ,
        IsNuSelfConcordantBarrier K φ ν ∧ AreLoewnerEquivOn (hessianMat φ) g (interior K) :=
  Iff.rfl

/-- Highly self-concordant barrier (HSC) on `K`: a `C⁴` convex boundary blow-up barrier satisfying
`|D⁴φ(x)[h, h, h, h]| ≤ 6 ‖h‖_{∇²φ(x)}⁴` on `interior K`. -/
def IsHighlySelfConcordantBarrier (K : Set (EuclideanSpace ℝ ι))
    (φ : EuclideanSpace ℝ ι → ℝ) : Prop :=
  Convex ℝ K ∧ ContDiffOn ℝ 4 φ (interior K) ∧ ConvexOn ℝ (interior K) φ ∧
    (∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
      |iteratedFDeriv ℝ 4 φ x ![h, h, h, h]| ≤ 6 * (localNorm (hessianMat φ) x h) ^ 4) ∧
    IsBoundaryBlowUp K φ

theorem isHighlySelfConcordantBarrier_def (K : Set (EuclideanSpace ℝ ι))
    (φ : EuclideanSpace ℝ ι → ℝ) : IsHighlySelfConcordantBarrier K φ =
      (Convex ℝ K ∧ ContDiffOn ℝ 4 φ (interior K) ∧ ConvexOn ℝ (interior K) φ ∧
        (∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          |iteratedFDeriv ℝ 4 φ x ![h, h, h, h]| ≤ 6 * (localNorm (hessianMat φ) x h) ^ 4) ∧
        IsBoundaryBlowUp K φ) := by rfl

@[simp, grind =] theorem isHighlySelfConcordantBarrier_iff {K : Set (EuclideanSpace ℝ ι)}
    {φ : EuclideanSpace ℝ ι → ℝ} : IsHighlySelfConcordantBarrier K φ ↔
      Convex ℝ K ∧ ContDiffOn ℝ 4 φ (interior K) ∧ ConvexOn ℝ (interior K) φ ∧
        (∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          |iteratedFDeriv ℝ 4 φ x ![h, h, h, h]| ≤ 6 * (localNorm (hessianMat φ) x h) ^ 4) ∧
        IsBoundaryBlowUp K φ := Iff.rfl

/-- Strong self-concordant metric (SSC) on `K`: a positive-definite self-concordant metric
satisfying `‖g(x)^{-1/2} Dg(x)[h] g(x)^{-1/2}‖_F ≤ 2 ‖h‖_{g(x)}` on `interior K`. -/
def IsStrongSCMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  IsSelfConcordantMetric K g ∧ (∀ x ∈ interior K, (g x).PosDef) ∧
    ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
      frobeniusNormMat ((CFC.sqrt (g x))⁻¹ * matDeriv g x h * (CFC.sqrt (g x))⁻¹) ≤
        2 * localNorm g x h

theorem isStrongSCMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : IsStrongSCMetric K g =
      (IsSelfConcordantMetric K g ∧ (∀ x ∈ interior K, (g x).PosDef) ∧
        ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          frobeniusNormMat ((CFC.sqrt (g x))⁻¹ * matDeriv g x h * (CFC.sqrt (g x))⁻¹) ≤
            2 * localNorm g x h) := by rfl

@[simp, grind =] theorem isStrongSCMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} : IsStrongSCMetric K g ↔
      IsSelfConcordantMetric K g ∧ (∀ x ∈ interior K, (g x).PosDef) ∧
        ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          frobeniusNormMat ((CFC.sqrt (g x))⁻¹ * matDeriv g x h * (CFC.sqrt (g x))⁻¹) ≤
            2 * localNorm g x h := Iff.rfl

/-- Lower-trace self-concordant metric (LTSC) on `K`: a `C²` positive-definite self-concordant
metric satisfying `tr(g(x)⁻¹ D²g(x)[h, h]) ≥ -‖h‖_{g(x)}²` on `interior K`. -/
def IsLowerTraceSCMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  IsSelfConcordantMetric K g ∧ ContDiffOn ℝ 2 g (interior K) ∧
    (∀ x ∈ interior K, (g x).PosDef) ∧ ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
      -(localNorm g x h) ^ 2 ≤ ((g x)⁻¹ * matSecondDeriv g x h h).trace

theorem isLowerTraceSCMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : IsLowerTraceSCMetric K g =
      (IsSelfConcordantMetric K g ∧ ContDiffOn ℝ 2 g (interior K) ∧
        (∀ x ∈ interior K, (g x).PosDef) ∧ ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          -(localNorm g x h) ^ 2 ≤ ((g x)⁻¹ * matSecondDeriv g x h h).trace) := by rfl

@[simp, grind =] theorem isLowerTraceSCMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} : IsLowerTraceSCMetric K g ↔
      IsSelfConcordantMetric K g ∧ ContDiffOn ℝ 2 g (interior K) ∧
        (∀ x ∈ interior K, (g x).PosDef) ∧ ∀ x ∈ interior K, ∀ h : EuclideanSpace ℝ ι,
          -(localNorm g x h) ^ 2 ≤ ((g x)⁻¹ * matSecondDeriv g x h h).trace := Iff.rfl

/-- Strongly lower-trace self-concordant metric (SLTSC) on `K`: a `C²` self-concordant metric
satisfying `tr((ḡ(x) + g(x))⁻¹ D²g(x)[h, h]) ≥ -‖h‖_{g(x)}²` for every PSD `ḡ` with
`ḡ(x) + g(x) ≻ 0` on `interior K`. -/
def IsStrongLowerTraceSCMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  IsSelfConcordantMetric K g ∧ ContDiffOn ℝ 2 g (interior K) ∧
    ∀ gbar : EuclideanSpace ℝ ι → Matrix ι ι ℝ, (∀ x ∈ interior K, (gbar x).PosSemidef) →
      ∀ x ∈ interior K, (gbar x + g x).PosDef → ∀ h : EuclideanSpace ℝ ι,
        -(localNorm g x h) ^ 2 ≤ ((gbar x + g x)⁻¹ * matSecondDeriv g x h h).trace

theorem isStrongLowerTraceSCMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : IsStrongLowerTraceSCMetric K g =
      (IsSelfConcordantMetric K g ∧ ContDiffOn ℝ 2 g (interior K) ∧
        ∀ gbar : EuclideanSpace ℝ ι → Matrix ι ι ℝ, (∀ x ∈ interior K, (gbar x).PosSemidef) →
          ∀ x ∈ interior K, (gbar x + g x).PosDef → ∀ h : EuclideanSpace ℝ ι,
            -(localNorm g x h) ^ 2 ≤ ((gbar x + g x)⁻¹ * matSecondDeriv g x h h).trace) := by rfl

@[simp, grind =] theorem isStrongLowerTraceSCMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} : IsStrongLowerTraceSCMetric K g ↔
      IsSelfConcordantMetric K g ∧ ContDiffOn ℝ 2 g (interior K) ∧
        ∀ gbar : EuclideanSpace ℝ ι → Matrix ι ι ℝ, (∀ x ∈ interior K, (gbar x).PosSemidef) →
          ∀ x ∈ interior K, (gbar x + g x).PosDef → ∀ h : EuclideanSpace ℝ ι,
            -(localNorm g x h) ^ 2 ≤ ((gbar x + g x)⁻¹ * matSecondDeriv g x h h).trace := Iff.rfl

/-- Average self-concordant metric (ASC) on `K`: positive definite on `interior K`, and under the
Gaussian Dikin proposal `z ~ 𝓝(x, (r² / d) g(x)⁻¹)` for small `r > 0`,
`‖z - x‖_{g(z)}² - ‖z - x‖_{g(x)}² ≤ 2 ε r² / d` holds with probability at least `1 - ε`. -/
def IsAverageSCMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  (∀ x ∈ interior K, (g x).PosDef) ∧ ∀ ε > 0, ∃ rε > 0, ∀ r ∈ Set.Ioc 0 rε, ∀ x ∈ interior K,
    1 - ε ≤ (dikinProposal g r x).real
      {z | (localNorm g z (z - x)) ^ 2 - (localNorm g x (z - x)) ^ 2 ≤
        2 * ε * r ^ 2 / (Fintype.card ι : ℝ)}

theorem isAverageSCMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : IsAverageSCMetric K g =
      ((∀ x ∈ interior K, (g x).PosDef) ∧ ∀ ε > 0, ∃ rε > 0, ∀ r ∈ Set.Ioc 0 rε,
        ∀ x ∈ interior K, 1 - ε ≤ (dikinProposal g r x).real
          {z | (localNorm g z (z - x)) ^ 2 - (localNorm g x (z - x)) ^ 2 ≤
            2 * ε * r ^ 2 / (Fintype.card ι : ℝ)}) := by rfl

@[simp, grind =] theorem isAverageSCMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} : IsAverageSCMetric K g ↔
      (∀ x ∈ interior K, (g x).PosDef) ∧ ∀ ε > 0, ∃ rε > 0, ∀ r ∈ Set.Ioc 0 rε,
        ∀ x ∈ interior K, 1 - ε ≤ (dikinProposal g r x).real
          {z | (localNorm g z (z - x)) ^ 2 - (localNorm g x (z - x)) ^ 2 ≤
            2 * ε * r ^ 2 / (Fintype.card ι : ℝ)} := Iff.rfl

/-- Strongly average self-concordant metric (SASC) on `K`: PSD on `interior K`, and for every
`ε > 0` there is a uniform `rε > 0` such that the ASC probability bound holds for all
`r ∈ (0, rε]`, every PSD `ḡ` with `g + ḡ ≻ 0` on `interior K`, and every `x ∈ interior K`. -/
def IsStrongAverageSCMetric (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  (∀ x ∈ interior K, (g x).PosSemidef) ∧ ∀ ε > 0, ∃ rε > 0, ∀ r ∈ Set.Ioc 0 rε,
    ∀ gbar : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      (∀ x ∈ interior K, (gbar x).PosSemidef) → (∀ x ∈ interior K, (g x + gbar x).PosDef) →
      ∀ x ∈ interior K,
        1 - ε ≤ (dikinProposal (fun y ↦ g y + gbar y) r x).real
          {z | (localNorm g z (z - x)) ^ 2 - (localNorm g x (z - x)) ^ 2 ≤
            2 * ε * r ^ 2 / (Fintype.card ι : ℝ)}

theorem isStrongAverageSCMetric_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : IsStrongAverageSCMetric K g =
      ((∀ x ∈ interior K, (g x).PosSemidef) ∧ ∀ ε > 0, ∃ rε > 0, ∀ r ∈ Set.Ioc 0 rε,
        ∀ gbar : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
          (∀ x ∈ interior K, (gbar x).PosSemidef) → (∀ x ∈ interior K, (g x + gbar x).PosDef) →
          ∀ x ∈ interior K,
            1 - ε ≤ (dikinProposal (fun y ↦ g y + gbar y) r x).real
              {z | (localNorm g z (z - x)) ^ 2 - (localNorm g x (z - x)) ^ 2 ≤
                2 * ε * r ^ 2 / (Fintype.card ι : ℝ)}) := by rfl

@[simp, grind =] theorem isStrongAverageSCMetric_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} : IsStrongAverageSCMetric K g ↔
      (∀ x ∈ interior K, (g x).PosSemidef) ∧ ∀ ε > 0, ∃ rε > 0, ∀ r ∈ Set.Ioc 0 rε,
        ∀ gbar : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
          (∀ x ∈ interior K, (gbar x).PosSemidef) → (∀ x ∈ interior K, (g x + gbar x).PosDef) →
          ∀ x ∈ interior K,
            1 - ε ≤ (dikinProposal (fun y ↦ g y + gbar y) r x).real
              {z | (localNorm g z (z - x)) ^ 2 - (localNorm g x (z - x)) ^ 2 ≤
                2 * ε * r ^ 2 / (Fintype.card ι : ℝ)} := Iff.rfl

/-- Dikin-amenability of a metric `g` on `K` with symmetry parameter `ν̄`: `g` is SSC, LTSC, ASC,
and `ν̄`-symmetric. -/
def IsDikinAmenable (K : Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (νbar : ℝ) : Prop :=
  IsStrongSCMetric K g ∧ IsLowerTraceSCMetric K g ∧
    IsAverageSCMetric K g ∧ IsNuBarSymmetric K g νbar

theorem isDikinAmenable_def (K : Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (νbar : ℝ) : IsDikinAmenable K g νbar = (IsStrongSCMetric K g ∧ IsLowerTraceSCMetric K g ∧
      IsAverageSCMetric K g ∧ IsNuBarSymmetric K g νbar) := by rfl

@[simp, grind =] theorem isDikinAmenable_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {νbar : ℝ} : IsDikinAmenable K g νbar ↔
      IsStrongSCMetric K g ∧ IsLowerTraceSCMetric K g ∧
        IsAverageSCMetric K g ∧ IsNuBarSymmetric K g νbar := Iff.rfl

/-- `(ν, ν̄)`-Dikin-amenability: `g` is both a `ν`-self-concordant metric and `ν̄`-Dikin-amenable.
-/
def IsNuDikinAmenable (K : Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (ν νbar : ℝ) : Prop :=
  IsNuSelfConcordantMetric K g ν ∧ IsDikinAmenable K g νbar

theorem isNuDikinAmenable_def (K : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ν νbar : ℝ) :
    IsNuDikinAmenable K g ν νbar =
      (IsNuSelfConcordantMetric K g ν ∧ IsDikinAmenable K g νbar) := by rfl

@[simp, grind =] theorem isNuDikinAmenable_iff {K : Set (EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {ν νbar : ℝ} :
    IsNuDikinAmenable K g ν νbar ↔ IsNuSelfConcordantMetric K g ν ∧ IsDikinAmenable K g νbar :=
  Iff.rfl

end SelfConcordanceHierarchy

/-! ### 4. Hierarchy Implications and Barrier-Parameter Characterization -/

section HierarchyTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When `∇²φ(x)` is positive definite, the variational barrier-parameter inequality
`∀ h, 2 ⟨∇φ(x), h⟩ - ‖h‖_{∇²φ(x)}² ≤ ν` holds if and only if `(‖∇φ(x)‖_{∇²φ(x)}^*)² ≤ ν`. -/
theorem barrierParam_iff_dualNorm_sq {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {ν : ℝ} (hpd : (hessianMat φ x).PosDef) :
    (∀ h : EuclideanSpace ℝ ι,
        2 * ⟪gradient φ x, h⟫_ℝ - (localNorm (hessianMat φ) x h) ^ 2 ≤ ν) ↔
      (hessianDualNorm φ x (gradient φ x)) ^ 2 ≤ ν := by
  set H : Matrix ι ι ℝ := hessianMat φ x
  set g : EuclideanSpace ℝ ι := gradient φ x
  set hstar : EuclideanSpace ℝ ι := WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp)
  have hHmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hpd.det_pos.ne'.isUnit
  have hH_hstar : H *ᵥ hstar.ofLp = g.ofLp := by
    simp only [hstar, Matrix.mulVec_mulVec, hHmul, Matrix.one_mulVec]
  have hdual : (hessianDualNorm φ x g) ^ 2 = g.ofLp ⬝ᵥ (H⁻¹ *ᵥ g.ofLp) :=
    sq_hessianDualNorm_of_posSemidef hpd.posSemidef g
  have hinner_eq : ∀ u v : EuclideanSpace ℝ ι, ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := fun u v ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  constructor
  · intro hbound
    have hs := hbound hstar
    rw [localNorm_sq_of_posSemidef (g := hessianMat φ) hpd.posSemidef, localInner_def,
      show hessianMat φ x = H from rfl, hH_hstar, hinner_eq,
      show hstar.ofLp = H⁻¹ *ᵥ g.ofLp from rfl, dotProduct_comm (H⁻¹ *ᵥ g.ofLp) g.ofLp] at hs
    rw [hdual]; linarith
  · intro hdual_le h
    have hsq_nonneg : 0 ≤ (localNorm (hessianMat φ) x (h - hstar)) ^ 2 := sq_nonneg _
    rw [localNorm_sq_of_posSemidef (g := hessianMat φ) hpd.posSemidef, localInner_def,
      show hessianMat φ x = H from rfl] at hsq_nonneg
    have hSymm : H.IsSymm := hpd.isHermitian
    have hexp : (h - hstar).ofLp ⬝ᵥ (H *ᵥ (h - hstar).ofLp) =
        h.ofLp ⬝ᵥ (H *ᵥ h.ofLp) - 2 * (g.ofLp ⬝ᵥ h.ofLp) + g.ofLp ⬝ᵥ (H⁻¹ *ᵥ g.ofLp) := by
      have hcross : h.ofLp ⬝ᵥ (H *ᵥ hstar.ofLp) = g.ofLp ⬝ᵥ h.ofLp := by
        rw [hH_hstar, dotProduct_comm]
      have hcross' : hstar.ofLp ⬝ᵥ (H *ᵥ h.ofLp) = g.ofLp ⬝ᵥ h.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, hH_hstar]
      have hstar_sq : hstar.ofLp ⬝ᵥ (H *ᵥ hstar.ofLp) = g.ofLp ⬝ᵥ (H⁻¹ *ᵥ g.ofLp) := by
        rw [hH_hstar, show hstar.ofLp = H⁻¹ *ᵥ g.ofLp from rfl, dotProduct_comm]
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hcross, hcross', hstar_sq]
      ring
    rw [hexp] at hsq_nonneg
    rw [localNorm_sq_of_posSemidef (g := hessianMat φ) hpd.posSemidef, localInner_def,
      show hessianMat φ x = H from rfl, hinner_eq]
    linarith

/-- Every strongly lower-trace self-concordant metric that is positive definite on `interior K`
is lower-trace self-concordant. -/
theorem IsStrongLowerTraceSCMetric.isLowerTraceSCMetric
    {K : Set (EuclideanSpace ℝ ι)} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (h : IsStrongLowerTraceSCMetric K g) (hpd : ∀ x ∈ interior K, (g x).PosDef) :
    IsLowerTraceSCMetric K g := by
  rcases h with ⟨hsc, hc2, hsl⟩
  refine ⟨hsc, hc2, hpd, fun x hx hdir ↦ ?_⟩
  have hzero : ∀ y ∈ interior K,
      ((fun _ : EuclideanSpace ℝ ι ↦ (0 : Matrix ι ι ℝ)) y).PosSemidef :=
    fun _ _ ↦ Matrix.PosSemidef.zero
  have hpd' : ((0 : Matrix ι ι ℝ) + g x).PosDef := by simpa using hpd x hx
  simpa using hsl (fun _ ↦ 0) hzero x hx hpd' hdir

/-- Every strongly average self-concordant metric that is positive definite on `interior K`
is average self-concordant. -/
theorem IsStrongAverageSCMetric.isAverageSCMetric
    {K : Set (EuclideanSpace ℝ ι)} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (h : IsStrongAverageSCMetric K g) (hpd : ∀ x ∈ interior K, (g x).PosDef) :
    IsAverageSCMetric K g := by
  rcases h with ⟨_, hsa⟩
  refine ⟨hpd, fun ε hε ↦ ?_⟩
  rcases hsa ε hε with ⟨rε, hrε, hbound⟩
  refine ⟨rε, hrε, fun r hr x hx ↦ ?_⟩
  have hzero : ∀ y ∈ interior K,
      ((fun _ : EuclideanSpace ℝ ι ↦ (0 : Matrix ι ι ℝ)) y).PosSemidef :=
    fun _ _ ↦ Matrix.PosSemidef.zero
  have hpd' : ∀ y ∈ interior K, (g y + (0 : Matrix ι ι ℝ)).PosDef :=
    fun y hy ↦ by simpa using hpd y hy
  simpa using hbound r hr (fun _ ↦ 0) hzero hpd' x hx

end HierarchyTheorems

/-! ### 5. One-Dimensional Half-Line Logarithmic Barrier Witness -/

section HalfLineWitness

private lemma halfLine_eq_nonnegOrthant :
    {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} =
      (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext x; simp [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_one]

private lemma interior_halfLine_eq :
    interior {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} =
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} := by
  rw [halfLine_eq_nonnegOrthant, interior_nonnegOrthant_eq]; ext x; simp [Fin.forall_fin_one]

private lemma frontier_halfLine_eq :
    frontier {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0} := by
  rw [halfLine_eq_nonnegOrthant, frontier_properCone_eq_diff_interior, interior_nonnegOrthant_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe,
    ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_one, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma negLog_eq_weightedLogBarrier :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (x 0)) =
      weightedLogBarrier (fun _ : Fin 1 ↦ 1) := by
  ext x; rw [weightedLogBarrier_def]; simp

private lemma isBoundaryBlowUp_negLog_halfLine :
    IsBoundaryBlowUp {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (x 0)) := by
  intro x₀ hx₀
  rw [frontier_halfLine_eq] at hx₀
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hmap : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (nhdsWithin x₀ (interior {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hx₀0 : x₀ 0 = 0 := hx₀
      have h1 : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
          (nhdsWithin x₀ (interior {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0})) (nhds (x₀ 0)) :=
        (hcont.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hx₀0] at h1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [interior_halfLine_eq] at hx; exact hx
  exact (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hmap

private lemma hessianMat_negLog_halfLine {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0)) x =
      Matrix.of (fun _ _ : Fin 1 ↦ 1 / (x 0) ^ 2) := by
  have hx' : x ∈ interior
      (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [interior_nonnegOrthant_eq]; simpa [Fin.forall_fin_one] using hx
  ext i j; fin_cases i; fin_cases j
  rw [hessianMat_apply, negLog_eq_weightedLogBarrier, ← iteratedFDeriv_two_eq_fderiv_fderiv,
    iteratedFDeriv_two_weightedLogBarrier (fun _ ↦ 1) hx']
  simp [sq]

/-- Non-vacuity witness: on the nonnegative half-line `K = {x : ℝ¹ | 0 ≤ x 0}`, the logarithmic
barrier `φ(x) = -log(x 0)` is a `1`-self-concordant barrier. -/
theorem isNuSelfConcordantBarrier_negLog_halfLine :
    IsNuSelfConcordantBarrier {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (x 0)) 1 := by
  refine ⟨⟨?_, ?_, isBoundaryBlowUp_negLog_halfLine⟩, ?_⟩
  · rw [halfLine_eq_nonnegOrthant]; exact (ProperCone.nonnegOrthant (Fin 1)).convex
  · rw [halfLine_eq_nonnegOrthant]; exact isStandardSelfConcordantOn_coord_neg_log (0 : Fin 1)
  · intro x hx h
    rw [interior_halfLine_eq] at hx
    have hx' : x ∈ interior
        (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [interior_nonnegOrthant_eq]; simpa [Fin.forall_fin_one] using hx
    have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0)) x =
        -(1 / x 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
      rw [negLog_eq_weightedLogBarrier, gradient_weightedLogBarrier (fun _ ↦ 1) hx']; simp
    have hinner : ⟪gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0)) x, h⟫_ℝ =
        -(h 0 / x 0) := by
      rw [hgrad, inner_smul_left]; simp [PiLp.inner_apply]; ring
    have hquad : localInner (hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0)))
        x h h = (h 0 / x 0) ^ 2 := by
      rw [localInner_def, hessianMat_negLog_halfLine hx]; simp [dotProduct, Matrix.mulVec]; ring
    have hnorm : (localNorm (hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0)))
        x h) ^ 2 = (h 0 / x 0) ^ 2 := by
      rw [localNorm_def, hquad, Real.sq_sqrt (sq_nonneg _)]
    rw [hinner, hnorm]
    have hsq : 0 ≤ (1 + h 0 / x 0) ^ 2 := sq_nonneg _
    linarith

/-- Non-vacuity witness: on the nonnegative half-line `K = {x : ℝ¹ | 0 ≤ x 0}`, the Hessian metric
of the logarithmic barrier `φ(x) = -log(x 0)` is `1`-symmetric. -/
theorem isNuBarSymmetric_hessianMat_negLog_halfLine :
    IsNuBarSymmetric {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0}
      (hessianMat (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (x 0))) 1 := by
  refine ⟨zero_le_one, ?_, ?_, ?_⟩
  · rw [halfLine_eq_nonnegOrthant]; exact (ProperCone.nonnegOrthant (Fin 1)).convex
  · intro x hx
    rw [interior_halfLine_eq] at hx
    have hx0 : 0 < x 0 := hx
    rw [hessianMat_negLog_halfLine hx0, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
    have hsq : v 0 * (1 / x 0 ^ 2 * v 0) = (v 0 / x 0) ^ 2 := by ring
    rw [hsq]; exact sq_nonneg _
  · intro x hx
    rw [interior_halfLine_eq] at hx
    have hx0 : 0 < x 0 := hx
    have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
        localNorm (hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0))) x (y - x) =
          |y 0 - x 0| / x 0 := fun y ↦ by
      rw [localNorm_def, localInner_def, hessianMat_negLog_halfLine hx0]
      have hval : (y - x).ofLp ⬝ᵥ
          (Matrix.of (fun _ _ : Fin 1 ↦ 1 / (x 0) ^ 2) *ᵥ (y - x).ofLp) =
          ((y 0 - x 0) / x 0) ^ 2 := by simp [dotProduct, Matrix.mulVec]; ring
      rw [hval, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hx0]
    have heq : dikinEllipsoid
        (hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (z 0))) 1 x =
        localSymmetrization {z : EuclideanSpace ℝ (Fin 1) | 0 ≤ z 0} x := by
      ext y
      rw [mem_dikinEllipsoid_iff, mem_localSymmetrization_iff, hnorm_eq, div_le_one hx0, abs_le]
      simp only [Set.mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [Real.sqrt_one, heq]; exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩

end HalfLineWitness

end Optimization
