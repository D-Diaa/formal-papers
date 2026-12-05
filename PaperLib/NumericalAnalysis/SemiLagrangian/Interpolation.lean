module

public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Uniform-Grid Lagrange Interpolation, Maximum Principles, and $\ell^2_{\Delta x}$ Nonexpansivity

This module develops abstract structural predicates for one-dimensional uniform-grid spatial
interpolation operators, constructs the piecewise linear ($\mathbb{P}_1$) and centered $4$-point
cubic ($\mathbb{P}_3$) Lagrange interpolators, establishes exact polynomial reproduction and
quantitative Rolle-theorem error bounds ($O(\Delta x^2)$ with constant $1/8$ for $\mathbb{P}_1$
and $O(\Delta x^4)$ with constant $3/128$ for $\mathbb{P}_3$), contrasts the monotonicity of
$\mathbb{P}_1$ with the sign oscillation of $\mathbb{P}_3$, and proves discrete maximum principles,
$\ell^\infty$ nonexpansivity, and unconditional $\ell^2_{\Delta x}$ nonexpansivity of
constant-shift $\mathbb{P}_1$ and $\mathbb{P}_3$ interpolation on both infinite grids
(`ℤ → ℝ`) and periodic grids (`Fin N → ℝ`).

## Main declarations

- **Abstract interpolator predicates**: `IsNodalGridInterpolator`, `IsLinearGridInterpolator`,
  `IsConstantPreservingInterpolator`, `IsMonotoneGridInterpolator`,
  `IsShiftInvariantGridInterpolator`, `ReproducesPolynomialsUpToDegree`, `HasInterpolationOrder`,
  together with `_def`/`_iff` APIs and positive/negative `[Nontrivial]` witnesses.
- **Piecewise linear ($\mathbb{P}_1$) interpolation**: `linearGridInterp`,
  `isNodalGridInterpolator_linearGridInterp`, `isLinearGridInterpolator_linearGridInterp`,
  `isConstantPreservingInterpolator_linearGridInterp`,
  `isMonotoneGridInterpolator_linearGridInterp`,
  `isShiftInvariantGridInterpolator_linearGridInterp`,
  `reproducesPolynomialsUpToDegree_linearGridInterp`, `continuous_linearGridInterp`,
  `abs_sub_linearGridInterp_le`, `hasInterpolationOrder_one_linearGridInterp`.
- **Centered $4$-point cubic ($\mathbb{P}_3$) Lagrange interpolation**: `cubicLagrangeWeightNeg1`,
  `cubicLagrangeWeight0`, `cubicLagrangeWeight1`, `cubicLagrangeWeight2`, `cubicGridInterp`,
  `cubicLagrangeWeights_sum_eq_one`, `isNodalGridInterpolator_cubicGridInterp`,
  `isLinearGridInterpolator_cubicGridInterp`,
  `isConstantPreservingInterpolator_cubicGridInterp`,
  `isShiftInvariantGridInterpolator_cubicGridInterp`,
  `reproducesPolynomialsUpToDegree_cubicGridInterp`,
  `not_isMonotoneGridInterpolator_cubicGridInterp`, `continuous_cubicGridInterp`,
  `abs_sub_cubicGridInterp_le`, `hasInterpolationOrder_three_cubicGridInterp`.
- **Maximum principles and $\ell^2_{\Delta x}$ nonexpansivity**:
  `le_interpolator_of_forall_le`, `interpolator_le_of_forall_le`,
  `convexComb_interpolator_mem_Icc`, `abs_interpolator_sub_le`,
  `convexComb_interpolator_sub_le`, `linearGridInterp_mem_Icc`,
  `abs_linearGridInterp_sub_le`, `summable_sq_linearGridInterp_uniformGridNode_add`,
  `summable_sq_linearGridInterp_uniformGridNode_sub`,
  `gridL2Norm_linearGridInterp_uniformGridNode_add_le`,
  `gridL2Norm_linearGridInterp_uniformGridNode_sub_le`,
  `periodicGridIndex`, `periodicGridExtend`, `periodicLinearInterpShift`,
  `isPeriodicL2NonExpansive_periodicLinearInterpShift`,
  `summable_sq_cubicGridInterp_uniformGridNode_add`,
  `gridL2Norm_cubicGridInterp_uniformGridNode_add_le`,
  `periodicCubicInterpShift`, `isPeriodicL2NonExpansive_periodicCubicInterpShift`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace NumericalAnalysis

section AbstractInterpolators

/-- Nodality (interpolatory property) of a spatial grid interpolator `I` on spacing `dx`:
`I V (uniformGridNode dx i) = V i` for every grid sequence `V : ℤ → ℝ` and index `i : ℤ`. -/
def IsNodalGridInterpolator (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ (V : ℤ → ℝ) (i : ℤ), I V (uniformGridNode dx i) = V i

lemma isNodalGridInterpolator_def (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsNodalGridInterpolator dx I =
      (∀ (V : ℤ → ℝ) (i : ℤ), I V (uniformGridNode dx i) = V i) := rfl

@[simp, grind =] lemma isNodalGridInterpolator_iff (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsNodalGridInterpolator dx I ↔
      ∀ (V : ℤ → ℝ) (i : ℤ), I V (uniformGridNode dx i) = V i := Iff.rfl

/-- Linearity of a grid interpolator `I`: `I (a • U + b • V) x = a * I U x + b * I V x`. -/
def IsLinearGridInterpolator (I : (ℤ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ (a b : ℝ) (U V : ℤ → ℝ) (x : ℝ), I (a • U + b • V) x = a * I U x + b * I V x

lemma isLinearGridInterpolator_def (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsLinearGridInterpolator I =
      (∀ (a b : ℝ) (U V : ℤ → ℝ) (x : ℝ), I (a • U + b • V) x = a * I U x + b * I V x) := rfl

@[simp, grind =] lemma isLinearGridInterpolator_iff (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsLinearGridInterpolator I ↔
      ∀ (a b : ℝ) (U V : ℤ → ℝ) (x : ℝ), I (a • U + b • V) x = a * I U x + b * I V x := Iff.rfl

/-- Constant preservation of a grid interpolator `I`: `I (fun _ ↦ c) x = c`. -/
def IsConstantPreservingInterpolator (I : (ℤ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ (c : ℝ) (x : ℝ), I (fun _ ↦ c) x = c

lemma isConstantPreservingInterpolator_def (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsConstantPreservingInterpolator I = (∀ (c : ℝ) (x : ℝ), I (fun _ ↦ c) x = c) := rfl

@[simp, grind =] lemma isConstantPreservingInterpolator_iff (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsConstantPreservingInterpolator I ↔ ∀ (c : ℝ) (x : ℝ), I (fun _ ↦ c) x = c := Iff.rfl

/-- Pointwise order monotonicity of a grid interpolator `I`: `U ≤ V → I U ≤ I V`. -/
def IsMonotoneGridInterpolator (I : (ℤ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ ⦃U V : ℤ → ℝ⦄, U ≤ V → I U ≤ I V

lemma isMonotoneGridInterpolator_def (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsMonotoneGridInterpolator I = (∀ ⦃U V : ℤ → ℝ⦄, U ≤ V → I U ≤ I V) := rfl

@[simp, grind =] lemma isMonotoneGridInterpolator_iff (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsMonotoneGridInterpolator I ↔ ∀ ⦃U V : ℤ → ℝ⦄, U ≤ V → I U ≤ I V := Iff.rfl

/-- Translation invariance of a grid interpolator `I` on spacing `dx`: shifting grid data by
`k : ℤ` evaluates `I V` at `x + k * dx`. -/
def IsShiftInvariantGridInterpolator (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ (V : ℤ → ℝ) (k : ℤ) (x : ℝ), I (fun i ↦ V (i + k)) x = I V (x + (k : ℝ) * dx)

lemma isShiftInvariantGridInterpolator_def (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsShiftInvariantGridInterpolator dx I =
      (∀ (V : ℤ → ℝ) (k : ℤ) (x : ℝ), I (fun i ↦ V (i + k)) x = I V (x + (k : ℝ) * dx)) := rfl

@[simp, grind =] lemma isShiftInvariantGridInterpolator_iff (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) :
    IsShiftInvariantGridInterpolator dx I ↔
      ∀ (V : ℤ → ℝ) (k : ℤ) (x : ℝ), I (fun i ↦ V (i + k)) x = I V (x + (k : ℝ) * dx) := Iff.rfl

/-- Exact polynomial reproduction up to degree `p` on a uniform grid of spacing `dx`. Uses
`q.degree ≤ p` in `WithBot ℕ` so that `q = 0` is handled without `natDegree` degeneracy. -/
def ReproducesPolynomialsUpToDegree (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) (p : ℕ) : Prop :=
  ∀ q : ℝ[X], q.degree ≤ p → ∀ x : ℝ, I (sampleUniformGrid dx (fun y ↦ q.eval y)) x = q.eval x

lemma reproducesPolynomialsUpToDegree_def (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ)) (p : ℕ) :
    ReproducesPolynomialsUpToDegree dx I p =
      (∀ q : ℝ[X], q.degree ≤ p →
        ∀ x : ℝ, I (sampleUniformGrid dx (fun y ↦ q.eval y)) x = q.eval x) := rfl

@[simp, grind =] lemma reproducesPolynomialsUpToDegree_iff (dx : ℝ) (I : (ℤ → ℝ) → (ℝ → ℝ))
    (p : ℕ) :
    ReproducesPolynomialsUpToDegree dx I p ↔
      ∀ q : ℝ[X], q.degree ≤ p →
        ∀ x : ℝ, I (sampleUniformGrid dx (fun y ↦ q.eval y)) x = q.eval x := Iff.rfl

/-- Uniform interpolation error order `p + 1` with constant `C ≥ 0` on mesh spacings
`dx ∈ (0, dxMax]` (`0 < dxMax`). -/
def HasInterpolationOrder (p : ℕ) (I : ℝ → (ℤ → ℝ) → (ℝ → ℝ)) (C dxMax : ℝ) : Prop :=
  0 ≤ C ∧ 0 < dxMax ∧
    ∀ (w : ℝ → ℝ) (M : ℝ), ContDiff ℝ (p + 1) w →
      (∀ y : ℝ, |iteratedDeriv (p + 1) w y| ≤ M) →
      ∀ dx ∈ Set.Ioc 0 dxMax, ∀ x : ℝ,
        |w x - I dx (sampleUniformGrid dx w) x| ≤ C * M * dx ^ (p + 1)

lemma hasInterpolationOrder_def (p : ℕ) (I : ℝ → (ℤ → ℝ) → (ℝ → ℝ)) (C dxMax : ℝ) :
    HasInterpolationOrder p I C dxMax =
      (0 ≤ C ∧ 0 < dxMax ∧
        ∀ (w : ℝ → ℝ) (M : ℝ), ContDiff ℝ (p + 1) w →
          (∀ y : ℝ, |iteratedDeriv (p + 1) w y| ≤ M) →
          ∀ dx ∈ Set.Ioc 0 dxMax, ∀ x : ℝ,
            |w x - I dx (sampleUniformGrid dx w) x| ≤ C * M * dx ^ (p + 1)) := rfl

@[simp, grind =] lemma hasInterpolationOrder_iff (p : ℕ) (I : ℝ → (ℤ → ℝ) → (ℝ → ℝ))
    (C dxMax : ℝ) :
    HasInterpolationOrder p I C dxMax ↔
      0 ≤ C ∧ 0 < dxMax ∧
        ∀ (w : ℝ → ℝ) (M : ℝ), ContDiff ℝ (p + 1) w →
          (∀ y : ℝ, |iteratedDeriv (p + 1) w y| ≤ M) →
          ∀ dx ∈ Set.Ioc 0 dxMax, ∀ x : ℝ,
            |w x - I dx (sampleUniformGrid dx w) x| ≤ C * M * dx ^ (p + 1) := Iff.rfl

/-- Any interpolator reproducing polynomials up to degree `p` reproduces polynomials up to any
lower degree `q ≤ p`. -/
theorem ReproducesPolynomialsUpToDegree.anti {dx : ℝ} {I : (ℤ → ℝ) → (ℝ → ℝ)} {p q : ℕ}
    (hI : ReproducesPolynomialsUpToDegree dx I p) (hqp : q ≤ p) :
    ReproducesPolynomialsUpToDegree dx I q := fun r hr x ↦
  hI r (hr.trans (WithBot.coe_le_coe.mpr hqp)) x

/-- Any interpolator reproducing polynomials up to any degree `p` is constant-preserving. -/
theorem ReproducesPolynomialsUpToDegree.isConstantPreservingInterpolator {dx : ℝ}
    {I : (ℤ → ℝ) → (ℝ → ℝ)} {p : ℕ} (hI : ReproducesPolynomialsUpToDegree dx I p) :
    IsConstantPreservingInterpolator I := by
  intro c x
  have h := hI (Polynomial.C c)
    (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le p))) x
  have hfun : sampleUniformGrid dx (fun y ↦ (Polynomial.C c).eval y) = fun _ ↦ c := by
    ext j; rw [sampleUniformGrid_apply, Polynomial.eval_C]
  rwa [hfun, Polynomial.eval_C] at h

/-- Linearity of `I` implies `I (U - V) x = I U x - I V x`. -/
theorem IsLinearGridInterpolator.sub {I : (ℤ → ℝ) → (ℝ → ℝ)} (hI : IsLinearGridInterpolator I)
    (U V : ℤ → ℝ) (x : ℝ) : I (U - V) x = I U x - I V x := by
  have hfun : U - V = (1 : ℝ) • U + (-1 : ℝ) • V := by ext j; simp [sub_eq_add_neg]
  rw [hfun, hI 1 (-1) U V x]; ring

/-- Linearity of `I` implies `I (c • V) x = c * I V x`. -/
theorem IsLinearGridInterpolator.smul {I : (ℤ → ℝ) → (ℝ → ℝ)} (hI : IsLinearGridInterpolator I)
    (c : ℝ) (V : ℤ → ℝ) (x : ℝ) : I (c • V) x = c * I V x := by
  have hfun : c • V = c • V + (0 : ℝ) • V := by ext j; simp
  rw [hfun, hI c 0 V V x]; ring

end AbstractInterpolators

section LinearAndCubicInterpolators

private lemma gridCellIndex_uniformGridNode {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    gridCellIndex dx (uniformGridNode dx i) = i := by
  rw [gridCellIndex_apply, uniformGridNode_apply, mul_div_cancel_right₀ _ hdx, Int.floor_intCast]

private lemma gridLocalCoord_uniformGridNode {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    gridLocalCoord dx (uniformGridNode dx i) = 0 := by
  rw [gridLocalCoord_apply, gridCellIndex_uniformGridNode hdx, uniformGridNode_apply,
    mul_div_cancel_right₀ _ hdx, sub_self]

private lemma gridCellIndex_eq_of_mem_Ico {dx : ℝ} (hdx : 0 < dx) {i : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    gridCellIndex dx x = i := by
  rw [gridCellIndex_apply, Int.floor_eq_iff]
  rw [Set.mem_Ico, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one] at hx
  exact ⟨(le_div_iff₀ hdx).mpr hx.1, (div_lt_iff₀ hdx).mpr hx.2⟩

private lemma gridLocalCoord_eq_of_mem_Ico {dx : ℝ} (hdx : 0 < dx) {i : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    gridLocalCoord dx x = (x - uniformGridNode dx i) / dx := by
  rw [gridLocalCoord_apply, gridCellIndex_eq_of_mem_Ico hdx hx, uniformGridNode_apply,
    sub_div, mul_div_cancel_right₀ _ hdx.ne']

/-- Piecewise linear ($\mathbb{P}_1$) Lagrange interpolator on a uniform grid of spacing `dx`. -/
def linearGridInterp (dx : ℝ) (V : ℤ → ℝ) (x : ℝ) : ℝ :=
  let i := gridCellIndex dx x
  let θ := gridLocalCoord dx x
  (1 - θ) * V i + θ * V (i + 1)

lemma linearGridInterp_def (dx : ℝ) (V : ℤ → ℝ) :
    linearGridInterp dx V =
      fun x ↦ (1 - gridLocalCoord dx x) * V (gridCellIndex dx x) +
        gridLocalCoord dx x * V (gridCellIndex dx x + 1) := rfl

@[simp, grind =] lemma linearGridInterp_apply (dx : ℝ) (V : ℤ → ℝ) (x : ℝ) :
    linearGridInterp dx V x =
      (1 - gridLocalCoord dx x) * V (gridCellIndex dx x) +
        gridLocalCoord dx x * V (gridCellIndex dx x + 1) := rfl

/-- Piecewise linear interpolation is nodal whenever `dx ≠ 0`. -/
theorem isNodalGridInterpolator_linearGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    IsNodalGridInterpolator dx (linearGridInterp dx) := by
  intro V i
  rw [linearGridInterp_apply, gridCellIndex_uniformGridNode hdx, gridLocalCoord_uniformGridNode hdx]
  ring

/-- Piecewise linear interpolation is linear in the grid sequence `V`. -/
theorem isLinearGridInterpolator_linearGridInterp (dx : ℝ) :
    IsLinearGridInterpolator (linearGridInterp dx) := by
  intro a b U V x
  simp only [linearGridInterp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Piecewise linear interpolation preserves constant grid sequences. -/
theorem isConstantPreservingInterpolator_linearGridInterp (dx : ℝ) :
    IsConstantPreservingInterpolator (linearGridInterp dx) := by
  intro c x; rw [linearGridInterp_apply]; ring

/-- Piecewise linear interpolation is monotone in the grid sequence `V`. -/
theorem isMonotoneGridInterpolator_linearGridInterp (dx : ℝ) :
    IsMonotoneGridInterpolator (linearGridInterp dx) := by
  intro U V hUV x
  have hθ := gridLocalCoord_mem_Ico dx x
  rw [linearGridInterp_apply, linearGridInterp_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (hUV _) (sub_nonneg.mpr hθ.2.le))
    (mul_le_mul_of_nonneg_left (hUV _) hθ.1)

/-- Piecewise linear interpolation is shift-invariant whenever `dx ≠ 0`. -/
theorem isShiftInvariantGridInterpolator_linearGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    IsShiftInvariantGridInterpolator dx (linearGridInterp dx) := by
  intro V k x
  rw [linearGridInterp_apply, linearGridInterp_apply, gridCellIndex_add_intCast_mul hdx,
    gridLocalCoord_add_intCast_mul hdx, show gridCellIndex dx x + 1 + k =
      gridCellIndex dx x + k + 1 by ring]

/-- Piecewise linear interpolation reproduces all polynomials of degree at most `1` when
`dx ≠ 0`. -/
theorem reproducesPolynomialsUpToDegree_linearGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    ReproducesPolynomialsUpToDegree dx (linearGridInterp dx) 1 := by
  intro q hq x
  have hnat : q.natDegree < 2 := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hq)
  have hqeq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
    rw [q.as_sum_range_C_mul_X_pow' hnat, Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hqeq, linearGridInterp_apply, sampleUniformGrid_apply, sampleUniformGrid_apply]
  conv_rhs => rw [uniformGridNode_add_localCoord hdx x]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    uniformGridNode_apply, Int.cast_add, Int.cast_one]
  ring

/-- Canonical cubic Lagrange weight $\ell_{-1}^{(3)}(\theta) = -\theta(\theta - 1)(\theta - 2)/6$
on $\{-1, 0, 1, 2\}$. -/
def cubicLagrangeWeightNeg1 (θ : ℝ) : ℝ := -(θ * (θ - 1) * (θ - 2)) / 6

lemma cubicLagrangeWeightNeg1_def :
    cubicLagrangeWeightNeg1 = fun θ ↦ -(θ * (θ - 1) * (θ - 2)) / 6 := rfl

@[simp, grind =] lemma cubicLagrangeWeightNeg1_apply (θ : ℝ) :
    cubicLagrangeWeightNeg1 θ = -(θ * (θ - 1) * (θ - 2)) / 6 := rfl

/-- Canonical cubic Lagrange weight $\ell_0^{(3)}(\theta) = (\theta + 1)(\theta - 1)(\theta - 2)/2$
on $\{-1, 0, 1, 2\}$. -/
def cubicLagrangeWeight0 (θ : ℝ) : ℝ := (θ + 1) * (θ - 1) * (θ - 2) / 2

lemma cubicLagrangeWeight0_def :
    cubicLagrangeWeight0 = fun θ ↦ (θ + 1) * (θ - 1) * (θ - 2) / 2 := rfl

@[simp, grind =] lemma cubicLagrangeWeight0_apply (θ : ℝ) :
    cubicLagrangeWeight0 θ = (θ + 1) * (θ - 1) * (θ - 2) / 2 := rfl

/-- Canonical cubic Lagrange weight $\ell_1^{(3)}(\theta) = -(\theta + 1)\theta(\theta - 2)/2$
on $\{-1, 0, 1, 2\}$. -/
def cubicLagrangeWeight1 (θ : ℝ) : ℝ := -((θ + 1) * θ * (θ - 2)) / 2

lemma cubicLagrangeWeight1_def :
    cubicLagrangeWeight1 = fun θ ↦ -((θ + 1) * θ * (θ - 2)) / 2 := rfl

@[simp, grind =] lemma cubicLagrangeWeight1_apply (θ : ℝ) :
    cubicLagrangeWeight1 θ = -((θ + 1) * θ * (θ - 2)) / 2 := rfl

/-- Canonical cubic Lagrange weight $\ell_2^{(3)}(\theta) = (\theta + 1)\theta(\theta - 1)/6$
on $\{-1, 0, 1, 2\}$. -/
def cubicLagrangeWeight2 (θ : ℝ) : ℝ := (θ + 1) * θ * (θ - 1) / 6

lemma cubicLagrangeWeight2_def :
    cubicLagrangeWeight2 = fun θ ↦ (θ + 1) * θ * (θ - 1) / 6 := rfl

@[simp, grind =] lemma cubicLagrangeWeight2_apply (θ : ℝ) :
    cubicLagrangeWeight2 θ = (θ + 1) * θ * (θ - 1) / 6 := rfl

/-- Partition of unity: the four centered cubic Lagrange weights sum identically to `1`. -/
theorem cubicLagrangeWeights_sum_eq_one (θ : ℝ) :
    cubicLagrangeWeightNeg1 θ + cubicLagrangeWeight0 θ +
      cubicLagrangeWeight1 θ + cubicLagrangeWeight2 θ = 1 := by
  simp only [cubicLagrangeWeightNeg1_apply, cubicLagrangeWeight0_apply,
    cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]
  ring

/-- Centered $4$-point cubic ($\mathbb{P}_3$) Lagrange interpolator on a uniform grid of spacing
`dx`, using the local stencil `{i - 1, i, i + 1, i + 2}` where `i = gridCellIndex dx x`. -/
def cubicGridInterp (dx : ℝ) (V : ℤ → ℝ) (x : ℝ) : ℝ :=
  let i := gridCellIndex dx x
  let θ := gridLocalCoord dx x
  cubicLagrangeWeightNeg1 θ * V (i - 1) + cubicLagrangeWeight0 θ * V i +
    cubicLagrangeWeight1 θ * V (i + 1) + cubicLagrangeWeight2 θ * V (i + 2)

lemma cubicGridInterp_def (dx : ℝ) (V : ℤ → ℝ) :
    cubicGridInterp dx V = fun x ↦
      cubicLagrangeWeightNeg1 (gridLocalCoord dx x) * V (gridCellIndex dx x - 1) +
        cubicLagrangeWeight0 (gridLocalCoord dx x) * V (gridCellIndex dx x) +
        cubicLagrangeWeight1 (gridLocalCoord dx x) * V (gridCellIndex dx x + 1) +
        cubicLagrangeWeight2 (gridLocalCoord dx x) * V (gridCellIndex dx x + 2) := rfl

@[simp, grind =] lemma cubicGridInterp_apply (dx : ℝ) (V : ℤ → ℝ) (x : ℝ) :
    cubicGridInterp dx V x =
      cubicLagrangeWeightNeg1 (gridLocalCoord dx x) * V (gridCellIndex dx x - 1) +
        cubicLagrangeWeight0 (gridLocalCoord dx x) * V (gridCellIndex dx x) +
        cubicLagrangeWeight1 (gridLocalCoord dx x) * V (gridCellIndex dx x + 1) +
        cubicLagrangeWeight2 (gridLocalCoord dx x) * V (gridCellIndex dx x + 2) := rfl

/-- Centered $4$-point cubic Lagrange interpolation is nodal whenever `dx ≠ 0`. -/
theorem isNodalGridInterpolator_cubicGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    IsNodalGridInterpolator dx (cubicGridInterp dx) := by
  intro V i
  rw [cubicGridInterp_apply, gridCellIndex_uniformGridNode hdx, gridLocalCoord_uniformGridNode hdx,
    cubicLagrangeWeightNeg1_apply, cubicLagrangeWeight0_apply,
    cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]
  ring

/-- Centered $4$-point cubic Lagrange interpolation is linear in the grid sequence `V`. -/
theorem isLinearGridInterpolator_cubicGridInterp (dx : ℝ) :
    IsLinearGridInterpolator (cubicGridInterp dx) := by
  intro a b U V x
  simp only [cubicGridInterp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Centered $4$-point cubic Lagrange interpolation preserves constant grid sequences. -/
theorem isConstantPreservingInterpolator_cubicGridInterp (dx : ℝ) :
    IsConstantPreservingInterpolator (cubicGridInterp dx) := by
  intro c x
  rw [cubicGridInterp_apply, ← add_mul, ← add_mul, ← add_mul, cubicLagrangeWeights_sum_eq_one,
    one_mul]

/-- Centered $4$-point cubic Lagrange interpolation is shift-invariant whenever `dx ≠ 0`. -/
theorem isShiftInvariantGridInterpolator_cubicGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    IsShiftInvariantGridInterpolator dx (cubicGridInterp dx) := by
  intro V k x
  rw [cubicGridInterp_apply, cubicGridInterp_apply, gridCellIndex_add_intCast_mul hdx,
    gridLocalCoord_add_intCast_mul hdx,
    show gridCellIndex dx x - 1 + k = gridCellIndex dx x + k - 1 by ring,
    show gridCellIndex dx x + 1 + k = gridCellIndex dx x + k + 1 by ring,
    show gridCellIndex dx x + 2 + k = gridCellIndex dx x + k + 2 by ring]

/-- Centered $4$-point cubic Lagrange interpolation reproduces all polynomials of degree at most
`3` when `dx ≠ 0`. -/
theorem reproducesPolynomialsUpToDegree_cubicGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    ReproducesPolynomialsUpToDegree dx (cubicGridInterp dx) 3 := by
  intro q hq x
  have hnat : q.natDegree < 4 := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hq)
  have hqeq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (q.coeff 3) * Polynomial.X ^ 3 := by
    rw [q.as_sum_range_C_mul_X_pow' hnat, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_assoc]
  rw [hqeq, cubicGridInterp_apply, sampleUniformGrid_apply, sampleUniformGrid_apply,
    sampleUniformGrid_apply, sampleUniformGrid_apply, cubicLagrangeWeightNeg1_apply,
    cubicLagrangeWeight0_apply, cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]
  conv_rhs => rw [uniformGridNode_add_localCoord hdx x]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, uniformGridNode_apply, Int.cast_add, Int.cast_sub, Int.cast_one,
    Int.cast_ofNat]
  ring

/-- Centered $4$-point cubic Lagrange interpolation is **not** monotone for any `dx ≠ 0`: at
`θ = 1 / 2`, the outer weight $\ell_{-1}^{(3)}(1/2) = -1/16 < 0$ produces a negative midpoint
value on a nonnegative unit impulse at index `-1`. -/
theorem not_isMonotoneGridInterpolator_cubicGridInterp {dx : ℝ} (hdx : dx ≠ 0) :
    ¬ IsMonotoneGridInterpolator (cubicGridInterp dx) := by
  intro hmono
  let U : ℤ → ℝ := fun _ ↦ 0
  let V : ℤ → ℝ := fun j ↦ if j = -1 then 1 else 0
  have hUV : U ≤ V := fun j ↦ by simp only [U, V]; split_ifs <;> norm_num
  have hle := hmono hUV (dx / 2)
  have hcell : gridCellIndex dx (dx / 2) = 0 := by
    rw [gridCellIndex_apply, div_div_cancel_left₀ hdx, Int.floor_eq_iff]; norm_num
  have hcoord : gridLocalCoord dx (dx / 2) = 1 / 2 := by
    rw [gridLocalCoord_apply, hcell, div_div_cancel_left₀ hdx]; norm_num
  have hU0 : cubicGridInterp dx U (dx / 2) = 0 := by rw [cubicGridInterp_apply]; simp [U]
  have hVneg : cubicGridInterp dx V (dx / 2) = -(1 / 16 : ℝ) := by
    rw [cubicGridInterp_apply, hcell, hcoord, cubicLagrangeWeightNeg1_apply,
      cubicLagrangeWeight0_apply, cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]
    simp only [V]; norm_num
  linarith

private lemma continuous_piecewise_cell {dx : ℝ} (hdx : 0 < dx) {F : ℝ → ℝ}
    {cellFun : ℤ → ℝ → ℝ} (hcont : ∀ i : ℤ, Continuous (cellFun i))
    (hagree : ∀ (i : ℤ) {x : ℝ},
      x ∈ Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1)) → F x = cellFun i x)
    (hmatch : ∀ i : ℤ, cellFun i (uniformGridNode dx (i + 1)) =
      cellFun (i + 1) (uniformGridNode dx (i + 1))) : Continuous F := by
  rw [continuous_iff_continuousAt]; intro x₀
  set i := gridCellIndex dx x₀
  have hθ := gridLocalCoord_mem_Ico dx x₀
  have hx₀_ge : uniformGridNode dx i ≤ x₀ := by
    rw [uniformGridNode_add_localCoord hdx.ne' x₀]; linarith [mul_nonneg hθ.1 hdx.le]
  have hx₀_lt : x₀ < uniformGridNode dx (i + 1) := by
    rw [uniformGridNode_add_localCoord hdx.ne' x₀, uniformGridNode_apply, uniformGridNode_apply,
      Int.cast_add, Int.cast_one]
    nlinarith
  rcases eq_or_lt_of_le hx₀_ge with hx₀_eq | hgt
  · rw [← hx₀_eq]
    have hi_mem : uniformGridNode dx i ∈
        Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1)) := by
      rw [Set.mem_Ico, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
      exact ⟨le_rfl, by linarith⟩
    have hsub1 : i - 1 + 1 = i := by ring
    have hFi_prev : F (uniformGridNode dx i) = cellFun (i - 1) (uniformGridNode dx i) := by
      rw [hagree i hi_mem]; have hm := hmatch (i - 1); rw [hsub1] at hm; exact hm.symm
    have hleft : ContinuousWithinAt F (Set.Iic (uniformGridNode dx i)) (uniformGridNode dx i) := by
      have hsub : Set.Icc (uniformGridNode dx (i - 1)) (uniformGridNode dx i) ∈
          nhdsWithin (uniformGridNode dx i) (Set.Iic (uniformGridNode dx i)) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Ioi (uniformGridNode dx (i - 1)), isOpen_Ioi, ?_, fun y hy ↦ ⟨hy.1.le, hy.2⟩⟩
        rw [Set.mem_Ioi, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_one]
        linarith
      refine ((hcont (i - 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ hFi_prev
      filter_upwards [hsub] with y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hylt
      · exact hFi_prev
      · exact hagree (i - 1) (by rw [hsub1]; exact ⟨hy.1, hylt⟩)
    have hright : ContinuousWithinAt F (Set.Ici (uniformGridNode dx i)) (uniformGridNode dx i) := by
      have hsub : Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1)) ∈
          nhdsWithin (uniformGridNode dx i) (Set.Ici (uniformGridNode dx i)) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio (uniformGridNode dx (i + 1)), isOpen_Iio, ?_, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
        rw [Set.mem_Iio, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
        linarith
      refine ((hcont i).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (hagree i hi_mem)
      filter_upwards [hsub] with y hy; exact hagree i hy
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · refine (hcont i).continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hx₀_lt] with y hy; exact (hagree i ⟨hy.1.le, hy.2⟩).symm

/-- For `0 < dx` and any grid sequence `V : ℤ → ℝ`, `linearGridInterp dx V` is continuous on `ℝ`. -/
theorem continuous_linearGridInterp {dx : ℝ} (hdx : 0 < dx) (V : ℤ → ℝ) :
    Continuous (linearGridInterp dx V) := by
  refine continuous_piecewise_cell hdx
    (cellFun := fun i x ↦
      (1 - (x - uniformGridNode dx i) / dx) * V i + ((x - uniformGridNode dx i) / dx) * V (i + 1))
    (fun i ↦ by fun_prop) (fun i x hx ↦ ?_) (fun i ↦ ?_)
  · rw [linearGridInterp_apply, gridCellIndex_eq_of_mem_Ico hdx hx,
      gridLocalCoord_eq_of_mem_Ico hdx hx]
  · have hdx_ne := hdx.ne'
    simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; field_simp; ring

/-- For `0 < dx` and any grid sequence `V : ℤ → ℝ`, `cubicGridInterp dx V` is continuous on `ℝ`. -/
theorem continuous_cubicGridInterp {dx : ℝ} (hdx : 0 < dx) (V : ℤ → ℝ) :
    Continuous (cubicGridInterp dx V) := by
  refine continuous_piecewise_cell hdx
    (cellFun := fun i x ↦
      let θ := (x - uniformGridNode dx i) / dx
      cubicLagrangeWeightNeg1 θ * V (i - 1) + cubicLagrangeWeight0 θ * V i +
        cubicLagrangeWeight1 θ * V (i + 1) + cubicLagrangeWeight2 θ * V (i + 2))
    (fun i ↦ by
      simp only [cubicLagrangeWeightNeg1_apply, cubicLagrangeWeight0_apply,
        cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]
      fun_prop)
    (fun i x hx ↦ ?_) (fun i ↦ ?_)
  · rw [cubicGridInterp_apply, gridCellIndex_eq_of_mem_Ico hdx hx,
      gridLocalCoord_eq_of_mem_Ico hdx hx]
  · have hdx_ne := hdx.ne'
    have hdiff : (uniformGridNode dx (i + 1) - uniformGridNode dx i) / dx = 1 := by
      simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; field_simp; ring
    have hzero : (uniformGridNode dx (i + 1) - uniformGridNode dx (i + 1)) / dx = 0 := by simp
    simp only [hdiff, hzero, cubicLagrangeWeightNeg1_apply, cubicLagrangeWeight0_apply,
      cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]
    ring

private lemma exists_iteratedDeriv_two_eq_zero_of_three_roots {f : ℝ → ℝ} {t₀ t₁ t₂ : ℝ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (hf : ContDiff ℝ 2 f)
    (h0 : f t₀ = 0) (h1 : f t₁ = 0) (h2 : f t₂ = 0) :
    ∃ ξ ∈ Set.Ioo t₀ t₂, iteratedDeriv 2 f ξ = 0 := by
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_zero h01 hf.continuous.continuousOn (h0.trans h1.symm)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero h12 hf.continuous.continuousOn (h1.trans h2.symm)
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_zero (hc₁.2.trans hc₂.1) hf'.continuous.continuousOn
    (hdc₁.trans hdc₂.symm)
  exact ⟨ξ, ⟨hc₁.1.trans hξ.1, hξ.2.trans hc₂.2⟩,
    by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdξ⟩

private lemma exists_iteratedDeriv_four_eq_zero_of_five_roots {f : ℝ → ℝ}
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄)
    (hf : ContDiff ℝ 4 f) (h0 : f t₀ = 0) (h1 : f t₁ = 0) (h2 : f t₂ = 0) (h3 : f t₃ = 0)
    (h4 : f t₄ = 0) : ∃ ξ ∈ Set.Ioo t₀ t₄, iteratedDeriv 4 f ξ = 0 := by
  obtain ⟨a₀, ha₀, hda₀⟩ := exists_deriv_eq_zero h01 hf.continuous.continuousOn (h0.trans h1.symm)
  obtain ⟨a₁, ha₁, hda₁⟩ := exists_deriv_eq_zero h12 hf.continuous.continuousOn (h1.trans h2.symm)
  obtain ⟨a₂, ha₂, hda₂⟩ := exists_deriv_eq_zero h23 hf.continuous.continuousOn (h2.trans h3.symm)
  obtain ⟨a₃, ha₃, hda₃⟩ := exists_deriv_eq_zero h34 hf.continuous.continuousOn (h3.trans h4.symm)
  have hf' : ContDiff ℝ 3 (deriv f) := hf.deriv'
  obtain ⟨b₀, hb₀, hdb₀⟩ := exists_deriv_eq_zero (ha₀.2.trans ha₁.1)
    hf'.continuous.continuousOn (hda₀.trans hda₁.symm)
  obtain ⟨b₁, hb₁, hdb₁⟩ := exists_deriv_eq_zero (ha₁.2.trans ha₂.1)
    hf'.continuous.continuousOn (hda₁.trans hda₂.symm)
  obtain ⟨b₂, hb₂, hdb₂⟩ := exists_deriv_eq_zero (ha₂.2.trans ha₃.1)
    hf'.continuous.continuousOn (hda₂.trans hda₃.symm)
  obtain ⟨ξ, hξ, hdξ⟩ := exists_iteratedDeriv_two_eq_zero_of_three_roots
    (hb₀.2.trans hb₁.1) (hb₁.2.trans hb₂.1) hf'.deriv' hdb₀ hdb₁ hdb₂
  refine ⟨ξ, ⟨ha₀.1.trans (hb₀.1.trans hξ.1), hξ.2.trans (hb₂.2.trans ha₃.2)⟩, ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_succ']; exact hdξ

private lemma iteratedDeriv_comp_affine {n : ℕ} {w : ℝ → ℝ} (hw : ContDiff ℝ n w)
    (x₀ dx s : ℝ) :
    iteratedDeriv n (fun t ↦ w (x₀ + t * dx)) s = dx ^ n * iteratedDeriv n w (x₀ + s * dx) := by
  have h1 : (fun t ↦ w (x₀ + t * dx)) = fun t ↦ (fun u ↦ w (x₀ + u)) (dx * t) := by ext t; ring_nf
  have hshift : ContDiff ℝ n (fun u ↦ w (x₀ + u)) := hw.comp (contDiff_const.add contDiff_id)
  rw [h1, iteratedDeriv_comp_const_mul hshift dx, iteratedDeriv_comp_const_add]; ring_nf

private lemma iteratedDeriv_sub_sub_mul {n : ℕ} {g P ω : ℝ → ℝ} (hg : ContDiff ℝ n g)
    (hP : ContDiff ℝ n P) (hω : ContDiff ℝ n ω) (γ ξ : ℝ) :
    iteratedDeriv n (fun s ↦ g s - P s - γ * ω s) ξ =
      iteratedDeriv n g ξ - iteratedDeriv n P ξ - γ * iteratedDeriv n ω ξ := by
  rw [iteratedDeriv_fun_sub (hg.sub hP).contDiffAt (contDiff_const.mul hω).contDiffAt,
    iteratedDeriv_fun_sub hg.contDiffAt hP.contDiffAt, iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_two_linear (a b ξ : ℝ) :
    iteratedDeriv 2 (fun t ↦ a * t + b) ξ = 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_id, iteratedDeriv_const]; norm_num

private lemma iteratedDeriv_two_quad_unit (ξ : ℝ) :
    iteratedDeriv 2 (fun t ↦ t * (t - 1)) ξ = 2 := by
  have h : (fun t : ℝ ↦ t * (t - 1)) = fun t ↦ t ^ 2 + (-1 : ℝ) * t := by ext t; ring
  rw [h, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]; norm_num [Nat.descFactorial]

private lemma iteratedDeriv_four_cubic (a₃ a₂ a₁ a₀ ξ : ℝ) :
    iteratedDeriv 4 (fun t ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) ξ = 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_pow, iteratedDeriv_pow, iteratedDeriv_fun_id, iteratedDeriv_const]
  norm_num [Nat.descFactorial]

private lemma iteratedDeriv_four_quartic_unit (ξ : ℝ) :
    iteratedDeriv 4 (fun t ↦ (t + 1) * t * (t - 1) * (t - 2)) ξ = 24 := by
  have h : (fun t : ℝ ↦ (t + 1) * t * (t - 1) * (t - 2)) =
      fun t ↦ t ^ 4 + ((-2 : ℝ) * t ^ 3 + (-1 : ℝ) * t ^ 2 + 2 * t + 0) := by ext t; ring
  rw [h, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
    iteratedDeriv_four_cubic]; norm_num [Nat.descFactorial]

/-- Pointwise $\mathbb{P}_1$ Lagrange interpolation error bound: for `0 < dx`, `w ∈ C^2(ℝ)` with
`|iteratedDeriv 2 w y| ≤ M` everywhere, `|w x - linearGridInterp dx (sampleUniformGrid dx w) x| ≤
(1 / 8) * M * dx ^ 2`. -/
theorem abs_sub_linearGridInterp_le {dx M : ℝ} (hdx : 0 < dx) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hM : ∀ y : ℝ, |iteratedDeriv 2 w y| ≤ M) (x : ℝ) :
    |w x - linearGridInterp dx (sampleUniformGrid dx w) x| ≤ (1 / 8 : ℝ) * M * dx ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  set i := gridCellIndex dx x; set θ := gridLocalCoord dx x; set x₀ := uniformGridNode dx i
  have hθ := gridLocalCoord_mem_Ico dx x; have hx := uniformGridNode_add_localCoord hdx.ne' x
  rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ_pos
  · have hxeq : x = x₀ := by rw [hx, ← hθ0]; ring
    rw [hxeq, isNodalGridInterpolator_linearGridInterp hdx.ne', sampleUniformGrid_apply, sub_self,
      abs_zero]; positivity
  · let g : ℝ → ℝ := fun s ↦ w (x₀ + s * dx)
    have hg_cont : ContDiff ℝ 2 g := hw.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    let P : ℝ → ℝ := fun s ↦ (g 1 - g 0) * s + g 0
    let ω : ℝ → ℝ := fun s ↦ s * (s - 1)
    have hωθ_ne : ω θ ≠ 0 := mul_ne_zero hθ_pos.ne' (sub_ne_zero.mpr hθ.2.ne)
    set γ : ℝ := (g θ - P θ) / ω θ
    have hP_cont : ContDiff ℝ 2 P := by fun_prop
    have hω_cont : ContDiff ℝ 2 ω := by fun_prop
    have hφθ : g θ - P θ - γ * ω θ = 0 := by simp only [γ, div_mul_cancel₀ _ hωθ_ne, sub_self]
    obtain ⟨ξ, _, hξ⟩ := exists_iteratedDeriv_two_eq_zero_of_three_roots hθ_pos hθ.2
      ((hg_cont.sub hP_cont).sub (contDiff_const.mul hω_cont))
      (by simp [P, ω]) hφθ (by simp [P, ω])
    have hφ2 := iteratedDeriv_sub_sub_mul hg_cont hP_cont hω_cont γ ξ
    rw [iteratedDeriv_two_linear, iteratedDeriv_two_quad_unit] at hφ2
    have hγ : γ = dx ^ 2 * iteratedDeriv 2 w (x₀ + ξ * dx) / 2 := by
      have hg2 := iteratedDeriv_comp_affine hw x₀ dx ξ; linarith
    have hgθ : g θ = w x := by change w (x₀ + θ * dx) = w x; rw [← hx]
    have hPθ : P θ = linearGridInterp dx (sampleUniformGrid dx w) x := by
      rw [linearGridInterp_apply, sampleUniformGrid_apply, sampleUniformGrid_apply]
      have hx1 : x₀ + 1 * dx = uniformGridNode dx (i + 1) := by
        simp only [x₀, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
      have hx0 : x₀ + 0 * dx = x₀ := by ring
      simp only [P, g, hx1, hx0, x₀, i, θ]; ring
    have herr : w x - linearGridInterp dx (sampleUniformGrid dx w) x =
        dx ^ 2 * iteratedDeriv 2 w (x₀ + ξ * dx) / 2 * ω θ := by
      rw [← hgθ, ← hPθ, ← hγ]; simp [γ, div_mul_cancel₀ _ hωθ_ne]
    have hω_abs : |ω θ| ≤ 1 / 4 := by
      rw [show ω θ = -(θ * (1 - θ)) by simp only [ω]; ring, abs_neg,
        abs_of_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2.le))]
      nlinarith [sq_nonneg (θ - 1 / 2)]
    rw [herr, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg dx),
      abs_of_pos (a := (2 : ℝ)) zero_lt_two]
    calc
      dx ^ 2 * |iteratedDeriv 2 w (x₀ + ξ * dx)| / 2 * |ω θ|
        ≤ dx ^ 2 * M / 2 * (1 / 4) := by
          refine mul_le_mul ?_ hω_abs (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM _) (sq_nonneg dx))
            zero_le_two
      _ = (1 / 8 : ℝ) * M * dx ^ 2 := by ring

/-- Piecewise linear interpolation has uniform interpolation order `1` (`O(dx^2)`) with sharp
constant `1 / 8` on every `(0, dxMax]` (`0 < dxMax`). -/
theorem hasInterpolationOrder_one_linearGridInterp {dxMax : ℝ} (hdxMax : 0 < dxMax) :
    HasInterpolationOrder 1 linearGridInterp (1 / 8) dxMax :=
  ⟨by norm_num, hdxMax, fun _ _ hw hM _ hdx x ↦ abs_sub_linearGridInterp_le hdx.1 hw hM x⟩

/-- Pointwise $\mathbb{P}_3$ Lagrange interpolation error bound: for `0 < dx`, `w ∈ C^4(ℝ)` with
`|iteratedDeriv 4 w y| ≤ M` everywhere, `|w x - cubicGridInterp dx (sampleUniformGrid dx w) x| ≤
(3 / 128) * M * dx ^ 4`. -/
theorem abs_sub_cubicGridInterp_le {dx M : ℝ} (hdx : 0 < dx) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 4 w) (hM : ∀ y : ℝ, |iteratedDeriv 4 w y| ≤ M) (x : ℝ) :
    |w x - cubicGridInterp dx (sampleUniformGrid dx w) x| ≤ (3 / 128 : ℝ) * M * dx ^ 4 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  set i := gridCellIndex dx x; set θ := gridLocalCoord dx x; set x₀ := uniformGridNode dx i
  have hθ := gridLocalCoord_mem_Ico dx x; have hx := uniformGridNode_add_localCoord hdx.ne' x
  rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ_pos
  · have hxeq : x = x₀ := by rw [hx, ← hθ0]; ring
    rw [hxeq, isNodalGridInterpolator_cubicGridInterp hdx.ne', sampleUniformGrid_apply, sub_self,
      abs_zero]; positivity
  · let g : ℝ → ℝ := fun s ↦ w (x₀ + s * dx)
    have hg_cont : ContDiff ℝ 4 g := hw.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    let P : ℝ → ℝ := fun s ↦
      cubicLagrangeWeightNeg1 s * g (-1) + cubicLagrangeWeight0 s * g 0 +
        cubicLagrangeWeight1 s * g 1 + cubicLagrangeWeight2 s * g 2
    let ω : ℝ → ℝ := fun s ↦ (s + 1) * s * (s - 1) * (s - 2)
    have hωθ_ne : ω θ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) hθ_pos.ne') (by linarith)) (by linarith)
    set γ : ℝ := (g θ - P θ) / ω θ
    have hP_cont : ContDiff ℝ 4 P := by
      simp only [P, cubicLagrangeWeightNeg1_apply, cubicLagrangeWeight0_apply,
        cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]; fun_prop
    have hω_cont : ContDiff ℝ 4 ω := by fun_prop
    have hφθ : g θ - P θ - γ * ω θ = 0 := by simp only [γ, div_mul_cancel₀ _ hωθ_ne, sub_self]
    obtain ⟨ξ, _, hξ⟩ := exists_iteratedDeriv_four_eq_zero_of_five_roots
      (by norm_num : (-1 : ℝ) < 0) hθ_pos hθ.2 (by norm_num : (1 : ℝ) < 2)
      ((hg_cont.sub hP_cont).sub (contDiff_const.mul hω_cont))
      (by simp [P, ω]; ring) (by simp [P, ω]) hφθ
      (by simp [P, ω]; ring) (by simp [P, ω]; ring)
    have hP4 : iteratedDeriv 4 P ξ = 0 := by
      have hP_eq : P = fun s ↦
          ((-g (-1) + 3 * g 0 - 3 * g 1 + g 2) / 6) * s ^ 3 +
          ((3 * g (-1) - 6 * g 0 + 3 * g 1) / 6) * s ^ 2 +
          ((-2 * g (-1) - 3 * g 0 + 6 * g 1 - g 2) / 6) * s + g 0 := by
        ext s; simp only [P, cubicLagrangeWeightNeg1_apply, cubicLagrangeWeight0_apply,
          cubicLagrangeWeight1_apply, cubicLagrangeWeight2_apply]; ring
      rw [hP_eq]; exact iteratedDeriv_four_cubic _ _ _ _ ξ
    have hφ4 := iteratedDeriv_sub_sub_mul hg_cont hP_cont hω_cont γ ξ
    rw [hP4, iteratedDeriv_four_quartic_unit] at hφ4
    have hγ : γ = dx ^ 4 * iteratedDeriv 4 w (x₀ + ξ * dx) / 24 := by
      have hg4 := iteratedDeriv_comp_affine hw x₀ dx ξ; linarith
    have hgθ : g θ = w x := by change w (x₀ + θ * dx) = w x; rw [← hx]
    have hPθ : P θ = cubicGridInterp dx (sampleUniformGrid dx w) x := by
      rw [cubicGridInterp_apply, sampleUniformGrid_apply, sampleUniformGrid_apply,
        sampleUniformGrid_apply, sampleUniformGrid_apply]
      have hxm1 : x₀ + (-1 : ℝ) * dx = uniformGridNode dx (i - 1) := by
        simp only [x₀, uniformGridNode_apply, Int.cast_sub, Int.cast_one]; ring
      have hx0 : x₀ + (0 : ℝ) * dx = x₀ := by ring
      have hx1 : x₀ + (1 : ℝ) * dx = uniformGridNode dx (i + 1) := by
        simp only [x₀, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
      have hx2 : x₀ + (2 : ℝ) * dx = uniformGridNode dx (i + 2) := by
        simp only [x₀, uniformGridNode_apply, Int.cast_add, Int.cast_ofNat]; ring
      simp only [P, g, hxm1, hx0, hx1, hx2, x₀, i, θ]
    have herr : w x - cubicGridInterp dx (sampleUniformGrid dx w) x =
        dx ^ 4 * iteratedDeriv 4 w (x₀ + ξ * dx) / 24 * ω θ := by
      rw [← hgθ, ← hPθ, ← hγ]; simp [γ, div_mul_cancel₀ _ hωθ_ne]
    set u : ℝ := θ * (1 - θ)
    have hu0 : 0 ≤ u := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2.le)
    have hu_le : u ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    have hω_abs : |ω θ| ≤ 9 / 16 := by
      rw [show ω θ = u * (2 + u) by simp only [ω, u]; ring, abs_of_nonneg (by positivity)]
      nlinarith
    rw [herr, abs_mul, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hdx.le 4),
      abs_of_pos (a := (24 : ℝ)) (by norm_num)]
    calc
      dx ^ 4 * |iteratedDeriv 4 w (x₀ + ξ * dx)| / 24 * |ω θ|
        ≤ dx ^ 4 * M / 24 * (9 / 16) := by
          refine mul_le_mul ?_ hω_abs (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hdx.le 4)) (by norm_num)
      _ = (3 / 128 : ℝ) * M * dx ^ 4 := by ring

/-- Centered $4$-point cubic Lagrange interpolation has uniform interpolation order `3` (`O(dx^4)`)
with sharp constant `3 / 128` on every `(0, dxMax]` (`0 < dxMax`). -/
theorem hasInterpolationOrder_three_cubicGridInterp {dxMax : ℝ} (hdxMax : 0 < dxMax) :
    HasInterpolationOrder 3 cubicGridInterp (3 / 128) dxMax :=
  ⟨by norm_num, hdxMax, fun _ _ hw hM _ hdx x ↦ abs_sub_cubicGridInterp_le hdx.1 hw hM x⟩

end LinearAndCubicInterpolators

section MaximumPrinciplesAndL2Nonexpansivity

/-- Lower discrete minimum principle for a monotone, constant-preserving interpolator `I`: if
`m ≤ V j` for all `j : ℤ`, then `m ≤ I V x` for all `x : ℝ`. -/
theorem le_interpolator_of_forall_le {I : (ℤ → ℝ) → (ℝ → ℝ)}
    (hmono : IsMonotoneGridInterpolator I) (hconst : IsConstantPreservingInterpolator I)
    {m : ℝ} {V : ℤ → ℝ} (hV : ∀ j : ℤ, m ≤ V j) (x : ℝ) : m ≤ I V x := by
  have hle : (fun _ : ℤ ↦ m) ≤ V := hV; simpa only [hconst m x] using hmono hle x

/-- Upper discrete maximum principle for a monotone, constant-preserving interpolator `I`: if
`V j ≤ M` for all `j : ℤ`, then `I V x ≤ M` for all `x : ℝ`. -/
theorem interpolator_le_of_forall_le {I : (ℤ → ℝ) → (ℝ → ℝ)}
    (hmono : IsMonotoneGridInterpolator I) (hconst : IsConstantPreservingInterpolator I)
    {M : ℝ} {V : ℤ → ℝ} (hV : ∀ j : ℤ, V j ≤ M) (x : ℝ) : I V x ≤ M := by
  have hle : V ≤ (fun _ : ℤ ↦ M) := hV; simpa only [hconst M x] using hmono hle x

/-- Discrete maximum and minimum principle for convex combinations of evaluations of a monotone,
constant-preserving interpolator `I` at arbitrary departure points. -/
theorem convexComb_interpolator_mem_Icc {ι : Type*} (s : Finset ι)
    {I : (ℤ → ℝ) → (ℝ → ℝ)} (hmono : IsMonotoneGridInterpolator I)
    (hconst : IsConstantPreservingInterpolator I)
    {w : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    {m M : ℝ} {V : ℤ → ℝ} (hV : ∀ j : ℤ, V j ∈ Set.Icc m M) (y : ι → ℝ) :
    ∑ k ∈ s, w k * I V (y k) ∈ Set.Icc m M := by
  constructor
  · calc
      m = ∑ k ∈ s, w k * m := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ k ∈ s, w k * I V (y k) := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (le_interpolator_of_forall_le hmono hconst (fun j ↦ (hV j).1) _)
          (hw k hk)
  · calc
      ∑ k ∈ s, w k * I V (y k)
        ≤ ∑ k ∈ s, w k * M := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left
            (interpolator_le_of_forall_le hmono hconst (fun j ↦ (hV j).2) _) (hw k hk)
      _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Pointwise $\ell^\infty$ nonexpansivity for a linear, monotone, constant-preserving interpolator
`I`: if `|U j - V j| ≤ C` for all `j : ℤ`, then `|I U x - I V x| ≤ C` for all `x : ℝ`. -/
theorem abs_interpolator_sub_le {I : (ℤ → ℝ) → (ℝ → ℝ)}
    (hlin : IsLinearGridInterpolator I) (hmono : IsMonotoneGridInterpolator I)
    (hconst : IsConstantPreservingInterpolator I)
    {C : ℝ} {U V : ℤ → ℝ} (hUV : ∀ j : ℤ, |U j - V j| ≤ C) (x : ℝ) :
    |I U x - I V x| ≤ C := by
  rw [← hlin.sub U V x, abs_le]
  exact ⟨le_interpolator_of_forall_le hmono hconst (fun j ↦ (abs_le.mp (hUV j)).1) x,
    interpolator_le_of_forall_le hmono hconst (fun j ↦ (abs_le.mp (hUV j)).2) x⟩

/-- Convex-combination $\ell^\infty$ nonexpansivity for a linear, monotone, constant-preserving
interpolator `I` at arbitrary departure points. -/
theorem convexComb_interpolator_sub_le {ι : Type*} (s : Finset ι)
    {I : (ℤ → ℝ) → (ℝ → ℝ)} (hlin : IsLinearGridInterpolator I)
    (hmono : IsMonotoneGridInterpolator I) (hconst : IsConstantPreservingInterpolator I)
    {w : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    {C : ℝ} {U V : ℤ → ℝ} (hUV : ∀ j : ℤ, |U j - V j| ≤ C) (y : ι → ℝ) :
    |∑ k ∈ s, w k * I U (y k) - ∑ k ∈ s, w k * I V (y k)| ≤ C := by
  have hdiff : ∑ k ∈ s, w k * I U (y k) - ∑ k ∈ s, w k * I V (y k) =
      ∑ k ∈ s, w k * (I U (y k) - I V (y k)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  calc
    |∑ k ∈ s, w k * (I U (y k) - I V (y k))|
      ≤ ∑ k ∈ s, |w k * (I U (y k) - I V (y k))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ s, w k * |I U (y k) - I V (y k)| := Finset.sum_congr rfl fun k hk ↦ by
        rw [abs_mul, abs_of_nonneg (hw k hk)]
    _ ≤ ∑ k ∈ s, w k * C := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (abs_interpolator_sub_le hlin hmono hconst hUV _) (hw k hk)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Unconditional discrete maximum/minimum principle for `linearGridInterp`. -/
theorem linearGridInterp_mem_Icc (dx : ℝ) {m M : ℝ} {V : ℤ → ℝ}
    (hV : ∀ j : ℤ, V j ∈ Set.Icc m M) (x : ℝ) : linearGridInterp dx V x ∈ Set.Icc m M :=
  ⟨le_interpolator_of_forall_le (isMonotoneGridInterpolator_linearGridInterp dx)
      (isConstantPreservingInterpolator_linearGridInterp dx) (fun j ↦ (hV j).1) x,
    interpolator_le_of_forall_le (isMonotoneGridInterpolator_linearGridInterp dx)
      (isConstantPreservingInterpolator_linearGridInterp dx) (fun j ↦ (hV j).2) x⟩

/-- Unconditional $\ell^\infty$ nonexpansivity for `linearGridInterp`. -/
theorem abs_linearGridInterp_sub_le (dx : ℝ) {C : ℝ} {U V : ℤ → ℝ}
    (hUV : ∀ j : ℤ, |U j - V j| ≤ C) (x : ℝ) :
    |linearGridInterp dx U x - linearGridInterp dx V x| ≤ C :=
  abs_interpolator_sub_le (isLinearGridInterpolator_linearGridInterp dx)
    (isMonotoneGridInterpolator_linearGridInterp dx)
    (isConstantPreservingInterpolator_linearGridInterp dx) hUV x

private lemma linearGridInterp_uniformGridNode_add_eq {dx : ℝ} (hdx : dx ≠ 0) (V : ℤ → ℝ)
    (d : ℝ) (i : ℤ) :
    linearGridInterp dx V (uniformGridNode dx i + d) =
      (1 - gridLocalCoord dx d) * V (i + gridCellIndex dx d) +
        gridLocalCoord dx d * V (i + (gridCellIndex dx d + 1)) := by
  have hcomm : uniformGridNode dx i + d = d + (i : ℝ) * dx := by
    rw [uniformGridNode_apply, add_comm]
  rw [linearGridInterp_apply, hcomm, gridCellIndex_add_intCast_mul hdx,
    gridLocalCoord_add_intCast_mul hdx, add_comm (gridCellIndex dx d) i, add_assoc]

/-- Square-summability of constant-shift $\mathbb{P}_1$ interpolation on `ℤ → ℝ` when `dx ≠ 0`. -/
theorem summable_sq_linearGridInterp_uniformGridNode_add {dx : ℝ} (hdx : dx ≠ 0) (d : ℝ)
    {V : ℤ → ℝ} (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun i : ℤ ↦ (linearGridInterp dx V (uniformGridNode dx i + d)) ^ 2) := by
  have hsq : (fun i : ℤ ↦ (linearGridInterp dx V (uniformGridNode dx i + d)) ^ 2) =
      fun i : ℤ ↦ (((1 - gridLocalCoord dx d) • (fun j : ℤ ↦ V (j + gridCellIndex dx d)) +
        gridLocalCoord dx d • (fun j : ℤ ↦ V (j + (gridCellIndex dx d + 1)))) i) ^ 2 := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [linearGridInterp_uniformGridNode_add_eq hdx V d i]
  rw [hsq]
  exact summable_sq_linearComb (1 - gridLocalCoord dx d) (gridLocalCoord dx d)
    ((summable_sq_shift V _).mpr hV) ((summable_sq_shift V _).mpr hV)

/-- Square-summability of backward constant-shift $\mathbb{P}_1$ interpolation on `ℤ → ℝ`
when `dx ≠ 0`. -/
theorem summable_sq_linearGridInterp_uniformGridNode_sub {dx : ℝ} (hdx : dx ≠ 0) (d : ℝ)
    {V : ℤ → ℝ} (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun i : ℤ ↦ (linearGridInterp dx V (uniformGridNode dx i - d)) ^ 2) := by
  simpa only [sub_eq_add_neg] using summable_sq_linearGridInterp_uniformGridNode_add hdx (-d) hV

/-- Unconditional $\ell^2_{\Delta x}$ nonexpansivity of constant-shift $\mathbb{P}_1$ interpolation
`i ↦ linearGridInterp dx V (uniformGridNode dx i + d)` on `ℤ → ℝ` when `0 < dx`. -/
theorem gridL2Norm_linearGridInterp_uniformGridNode_add_le {dx : ℝ} (hdx : 0 < dx) (d : ℝ)
    {V : ℤ → ℝ} (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    gridL2Norm dx (fun i : ℤ ↦ linearGridInterp dx V (uniformGridNode dx i + d)) ≤
      gridL2Norm dx V := by
  set k := gridCellIndex dx d; set θ := gridLocalCoord dx d
  have hθ := gridLocalCoord_mem_Ico dx d
  have hfun : (fun i : ℤ ↦ linearGridInterp dx V (uniformGridNode dx i + d)) =
      (1 - θ) • (fun i : ℤ ↦ V (i + k)) + θ • (fun i : ℤ ↦ V (i + (k + 1))) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact linearGridInterp_uniformGridNode_add_eq hdx.ne' V d i
  rw [hfun]
  have htri := gridL2Norm_convexComb_le hdx.le (1 - θ) θ
    ((summable_sq_shift V k).mpr hV) ((summable_sq_shift V (k + 1)).mpr hV)
  rw [gridL2Norm_shift, gridL2Norm_shift, abs_of_nonneg (sub_nonneg.mpr hθ.2.le),
    abs_of_nonneg hθ.1] at htri
  linarith

/-- Unconditional $\ell^2_{\Delta x}$ nonexpansivity of backward constant-shift $\mathbb{P}_1$
interpolation `i ↦ linearGridInterp dx V (uniformGridNode dx i - d)` on `ℤ → ℝ` when `0 < dx`. -/
theorem gridL2Norm_linearGridInterp_uniformGridNode_sub_le {dx : ℝ} (hdx : 0 < dx) (d : ℝ)
    {V : ℤ → ℝ} (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    gridL2Norm dx (fun i : ℤ ↦ linearGridInterp dx V (uniformGridNode dx i - d)) ≤
      gridL2Norm dx V := by
  simpa only [sub_eq_add_neg] using gridL2Norm_linearGridInterp_uniformGridNode_add_le hdx (-d) hV

/-- Modular index reduction `k ↦ (k % N).toNat : Fin N` for `[NeZero N]`. -/
def periodicGridIndex (N : ℕ) [NeZero N] (k : ℤ) : Fin N :=
  ⟨(k % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hnonneg : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN.ne'
    have hlt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k hN
    omega⟩

lemma periodicGridIndex_def (N : ℕ) [NeZero N] (k : ℤ) :
    periodicGridIndex N k = ⟨(k % (N : ℤ)).toNat, (periodicGridIndex N k).isLt⟩ := rfl

@[simp, grind =] lemma periodicGridIndex_val (N : ℕ) [NeZero N] (k : ℤ) :
    (periodicGridIndex N k : ℕ) = (k % (N : ℤ)).toNat := rfl

/-- Periodic extension of a finite grid vector `W : Fin N → ℝ` (`[NeZero N]`) to `ℤ → ℝ` via
modular reduction `k ↦ W (periodicGridIndex N k)`. -/
def periodicGridExtend {N : ℕ} [NeZero N] (W : Fin N → ℝ) (k : ℤ) : ℝ :=
  W (periodicGridIndex N k)

lemma periodicGridExtend_def {N : ℕ} [NeZero N] (W : Fin N → ℝ) :
    periodicGridExtend W = fun k : ℤ ↦ W (periodicGridIndex N k) := rfl

@[simp, grind =] lemma periodicGridExtend_apply {N : ℕ} [NeZero N] (W : Fin N → ℝ) (k : ℤ) :
    periodicGridExtend W k = W (periodicGridIndex N k) := rfl

/-- Constant-shift periodic $\mathbb{P}_1$ interpolation operator on `Fin N → ℝ` (`[NeZero N]`):
extends `W` $N$-periodically to `ℤ → ℝ` and evaluates `linearGridInterp dx` at
`uniformGridNode dx i + d`. -/
def periodicLinearInterpShift (dx d : ℝ) (N : ℕ) [NeZero N] (W : Fin N → ℝ) (i : Fin N) : ℝ :=
  linearGridInterp dx (periodicGridExtend W) (uniformGridNode dx (i : ℤ) + d)

lemma periodicLinearInterpShift_def (dx d : ℝ) (N : ℕ) [NeZero N] (W : Fin N → ℝ) :
    periodicLinearInterpShift dx d N W =
      fun i : Fin N ↦
        linearGridInterp dx (periodicGridExtend W) (uniformGridNode dx (i : ℤ) + d) := rfl

@[simp, grind =] lemma periodicLinearInterpShift_apply (dx d : ℝ) (N : ℕ) [NeZero N]
    (W : Fin N → ℝ) (i : Fin N) :
    periodicLinearInterpShift dx d N W i =
      linearGridInterp dx (periodicGridExtend W) (uniformGridNode dx (i : ℤ) + d) := rfl

private lemma periodicGridIndex_cancel (N : ℕ) [NeZero N] (k : ℤ) (i : Fin N) :
    periodicGridIndex N ((periodicGridIndex N ((i : ℤ) + k) : ℤ) - k) = i := by
  have hN : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have htoNat : ((periodicGridIndex N ((i : ℤ) + k) : ℕ) : ℤ) = ((i : ℤ) + k) % (N : ℤ) := by
    rw [periodicGridIndex_val]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
  have hmod : (((periodicGridIndex N ((i : ℤ) + k) : ℕ) : ℤ) - k) % (N : ℤ) = (i : ℤ) := by
    rw [htoNat, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (Int.ofNat_lt.mpr i.isLt)
  apply Fin.ext; rw [periodicGridIndex_val, hmod, Int.toNat_natCast]

private lemma periodicGridIndex_add_shift_equiv (N : ℕ) [NeZero N] (k : ℤ) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, periodicGridIndex N ((i : ℤ) + k) = σ i :=
  ⟨⟨fun i ↦ periodicGridIndex N ((i : ℤ) + k), fun i ↦ periodicGridIndex N ((i : ℤ) - k),
    fun i ↦ periodicGridIndex_cancel N k i,
    fun i ↦ by simpa only [sub_eq_add_neg, neg_neg] using periodicGridIndex_cancel N (-k) i⟩,
    fun _ ↦ rfl⟩

/-- Unconditional periodic $\ell^2_{\Delta x}$ nonexpansivity of constant-shift $\mathbb{P}_1$
interpolation `periodicLinearInterpShift dx d N` on `Fin N → ℝ` (`[NeZero N]`, `0 < dx`). -/
theorem isPeriodicL2NonExpansive_periodicLinearInterpShift {dx : ℝ} (hdx : 0 < dx) (d : ℝ)
    (N : ℕ) [NeZero N] : IsPeriodicL2NonExpansive dx (periodicLinearInterpShift dx d N) := by
  set k := gridCellIndex dx d; set θ := gridLocalCoord dx d
  have hθ := gridLocalCoord_mem_Ico dx d
  obtain ⟨σ₀, hσ₀⟩ := periodicGridIndex_add_shift_equiv N k
  obtain ⟨σ₁, hσ₁⟩ := periodicGridIndex_add_shift_equiv N (k + 1)
  intro W
  have hfun : periodicLinearInterpShift dx d N W = (1 - θ) • (W ∘ σ₀) + θ • (W ∘ σ₁) := by
    ext i
    simp only [periodicLinearInterpShift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    rw [linearGridInterp_uniformGridNode_add_eq hdx.ne' (periodicGridExtend W) d (i : ℤ),
      periodicGridExtend_apply, periodicGridExtend_apply, hσ₀ i, hσ₁ i]
  rw [hfun]
  have htri := periodicGridL2Norm_convexComb_le hdx.le (1 - θ) θ (W ∘ σ₀) (W ∘ σ₁)
  rw [periodicGridL2Norm_equiv, periodicGridL2Norm_equiv,
    abs_of_nonneg (sub_nonneg.mpr hθ.2.le), abs_of_nonneg hθ.1] at htri
  linarith

private lemma cubicGridInterp_uniformGridNode_add_eq {dx : ℝ} (hdx : dx ≠ 0) (V : ℤ → ℝ)
    (δ : ℝ) (i : ℤ) :
    cubicGridInterp dx V (uniformGridNode dx i + δ) =
      cubicLagrangeWeightNeg1 (gridLocalCoord dx δ) * V (i + (gridCellIndex dx δ - 1)) +
        cubicLagrangeWeight0 (gridLocalCoord dx δ) * V (i + gridCellIndex dx δ) +
        cubicLagrangeWeight1 (gridLocalCoord dx δ) * V (i + (gridCellIndex dx δ + 1)) +
        cubicLagrangeWeight2 (gridLocalCoord dx δ) * V (i + (gridCellIndex dx δ + 2)) := by
  have hcomm : uniformGridNode dx i + δ = δ + (i : ℝ) * dx := by
    rw [uniformGridNode_apply, add_comm]
  rw [cubicGridInterp_apply, hcomm, gridCellIndex_add_intCast_mul hdx,
    gridLocalCoord_add_intCast_mul hdx,
    show gridCellIndex dx δ + i - 1 = i + (gridCellIndex dx δ - 1) by ring,
    show gridCellIndex dx δ + i = i + gridCellIndex dx δ by ring,
    show i + gridCellIndex dx δ + 1 = i + (gridCellIndex dx δ + 1) by ring,
    show i + gridCellIndex dx δ + 2 = i + (gridCellIndex dx δ + 2) by ring]

private lemma summable_mul_of_summable_sq_int {U V : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun j : ℤ ↦ U j * V j) := by
  have hadd := (((summable_sq_add hU hV).sub hU).sub hV).div_const 2
  refine hadd.congr fun j ↦ ?_; simp only [Pi.add_apply]; ring

private lemma cubic_energy_coeff_identities (s : ℝ) :
    let wₘ := cubicLagrangeWeightNeg1 s
    let w₀ := cubicLagrangeWeight0 s
    let w₁ := cubicLagrangeWeight1 s
    let w₂ := cubicLagrangeWeight2 s
    let p₁ := s * (1 - s)
    let c₂ := p₁ * (2 + p₁) / 12
    let c₃ := p₁ ^ 2 * (2 + p₁) / 36
    1 - (wₘ ^ 2 + w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) = 6 * c₂ + 20 * c₃ ∧
      -(2 * (wₘ * w₀ + w₀ * w₁ + w₁ * w₂)) = -(8 * c₂ + 30 * c₃) ∧
      -(2 * (wₘ * w₁ + w₀ * w₂)) = 2 * c₂ + 12 * c₃ ∧
      -(2 * (wₘ * w₂)) = -(2 * c₃) := by
  dsimp only [cubicLagrangeWeightNeg1, cubicLagrangeWeight0, cubicLagrangeWeight1,
    cubicLagrangeWeight2]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma cubic_stencil_sq_expand (a₀ a₁ a₂ a₃ x₀ x₁ x₂ x₃ : ℝ) :
    (a₀ * x₀ + a₁ * x₁ + a₂ * x₂ + a₃ * x₃) ^ 2 =
      a₀ ^ 2 * x₀ ^ 2 + a₁ ^ 2 * x₁ ^ 2 + a₂ ^ 2 * x₂ ^ 2 + a₃ ^ 2 * x₃ ^ 2 +
        (2 * (a₀ * a₁) * (x₀ * x₁) + 2 * (a₁ * a₂) * (x₁ * x₂) +
          2 * (a₂ * a₃) * (x₂ * x₃)) +
        (2 * (a₀ * a₂) * (x₀ * x₂) + 2 * (a₁ * a₃) * (x₁ * x₃)) +
        2 * (a₀ * a₃) * (x₀ * x₃) := by
  ring

private lemma periodicGridIndex_coe (N : ℕ) [NeZero N] (i : Fin N) :
    periodicGridIndex N (i : ℤ) = i := by
  apply Fin.ext
  rw [periodicGridIndex_val,
    Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (Int.ofNat_lt.mpr i.isLt), Int.toNat_natCast]

private lemma periodicGridIndex_add_shift (N : ℕ) [NeZero N] (k r : ℤ) :
    periodicGridIndex N ((periodicGridIndex N k : ℤ) + r) = periodicGridIndex N (k + r) := by
  have hN : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have htoNat : ((periodicGridIndex N k : ℕ) : ℤ) = k % (N : ℤ) := by
    rw [periodicGridIndex_val]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
  apply Fin.ext
  rw [periodicGridIndex_val, htoNat, periodicGridIndex_val, Int.add_emod, Int.emod_emod,
    ← Int.add_emod]

private lemma tsum_cubic_stencil_sq_eq (a₀ a₁ a₂ a₃ : ℝ) {U : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) :
    ∑' i : ℤ, (a₀ * U (i - 1) + a₁ * U i + a₂ * U (i + 1) + a₃ * U (i + 2)) ^ 2 =
      (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (∑' i : ℤ, (U i) ^ 2) +
        2 * (a₀ * a₁ + a₁ * a₂ + a₂ * a₃) * (∑' i : ℤ, U i * U (i + 1)) +
        2 * (a₀ * a₂ + a₁ * a₃) * (∑' i : ℤ, U i * U (i + 2)) +
        2 * (a₀ * a₃) * (∑' i : ℤ, U i * U (i + 3)) := by
  have hsh : ∀ m : ℤ, Summable (fun i : ℤ ↦ (U (i + m)) ^ 2) :=
    fun m ↦ (summable_sq_shift U m).mpr hU
  have hm1 : Summable (fun i : ℤ ↦ (U (i - 1)) ^ 2) := by
    simpa only [sub_eq_add_neg] using hsh (-1)
  have hmul : ∀ a b : ℤ, Summable (fun i : ℤ ↦ U (i + a) * U (i + b)) :=
    fun a b ↦ summable_mul_of_summable_sq_int (hsh a) (hsh b)
  have ht_sq : ∀ m : ℤ, ∑' i : ℤ, (U (i + m)) ^ 2 = ∑' i : ℤ, (U i) ^ 2 :=
    fun m ↦ (Equiv.addRight m).tsum_eq (fun j ↦ (U j) ^ 2)
  have ht_mul : ∀ m r : ℤ,
      ∑' i : ℤ, U (i + m) * U (i + (m + r)) = ∑' i : ℤ, U i * U (i + r) := fun m r ↦ by
    have h := (Equiv.addRight m).tsum_eq (fun j ↦ U j * U (j + r))
    have harg : (fun c : ℤ ↦ U ((Equiv.addRight m) c) * U ((Equiv.addRight m) c + r)) =
        fun i : ℤ ↦ U (i + m) * U (i + (m + r)) := by
      ext i; change U (i + m) * U (i + m + r) = _; rw [add_assoc]
    rwa [harg] at h
  have h01 : Summable (fun i : ℤ ↦ U (i - 1) * U i) := by
    simpa only [sub_eq_add_neg, add_zero] using hmul (-1) 0
  have h12 : Summable (fun i : ℤ ↦ U i * U (i + 1)) := by
    simpa only [add_zero] using hmul 0 1
  have h02 : Summable (fun i : ℤ ↦ U (i - 1) * U (i + 1)) := by
    simpa only [sub_eq_add_neg] using hmul (-1) 1
  have h13 : Summable (fun i : ℤ ↦ U i * U (i + 2)) := by
    simpa only [add_zero] using hmul 0 2
  have h03 : Summable (fun i : ℤ ↦ U (i - 1) * U (i + 2)) := by
    simpa only [sub_eq_add_neg] using hmul (-1) 2
  have hs0 : Summable (fun i : ℤ ↦ a₀ ^ 2 * (U (i - 1)) ^ 2) := hm1.mul_left _
  have hs1 : Summable (fun i : ℤ ↦ a₁ ^ 2 * (U i) ^ 2) := hU.mul_left _
  have hs2 : Summable (fun i : ℤ ↦ a₂ ^ 2 * (U (i + 1)) ^ 2) := (hsh 1).mul_left _
  have hs3 : Summable (fun i : ℤ ↦ a₃ ^ 2 * (U (i + 2)) ^ 2) := (hsh 2).mul_left _
  have hc01 : Summable (fun i : ℤ ↦ 2 * (a₀ * a₁) * (U (i - 1) * U i)) := h01.mul_left _
  have hc12 : Summable (fun i : ℤ ↦ 2 * (a₁ * a₂) * (U i * U (i + 1))) := h12.mul_left _
  have hc23 : Summable (fun i : ℤ ↦ 2 * (a₂ * a₃) * (U (i + 1) * U (i + 2))) :=
    (hmul 1 2).mul_left _
  have hc02 : Summable (fun i : ℤ ↦ 2 * (a₀ * a₂) * (U (i - 1) * U (i + 1))) :=
    h02.mul_left _
  have hc13 : Summable (fun i : ℤ ↦ 2 * (a₁ * a₃) * (U i * U (i + 2))) := h13.mul_left _
  have hc03 : Summable (fun i : ℤ ↦ 2 * (a₀ * a₃) * (U (i - 1) * U (i + 2))) :=
    h03.mul_left _
  have hexp :
      (fun i : ℤ ↦ (a₀ * U (i - 1) + a₁ * U i + a₂ * U (i + 1) + a₃ * U (i + 2)) ^ 2) =
      fun i : ℤ ↦
        a₀ ^ 2 * (U (i - 1)) ^ 2 + a₁ ^ 2 * (U i) ^ 2 + a₂ ^ 2 * (U (i + 1)) ^ 2 +
          a₃ ^ 2 * (U (i + 2)) ^ 2 +
          (2 * (a₀ * a₁) * (U (i - 1) * U i) + 2 * (a₁ * a₂) * (U i * U (i + 1)) +
            2 * (a₂ * a₃) * (U (i + 1) * U (i + 2))) +
          (2 * (a₀ * a₂) * (U (i - 1) * U (i + 1)) + 2 * (a₁ * a₃) * (U i * U (i + 2))) +
          2 * (a₀ * a₃) * (U (i - 1) * U (i + 2)) := by
    ext i
    exact cubic_stencil_sq_expand a₀ a₁ a₂ a₃ (U (i - 1)) (U i) (U (i + 1)) (U (i + 2))
  rw [hexp]
  have hS1 := ((hs0.add hs1).add hs2).add hs3
  have hS2 := (hc01.add hc12).add hc23
  have hS3 := hc02.add hc13
  rw [((hS1.add hS2).add hS3).tsum_add hc03, (hS1.add hS2).tsum_add hS3, hS1.tsum_add hS2,
    ((hs0.add hs1).add hs2).tsum_add hs3, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1,
    (hc01.add hc12).tsum_add hc23, hc01.tsum_add hc12, hc02.tsum_add hc13]
  simp only [tsum_mul_left]
  have e_m1 : ∑' i : ℤ, (U (i - 1)) ^ 2 = ∑' i : ℤ, (U i) ^ 2 := by
    simpa only [sub_eq_add_neg] using ht_sq (-1)
  have e_m10 : ∑' i : ℤ, U (i - 1) * U i = ∑' i : ℤ, U i * U (i + 1) := by
    simpa only [sub_eq_add_neg, neg_add_cancel, add_zero] using ht_mul (-1) 1
  have e_12 : ∑' i : ℤ, U (i + 1) * U (i + 2) = ∑' i : ℤ, U i * U (i + 1) := by
    simpa only [show (1 : ℤ) + 1 = 2 by norm_num] using ht_mul 1 1
  have e_m11 : ∑' i : ℤ, U (i - 1) * U (i + 1) = ∑' i : ℤ, U i * U (i + 2) := by
    simpa only [sub_eq_add_neg, show (-1 : ℤ) + 2 = 1 by norm_num] using ht_mul (-1) 2
  have e_m12 : ∑' i : ℤ, U (i - 1) * U (i + 2) = ∑' i : ℤ, U i * U (i + 3) := by
    simpa only [sub_eq_add_neg, show (-1 : ℤ) + 3 = 2 by norm_num] using ht_mul (-1) 3
  rw [e_m1, ht_sq 1, ht_sq 2, e_m10, e_12, e_m11, e_m12]
  ring

private lemma finset_sum_cubic_stencil_sq_eq {N : ℕ} [NeZero N] (a₀ a₁ a₂ a₃ : ℝ)
    (W : Fin N → ℝ) :
    ∑ i : Fin N,
        (a₀ * W (periodicGridIndex N ((i : ℤ) - 1)) +
          a₁ * W (periodicGridIndex N (i : ℤ)) +
          a₂ * W (periodicGridIndex N ((i : ℤ) + 1)) +
          a₃ * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2 =
      (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (∑ i : Fin N, (W i) ^ 2) +
        2 * (a₀ * a₁ + a₁ * a₂ + a₂ * a₃) *
          (∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 1))) +
        2 * (a₀ * a₂ + a₁ * a₃) *
          (∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 2))) +
        2 * (a₀ * a₃) *
          (∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 3))) := by
  have hsq_shift : ∀ m : ℤ, ∑ i : Fin N, (W (periodicGridIndex N ((i : ℤ) + m))) ^ 2 =
      ∑ i : Fin N, (W i) ^ 2 := fun m ↦ by
    obtain ⟨σ, hσ⟩ := periodicGridIndex_add_shift_equiv N m
    simp_rw [hσ]; exact Equiv.sum_comp σ (fun j ↦ (W j) ^ 2)
  have hmul_shift : ∀ m r : ℤ,
      ∑ i : Fin N,
        W (periodicGridIndex N ((i : ℤ) + m)) * W (periodicGridIndex N ((i : ℤ) + (m + r))) =
      ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + r)) := fun m r ↦ by
    obtain ⟨σ, hσ⟩ := periodicGridIndex_add_shift_equiv N m
    have harg : ∀ i : Fin N,
        W (periodicGridIndex N ((i : ℤ) + m)) * W (periodicGridIndex N ((i : ℤ) + (m + r))) =
          W (σ i) * W (periodicGridIndex N ((σ i : ℤ) + r)) := fun i ↦ by
      rw [← hσ i, periodicGridIndex_add_shift N ((i : ℤ) + m) r, add_assoc]
    simp_rw [harg]
    exact Equiv.sum_comp σ (fun j : Fin N ↦ W j * W (periodicGridIndex N ((j : ℤ) + r)))
  have hexp : ∀ i : Fin N,
      (a₀ * W (periodicGridIndex N ((i : ℤ) - 1)) +
        a₁ * W (periodicGridIndex N (i : ℤ)) +
        a₂ * W (periodicGridIndex N ((i : ℤ) + 1)) +
        a₃ * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2 =
      a₀ ^ 2 * (W (periodicGridIndex N ((i : ℤ) - 1))) ^ 2 +
        a₁ ^ 2 * (W i) ^ 2 +
        a₂ ^ 2 * (W (periodicGridIndex N ((i : ℤ) + 1))) ^ 2 +
        a₃ ^ 2 * (W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2 +
        (2 * (a₀ * a₁) * (W (periodicGridIndex N ((i : ℤ) - 1)) * W i) +
          2 * (a₁ * a₂) * (W i * W (periodicGridIndex N ((i : ℤ) + 1))) +
          2 * (a₂ * a₃) *
            (W (periodicGridIndex N ((i : ℤ) + 1)) * W (periodicGridIndex N ((i : ℤ) + 2)))) +
        (2 * (a₀ * a₂) *
            (W (periodicGridIndex N ((i : ℤ) - 1)) * W (periodicGridIndex N ((i : ℤ) + 1))) +
          2 * (a₁ * a₃) * (W i * W (periodicGridIndex N ((i : ℤ) + 2)))) +
        2 * (a₀ * a₃) *
          (W (periodicGridIndex N ((i : ℤ) - 1)) * W (periodicGridIndex N ((i : ℤ) + 2))) := by
    intro i; rw [periodicGridIndex_coe N i]; exact cubic_stencil_sq_expand _ _ _ _ _ _ _ _
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e_m1 : ∑ i : Fin N, (W (periodicGridIndex N ((i : ℤ) - 1))) ^ 2 =
      ∑ i : Fin N, (W i) ^ 2 := by
    simpa only [sub_eq_add_neg] using hsq_shift (-1)
  have e_m10 : ∑ i : Fin N, W (periodicGridIndex N ((i : ℤ) - 1)) * W i =
      ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 1)) := by
    simpa only [sub_eq_add_neg, neg_add_cancel, add_zero, periodicGridIndex_coe] using
      hmul_shift (-1) 1
  have e_12 : ∑ i : Fin N,
      W (periodicGridIndex N ((i : ℤ) + 1)) * W (periodicGridIndex N ((i : ℤ) + 2)) =
      ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 1)) := by
    simpa only [show (1 : ℤ) + 1 = 2 by norm_num] using hmul_shift 1 1
  have e_m11 : ∑ i : Fin N,
      W (periodicGridIndex N ((i : ℤ) - 1)) * W (periodicGridIndex N ((i : ℤ) + 1)) =
      ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 2)) := by
    simpa only [sub_eq_add_neg, show (-1 : ℤ) + 2 = 1 by norm_num] using hmul_shift (-1) 2
  have e_m12 : ∑ i : Fin N,
      W (periodicGridIndex N ((i : ℤ) - 1)) * W (periodicGridIndex N ((i : ℤ) + 2)) =
      ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 3)) := by
    simpa only [sub_eq_add_neg, show (-1 : ℤ) + 3 = 2 by norm_num] using hmul_shift (-1) 3
  rw [e_m1, hsq_shift 1, hsq_shift 2, e_m10, e_12, e_m11, e_m12]
  ring

/-- Square-summability of constant-shift $\mathbb{P}_3$ interpolation on `ℤ → ℝ`
when `dx ≠ 0`. -/
theorem summable_sq_cubicGridInterp_uniformGridNode_add {dx : ℝ} (hdx : dx ≠ 0) (δ : ℝ)
    {V : ℤ → ℝ} (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun i : ℤ ↦ (cubicGridInterp dx V (uniformGridNode dx i + δ)) ^ 2) := by
  set k := gridCellIndex dx δ; set s := gridLocalCoord dx δ
  have h1 := summable_sq_linearComb (cubicLagrangeWeightNeg1 s) (cubicLagrangeWeight0 s)
    ((summable_sq_shift V (k - 1)).mpr hV) ((summable_sq_shift V k).mpr hV)
  have h2 := summable_sq_linearComb (cubicLagrangeWeight1 s) (cubicLagrangeWeight2 s)
    ((summable_sq_shift V (k + 1)).mpr hV) ((summable_sq_shift V (k + 2)).mpr hV)
  refine (summable_sq_add h1 h2).congr fun i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [cubicGridInterp_uniformGridNode_add_eq hdx V δ i]; ring

/-- Unconditional $\ell^2_{\Delta x}$ nonexpansivity of constant-shift $\mathbb{P}_3$ interpolation
`i ↦ cubicGridInterp dx V (uniformGridNode dx i + δ)` on `ℤ → ℝ` when `0 < dx`. -/
theorem gridL2Norm_cubicGridInterp_uniformGridNode_add_le {dx : ℝ} (hdx : 0 < dx) (δ : ℝ)
    {V : ℤ → ℝ} (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    gridL2Norm dx (fun i : ℤ ↦ cubicGridInterp dx V (uniformGridNode dx i + δ)) ≤
      gridL2Norm dx V := by
  set k := gridCellIndex dx δ; set s := gridLocalCoord dx δ
  have hs := gridLocalCoord_mem_Ico dx δ
  let U : ℤ → ℝ := fun i ↦ V (i + k)
  have hU : Summable (fun j : ℤ ↦ (U j) ^ 2) := (summable_sq_shift V k).mpr hV
  have hfun : (fun i : ℤ ↦ (cubicGridInterp dx V (uniformGridNode dx i + δ)) ^ 2) =
      fun i : ℤ ↦
        (cubicLagrangeWeightNeg1 s * U (i - 1) + cubicLagrangeWeight0 s * U i +
          cubicLagrangeWeight1 s * U (i + 1) + cubicLagrangeWeight2 s * U (i + 2)) ^ 2 := by
    ext i; rw [cubicGridInterp_uniformGridNode_add_eq hdx.ne' V δ i]
    simp only [U, k, s, show i - 1 + gridCellIndex dx δ = i + (gridCellIndex dx δ - 1) by ring,
      show i + 1 + gridCellIndex dx δ = i + (gridCellIndex dx δ + 1) by ring,
      show i + 2 + gridCellIndex dx δ = i + (gridCellIndex dx δ + 2) by ring]
  have hB := tsum_cubic_stencil_sq_eq (cubicLagrangeWeightNeg1 s) (cubicLagrangeWeight0 s)
    (cubicLagrangeWeight1 s) (cubicLagrangeWeight2 s) hU
  have hD2 := tsum_cubic_stencil_sq_eq 1 (-2) 1 0 hU
  have hD3 := tsum_cubic_stencil_sq_eq (-1) 3 (-3) 1 hU
  set p₁ := s * (1 - s)
  have hp₁ : 0 ≤ p₁ := mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le)
  set c₂ := p₁ * (2 + p₁) / 12
  set c₃ := p₁ ^ 2 * (2 + p₁) / 36
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  obtain ⟨h0, h1, h2, h3⟩ := cubic_energy_coeff_identities s
  have hD2_nonneg :
      0 ≤ ∑' i : ℤ, (1 * U (i - 1) + (-2) * U i + 1 * U (i + 1) + 0 * U (i + 2)) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hD3_nonneg :
      0 ≤ ∑' i : ℤ, ((-1) * U (i - 1) + 3 * U i + (-3) * U (i + 1) + 1 * U (i + 2)) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hdiff : (∑' i : ℤ, (U i) ^ 2) -
      (∑' i : ℤ, (cubicLagrangeWeightNeg1 s * U (i - 1) + cubicLagrangeWeight0 s * U i +
        cubicLagrangeWeight1 s * U (i + 1) + cubicLagrangeWeight2 s * U (i + 2)) ^ 2) =
      c₂ * (∑' i : ℤ, (1 * U (i - 1) + (-2) * U i + 1 * U (i + 1) + 0 * U (i + 2)) ^ 2) +
        c₃ * (∑' i : ℤ,
          ((-1) * U (i - 1) + 3 * U i + (-3) * U (i + 1) + 1 * U (i + 2)) ^ 2) := by
    rw [hB, hD2, hD3]
    set S₀ := ∑' i : ℤ, (U i) ^ 2
    set S₁ := ∑' i : ℤ, U i * U (i + 1)
    set S₂ := ∑' i : ℤ, U i * U (i + 2)
    set S₃ := ∑' i : ℤ, U i * U (i + 3)
    have hcoeff :
        (1 - (cubicLagrangeWeightNeg1 s ^ 2 + cubicLagrangeWeight0 s ^ 2 +
            cubicLagrangeWeight1 s ^ 2 + cubicLagrangeWeight2 s ^ 2)) * S₀ +
          (-(2 * (cubicLagrangeWeightNeg1 s * cubicLagrangeWeight0 s +
            cubicLagrangeWeight0 s * cubicLagrangeWeight1 s +
            cubicLagrangeWeight1 s * cubicLagrangeWeight2 s))) * S₁ +
          (-(2 * (cubicLagrangeWeightNeg1 s * cubicLagrangeWeight1 s +
            cubicLagrangeWeight0 s * cubicLagrangeWeight2 s))) * S₂ +
          (-(2 * (cubicLagrangeWeightNeg1 s * cubicLagrangeWeight2 s))) * S₃ =
        (6 * c₂ + 20 * c₃) * S₀ + (-(8 * c₂ + 30 * c₃)) * S₁ +
          (2 * c₂ + 12 * c₃) * S₂ + (-(2 * c₃)) * S₃ := by
      rw [h0, h1, h2, h3]
    linarith
  have htsum_le : ∑' i : ℤ, (cubicGridInterp dx V (uniformGridNode dx i + δ)) ^ 2 ≤
      ∑' i : ℤ, (V i) ^ 2 := by
    have hU_eq : ∑' i : ℤ, (U i) ^ 2 = ∑' i : ℤ, (V i) ^ 2 :=
      (Equiv.addRight k).tsum_eq (fun j ↦ (V j) ^ 2)
    rw [hfun, ← hU_eq]
    nlinarith [mul_nonneg hc₂ hD2_nonneg, mul_nonneg hc₃ hD3_nonneg]
  rw [gridL2Norm_apply, gridL2Norm_apply, gridL2NormSq_apply, gridL2NormSq_apply]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htsum_le hdx.le)

/-- Constant-shift periodic $\mathbb{P}_3$ interpolation operator on `Fin N → ℝ` (`[NeZero N]`):
evaluates the centered $4$-point cubic Lagrange weights at
`gridLocalCoord dx (uniformGridNode dx i.val + δ)` on the periodic stencil
`{k - 1, k, k + 1, k + 2}` where `k = gridCellIndex dx (uniformGridNode dx i.val + δ)`. -/
def periodicCubicInterpShift {N : ℕ} [NeZero N] (dx δ : ℝ) (V : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  let k := gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ)
  let θ := gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)
  cubicLagrangeWeightNeg1 θ * V (periodicGridIndex N (k - 1)) +
    cubicLagrangeWeight0 θ * V (periodicGridIndex N k) +
    cubicLagrangeWeight1 θ * V (periodicGridIndex N (k + 1)) +
    cubicLagrangeWeight2 θ * V (periodicGridIndex N (k + 2))

lemma periodicCubicInterpShift_def {N : ℕ} [NeZero N] (dx δ : ℝ) (V : Fin N → ℝ) :
    periodicCubicInterpShift dx δ V =
      fun i : Fin N ↦
        cubicLagrangeWeightNeg1 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
            V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ) - 1)) +
          cubicLagrangeWeight0 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
            V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ))) +
          cubicLagrangeWeight1 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
            V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ) + 1)) +
          cubicLagrangeWeight2 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
            V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ) + 2)) :=
  rfl

@[simp, grind =] lemma periodicCubicInterpShift_apply {N : ℕ} [NeZero N] (dx δ : ℝ)
    (V : Fin N → ℝ) (i : Fin N) :
    periodicCubicInterpShift dx δ V i =
      cubicLagrangeWeightNeg1 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
          V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ) - 1)) +
        cubicLagrangeWeight0 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
          V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ))) +
        cubicLagrangeWeight1 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
          V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ) + 1)) +
        cubicLagrangeWeight2 (gridLocalCoord dx (uniformGridNode dx (i : ℤ) + δ)) *
          V (periodicGridIndex N (gridCellIndex dx (uniformGridNode dx (i : ℤ) + δ) + 2)) := rfl

/-- Unconditional periodic $\ell^2_{\Delta x}$ nonexpansivity of constant-shift $\mathbb{P}_3$
interpolation `periodicCubicInterpShift dx δ` on `Fin N → ℝ` (`[NeZero N]`, `0 < dx`). -/
theorem isPeriodicL2NonExpansive_periodicCubicInterpShift {N : ℕ} [NeZero N] {dx : ℝ}
    (hdx : 0 < dx) (δ : ℝ) :
    IsPeriodicL2NonExpansive dx (periodicCubicInterpShift (N := N) dx δ) := by
  set k := gridCellIndex dx δ; set s := gridLocalCoord dx δ
  have hs := gridLocalCoord_mem_Ico dx δ
  obtain ⟨σ, hσ⟩ := periodicGridIndex_add_shift_equiv N k
  intro V
  let W : Fin N → ℝ := V ∘ σ
  have hshift_eq : ∀ i : Fin N,
      periodicCubicInterpShift dx δ V i =
        cubicLagrangeWeightNeg1 s * W (periodicGridIndex N ((i : ℤ) - 1)) +
          cubicLagrangeWeight0 s * W (periodicGridIndex N (i : ℤ)) +
          cubicLagrangeWeight1 s * W (periodicGridIndex N ((i : ℤ) + 1)) +
          cubicLagrangeWeight2 s * W (periodicGridIndex N ((i : ℤ) + 2)) := fun i ↦ by
    have hcomm : uniformGridNode dx (i : ℤ) + δ = δ + ((i : ℤ) : ℝ) * dx := by
      rw [uniformGridNode_apply, add_comm]
    have hW : ∀ m : ℤ,
        W (periodicGridIndex N ((i : ℤ) + m)) = V (periodicGridIndex N (k + (i : ℤ) + m)) :=
      fun m ↦ by
        simp only [W, Function.comp_apply, ← hσ, periodicGridIndex_add_shift]
        congr 2; ring
    rw [periodicCubicInterpShift_apply, hcomm, gridCellIndex_add_intCast_mul hdx.ne',
      gridLocalCoord_add_intCast_mul hdx.ne']
    have hm1 : W (periodicGridIndex N ((i : ℤ) - 1)) =
        V (periodicGridIndex N (k + (i : ℤ) - 1)) := by
      simpa only [sub_eq_add_neg] using hW (-1)
    have h0 : W (periodicGridIndex N (i : ℤ)) = V (periodicGridIndex N (k + (i : ℤ))) := by
      simpa only [add_zero] using hW 0
    rw [hm1, h0, hW 1, hW 2]
  have hB := finset_sum_cubic_stencil_sq_eq (cubicLagrangeWeightNeg1 s) (cubicLagrangeWeight0 s)
    (cubicLagrangeWeight1 s) (cubicLagrangeWeight2 s) W
  have hD2 := finset_sum_cubic_stencil_sq_eq 1 (-2) 1 0 W
  have hD3 := finset_sum_cubic_stencil_sq_eq (-1) 3 (-3) 1 W
  set p₁ := s * (1 - s)
  have hp₁ : 0 ≤ p₁ := mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le)
  set c₂ := p₁ * (2 + p₁) / 12
  set c₃ := p₁ ^ 2 * (2 + p₁) / 36
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  obtain ⟨h0, h1, h2, h3⟩ := cubic_energy_coeff_identities s
  have hD2_nonneg : 0 ≤ ∑ i : Fin N,
      (1 * W (periodicGridIndex N ((i : ℤ) - 1)) + (-2) * W (periodicGridIndex N (i : ℤ)) +
        1 * W (periodicGridIndex N ((i : ℤ) + 1)) +
        0 * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD3_nonneg : 0 ≤ ∑ i : Fin N,
      ((-1) * W (periodicGridIndex N ((i : ℤ) - 1)) + 3 * W (periodicGridIndex N (i : ℤ)) +
        (-3) * W (periodicGridIndex N ((i : ℤ) + 1)) +
        1 * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : (∑ i : Fin N, (W i) ^ 2) -
      (∑ i : Fin N,
        (cubicLagrangeWeightNeg1 s * W (periodicGridIndex N ((i : ℤ) - 1)) +
          cubicLagrangeWeight0 s * W (periodicGridIndex N (i : ℤ)) +
          cubicLagrangeWeight1 s * W (periodicGridIndex N ((i : ℤ) + 1)) +
          cubicLagrangeWeight2 s * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2) =
      c₂ * (∑ i : Fin N,
        (1 * W (periodicGridIndex N ((i : ℤ) - 1)) + (-2) * W (periodicGridIndex N (i : ℤ)) +
          1 * W (periodicGridIndex N ((i : ℤ) + 1)) +
          0 * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2) +
        c₃ * (∑ i : Fin N,
          ((-1) * W (periodicGridIndex N ((i : ℤ) - 1)) + 3 * W (periodicGridIndex N (i : ℤ)) +
            (-3) * W (periodicGridIndex N ((i : ℤ) + 1)) +
            1 * W (periodicGridIndex N ((i : ℤ) + 2))) ^ 2) := by
    rw [hB, hD2, hD3]
    set S₀ := ∑ i : Fin N, (W i) ^ 2
    set S₁ := ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 1))
    set S₂ := ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 2))
    set S₃ := ∑ i : Fin N, W i * W (periodicGridIndex N ((i : ℤ) + 3))
    have hcoeff :
        (1 - (cubicLagrangeWeightNeg1 s ^ 2 + cubicLagrangeWeight0 s ^ 2 +
            cubicLagrangeWeight1 s ^ 2 + cubicLagrangeWeight2 s ^ 2)) * S₀ +
          (-(2 * (cubicLagrangeWeightNeg1 s * cubicLagrangeWeight0 s +
            cubicLagrangeWeight0 s * cubicLagrangeWeight1 s +
            cubicLagrangeWeight1 s * cubicLagrangeWeight2 s))) * S₁ +
          (-(2 * (cubicLagrangeWeightNeg1 s * cubicLagrangeWeight1 s +
            cubicLagrangeWeight0 s * cubicLagrangeWeight2 s))) * S₂ +
          (-(2 * (cubicLagrangeWeightNeg1 s * cubicLagrangeWeight2 s))) * S₃ =
        (6 * c₂ + 20 * c₃) * S₀ + (-(8 * c₂ + 30 * c₃)) * S₁ +
          (2 * c₂ + 12 * c₃) * S₂ + (-(2 * c₃)) * S₃ := by
      rw [h0, h1, h2, h3]
    linarith
  have hsum_le : ∑ i : Fin N, (periodicCubicInterpShift dx δ V i) ^ 2 ≤
      ∑ i : Fin N, (V i) ^ 2 := by
    have hW_eq : ∑ i : Fin N, (W i) ^ 2 = ∑ i : Fin N, (V i) ^ 2 :=
      Equiv.sum_comp σ (fun j ↦ (V j) ^ 2)
    simp_rw [hshift_eq]
    rw [← hW_eq]
    nlinarith [mul_nonneg hc₂ hD2_nonneg, mul_nonneg hc₃ hD3_nonneg]
  rw [periodicGridL2Norm_apply, periodicGridL2Norm_apply, periodicGridL2NormSq_apply,
    periodicGridL2NormSq_apply]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le hdx.le)

end MaximumPrinciplesAndL2Nonexpansivity

section InterpolatorWitnesses

/-- Positive witness for `IsNodalGridInterpolator`: `linearGridInterp 1` is nodal. -/
theorem isNodalGridInterpolator_witness : IsNodalGridInterpolator 1 (linearGridInterp 1) :=
  isNodalGridInterpolator_linearGridInterp one_ne_zero

/-- Negative witness for `IsNodalGridInterpolator`: the zero interpolator is not nodal. -/
theorem not_isNodalGridInterpolator_zero (dx : ℝ) : ¬ IsNodalGridInterpolator dx (fun _ _ ↦ 0) := by
  intro h; have h0 := h (fun _ ↦ 1) 0; norm_num at h0

/-- Positive witness for `IsLinearGridInterpolator`: `linearGridInterp 1` is linear. -/
theorem isLinearGridInterpolator_witness : IsLinearGridInterpolator (linearGridInterp 1) :=
  isLinearGridInterpolator_linearGridInterp 1

/-- Negative witness for `IsLinearGridInterpolator`: the constant-one interpolator is not linear. -/
theorem not_isLinearGridInterpolator_const_one : ¬ IsLinearGridInterpolator (fun _ _ ↦ 1) := by
  intro h; have h0 := h 0 0 (fun _ ↦ 0) (fun _ ↦ 0) 0; norm_num at h0

/-- Positive witness for `IsConstantPreservingInterpolator`: `linearGridInterp 1` preserves
constants. -/
theorem isConstantPreservingInterpolator_witness :
    IsConstantPreservingInterpolator (linearGridInterp 1) :=
  isConstantPreservingInterpolator_linearGridInterp 1

/-- Negative witness for `IsConstantPreservingInterpolator`: the zero interpolator does not
preserve constants. -/
theorem not_isConstantPreservingInterpolator_zero :
    ¬ IsConstantPreservingInterpolator (fun _ _ ↦ 0) := by
  intro h; have h1 := h 1 0; norm_num at h1

/-- Positive witness for `IsMonotoneGridInterpolator`: `linearGridInterp 1` is monotone. -/
theorem isMonotoneGridInterpolator_witness : IsMonotoneGridInterpolator (linearGridInterp 1) :=
  isMonotoneGridInterpolator_linearGridInterp 1

/-- Negative witness for `IsMonotoneGridInterpolator`: `cubicGridInterp 1` fails monotonicity. -/
theorem not_isMonotoneGridInterpolator_witness : ¬ IsMonotoneGridInterpolator (cubicGridInterp 1) :=
  not_isMonotoneGridInterpolator_cubicGridInterp one_ne_zero

/-- Positive witness for `IsShiftInvariantGridInterpolator`: `linearGridInterp 1` is
shift-invariant. -/
theorem isShiftInvariantGridInterpolator_witness :
    IsShiftInvariantGridInterpolator 1 (linearGridInterp 1) :=
  isShiftInvariantGridInterpolator_linearGridInterp one_ne_zero

/-- Negative witness for `IsShiftInvariantGridInterpolator`: evaluating at index `0` is not
shift-invariant. -/
theorem not_isShiftInvariantGridInterpolator_eval_zero (dx : ℝ) :
    ¬ IsShiftInvariantGridInterpolator dx (fun V _ ↦ V 0) := by
  intro h; have h1 := h (fun i ↦ if i = 1 then 1 else 0) 1 0; norm_num at h1

/-- Positive witness for `ReproducesPolynomialsUpToDegree`: `cubicGridInterp 1` reproduces
cubic polynomials. -/
theorem reproducesPolynomialsUpToDegree_witness :
    ReproducesPolynomialsUpToDegree 1 (cubicGridInterp 1) 3 :=
  reproducesPolynomialsUpToDegree_cubicGridInterp one_ne_zero

/-- Negative witness for `ReproducesPolynomialsUpToDegree`: `linearGridInterp 1` does not reproduce
the quadratic polynomial `X ^ 2`. -/
theorem not_reproducesPolynomialsUpToDegree_two_linearGridInterp :
    ¬ ReproducesPolynomialsUpToDegree 1 (linearGridInterp 1) 2 := by
  intro h
  have hhalf := h (Polynomial.X ^ 2) (by simp) (1 / 2)
  have hcell : gridCellIndex 1 (1 / 2 : ℝ) = 0 := by
    rw [gridCellIndex_apply, Int.floor_eq_iff]; norm_num
  have hcoord : gridLocalCoord 1 (1 / 2 : ℝ) = 1 / 2 := by
    rw [gridLocalCoord_apply, hcell]; norm_num
  rw [linearGridInterp_apply, hcell, hcoord, sampleUniformGrid_apply, sampleUniformGrid_apply,
    uniformGridNode_apply, uniformGridNode_apply] at hhalf
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hhalf; norm_num at hhalf

/-- Positive witness for `HasInterpolationOrder`: `linearGridInterp` has order `1` with constant
`1 / 8` on `(0, 1]`. -/
theorem hasInterpolationOrder_witness : HasInterpolationOrder 1 linearGridInterp (1 / 8) 1 :=
  hasInterpolationOrder_one_linearGridInterp one_pos

/-- Negative witness for `HasInterpolationOrder`: the zero interpolator fails order `1` on the
constant function `1` (whose second derivative vanishes identically). -/
theorem not_hasInterpolationOrder_zero (C dxMax : ℝ) :
    ¬ HasInterpolationOrder 1 (fun _ _ _ ↦ 0) C dxMax := by
  intro h
  have hconst : ContDiff ℝ (1 + 1 : ℕ) (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hM : ∀ y : ℝ, |iteratedDeriv (1 + 1) (fun _ : ℝ ↦ (1 : ℝ)) y| ≤ 0 := by
    intro y; rw [iteratedDeriv_const]; norm_num
  have hbound := h.2.2 (fun _ ↦ 1) 0 hconst hM dxMax ⟨h.2.1, le_rfl⟩ 0
  norm_num at hbound

end InterpolatorWitnesses

end NumericalAnalysis

