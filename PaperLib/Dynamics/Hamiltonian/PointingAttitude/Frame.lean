module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Axis Pointing Attitude Frames and Transverse Kinematics

Under standard Lean axioms, algebraic, geometric, and differential properties of three-axis
pointing attitude frames on $\mathbb{R}^3$ (`Fin 3 → ℝ`) constructed from a line-of-sight vector
$\rho$ and an inertial reference vector $k$, reusing
`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`:

1. **Euclidean norm and unit normalization**: `PaperLib.Dynamics.euclidNorm` and
   `PaperLib.Dynamics.unitVec`, with positivity, scaling, `EuclideanSpace` norm equivalence,
   Lagrange's identity, and Cauchy–Schwarz bounds.
2. **Three-axis pointing triad and $\mathrm{SO}(3)$ command frame**:
   `PaperLib.Dynamics.pointingZ`, `PaperLib.Dynamics.pointingX`, `PaperLib.Dynamics.pointingY`,
   and `PaperLib.Dynamics.pointingFrame`, establishing orthonormality, right-handed cross-product
   closure, $\mathrm{SO}(3)$ membership, and explicit projections of the reference vector $k$.
3. **Transverse angular velocity and quadratic control convexity**:
   `PaperLib.Dynamics.transverseAngularVel`, boresight orthogonality, the boresight derivative
   transport identity $\omega_{\perp}(\rho, \rho') \times \hat{z}$, quadratic dependence along
   affine-in-control directions $\rho' = u \nu + w_0$, first and second derivatives in $u$, and
   strict convexity whenever $\rho \times \nu \neq 0$.

## Main definitions

- `PaperLib.Dynamics.euclidNorm`, `PaperLib.Dynamics.unitVec`: Euclidean norm and unit
  normalization on `Fin 3 → ℝ`.
- `PaperLib.Dynamics.pointingZ`, `PaperLib.Dynamics.pointingX`, `PaperLib.Dynamics.pointingY`,
  `PaperLib.Dynamics.pointingFrame`: three-axis pointing triad and $\mathrm{SO}(3)$ command frame.
- `PaperLib.Dynamics.transverseAngularVel`: transverse angular velocity
  $(\rho \cdot \rho)^{-1}(\rho \times \rho')$.

## Main results

- **Euclidean norm & normalization**: `PaperLib.Dynamics.euclidNorm_nonneg`,
  `PaperLib.Dynamics.euclidNorm_sq`, `PaperLib.Dynamics.euclidNorm_eq_zero_iff`,
  `PaperLib.Dynamics.euclidNorm_pos_iff`, `PaperLib.Dynamics.euclidNorm_smul`,
  `PaperLib.Dynamics.euclidNorm_eq_norm_toLp`,
  `PaperLib.Dynamics.sq_dotProduct_le_dotProduct_self`,
  `PaperLib.Dynamics.sq_dotProduct_lt_of_cross_ne_zero`,
  `PaperLib.Dynamics.dotProduct_unitVec_self`, `PaperLib.Dynamics.euclidNorm_unitVec`,
  `PaperLib.Dynamics.euclidNorm_smul_unitVec`.
- **Pointing triad & $\mathrm{SO}(3)$ frame**: `PaperLib.Dynamics.pointingZ_cross_ne_zero_iff`,
  `PaperLib.Dynamics.pointingZ_dot_self`, `PaperLib.Dynamics.pointingX_dot_self`,
  `PaperLib.Dynamics.pointingZ_dot_pointingX`, `PaperLib.Dynamics.pointingY_dot_self`,
  `PaperLib.Dynamics.pointingZ_dot_pointingY`, `PaperLib.Dynamics.pointingX_dot_pointingY`,
  `PaperLib.Dynamics.pointingX_cross_pointingY`, `PaperLib.Dynamics.pointingY_cross_pointingZ`,
  `PaperLib.Dynamics.pointingFrame_col_zero`, `PaperLib.Dynamics.pointingFrame_col_one`,
  `PaperLib.Dynamics.pointingFrame_col_two`,
  `PaperLib.Dynamics.pointingFrame_mem_specialOrthogonalGroup`,
  `PaperLib.Dynamics.dotProduct_pointingX_ref`, `PaperLib.Dynamics.dotProduct_pointingY_ref`,
  `PaperLib.Dynamics.dotProduct_pointingY_ref_neg`,
  `PaperLib.Dynamics.dotProduct_pointingY_ref_ne_zero`,
  `PaperLib.Dynamics.ref_eq_pointingFrame_expansion`, `PaperLib.Dynamics.pointingY_eq_perp_ref`.
- **Transverse angular velocity & convexity**:
  `PaperLib.Dynamics.dotProduct_transverseAngularVel_pointingZ`,
  `PaperLib.Dynamics.transverseAngularVel_cross_pointingZ`,
  `PaperLib.Dynamics.dotProduct_transverseAngularVel_self`,
  `PaperLib.Dynamics.dotProduct_transverseAngularVel_affine`,
  `PaperLib.Dynamics.hasDerivAt_transverseAngularVelNormSq_affine`,
  `PaperLib.Dynamics.hasDerivAt_transverseAngularVelNormSq_affine_snd`,
  `PaperLib.Dynamics.sndDeriv_transverseAngularVelNormSq_affine`,
  `PaperLib.Dynamics.transverseAngularVelNormSq_affine_sndDeriv_nonneg`,
  `PaperLib.Dynamics.transverseAngularVelNormSq_affine_sndDeriv_pos`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in Mathematics 60,
  Springer, 1989, `doi:10.1007/978-1-4757-2063-1`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

/-! ### 1. Euclidean norm and unit normalization on `Fin 3 → ℝ` -/

section EuclidNormAndUnitVec

private lemma dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero_iff {v : Fin 3 → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)] at hv
    ext i
    exact mul_self_eq_zero.mp (hv i (Finset.mem_univ i))
  · rintro rfl
    simp

private lemma dotProduct_self_pos_iff {v : Fin 3 → ℝ} : 0 < v ⬝ᵥ v ↔ v ≠ 0 :=
  ⟨fun h ↦ mt dotProduct_self_eq_zero_iff.mpr h.ne',
    fun h ↦ lt_of_le_of_ne (dotProduct_self_nonneg v)
      (Ne.symm (mt dotProduct_self_eq_zero_iff.mp h))⟩

private lemma cross_dot_cross_self (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  rw [cross_dot_cross, dotProduct_comm v u, sq]

/-- The Euclidean norm $\|v\| = \sqrt{v \cdot v}$ on $\mathbb{R}^3$ (`Fin 3 → ℝ`). -/
@[expose] noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Definitional unfolding of `PaperLib.Dynamics.euclidNorm`. -/
theorem euclidNorm_def (v : Fin 3 → ℝ) : euclidNorm v = Real.sqrt (v ⬝ᵥ v) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.euclidNorm`. -/
@[simp, grind =] theorem euclidNorm_apply (v : Fin 3 → ℝ) :
    euclidNorm v = Real.sqrt (v ⬝ᵥ v) := rfl

/-- The Euclidean norm `euclidNorm v` is always nonnegative. -/
theorem euclidNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ euclidNorm v := Real.sqrt_nonneg _

/-- The squared Euclidean norm equals the dot product `v ⬝ᵥ v`. -/
@[simp↓] theorem euclidNorm_sq (v : Fin 3 → ℝ) : euclidNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

/-- `euclidNorm v = 0` if and only if `v = 0`. -/
theorem euclidNorm_eq_zero_iff {v : Fin 3 → ℝ} : euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm_apply, Real.sqrt_eq_zero (dotProduct_self_nonneg v), dotProduct_self_eq_zero_iff]

/-- `0 < euclidNorm v` if and only if `v ≠ 0`. -/
theorem euclidNorm_pos_iff {v : Fin 3 → ℝ} : 0 < euclidNorm v ↔ v ≠ 0 := by
  rw [euclidNorm_apply, Real.sqrt_pos, dotProduct_self_pos_iff]

/-- Positive homogeneity of `PaperLib.Dynamics.euclidNorm`: $\|c v\| = |c|\,\|v\|$. -/
theorem euclidNorm_smul (c : ℝ) (v : Fin 3 → ℝ) : euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm_apply]

/-- Compatibility of `PaperLib.Dynamics.euclidNorm` with the $L^2$ norm on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidNorm_eq_norm_toLp (v : Fin 3 → ℝ) : euclidNorm v = ‖WithLp.toLp 2 v‖ := by
  have hsq : euclidNorm v ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [euclidNorm_sq, EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  exact (sq_eq_sq₀ (euclidNorm_nonneg v) (norm_nonneg _)).mp hsq

/-- Cauchy–Schwarz inequality on `Fin 3 → ℝ`: $(u \cdot v)^2 \le (u \cdot u)(v \cdot v)$. -/
theorem sq_dotProduct_le_dotProduct_self (u v : Fin 3 → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := dotProduct_self_nonneg (u ⨯₃ v)
  rw [cross_dot_cross_self] at h
  linarith

/-- Strict Cauchy–Schwarz inequality on `Fin 3 → ℝ` when $u \times v \neq 0$. -/
theorem sq_dotProduct_lt_of_cross_ne_zero {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) :
    (u ⬝ᵥ v) ^ 2 < (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hpos := dotProduct_self_pos_iff.mpr h
  rw [cross_dot_cross_self] at hpos
  linarith

/-- Unit vector normalization $\|v\|^{-1} v$ on `Fin 3 → ℝ` (totalized to `0` at `v = 0`). -/
@[expose] noncomputable def unitVec (v : Fin 3 → ℝ) : Fin 3 → ℝ := (euclidNorm v)⁻¹ • v

/-- Definitional unfolding of `PaperLib.Dynamics.unitVec`. -/
theorem unitVec_def (v : Fin 3 → ℝ) : unitVec v = (euclidNorm v)⁻¹ • v := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.unitVec`. -/
@[simp, grind =] theorem unitVec_apply (v : Fin 3 → ℝ) : unitVec v = (euclidNorm v)⁻¹ • v := rfl

/-- Every nonzero vector normalizes to unit dot-product square: `unitVec v ⬝ᵥ unitVec v = 1`. -/
theorem dotProduct_unitVec_self {v : Fin 3 → ℝ} (hv : v ≠ 0) : unitVec v ⬝ᵥ unitVec v = 1 := by
  rw [unitVec_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, ← sq, euclidNorm_sq, inv_mul_cancel₀ (dotProduct_self_pos_iff.mpr hv).ne']

/-- Every nonzero vector normalizes to unit Euclidean norm: `euclidNorm (unitVec v) = 1`. -/
theorem euclidNorm_unitVec {v : Fin 3 → ℝ} (hv : v ≠ 0) : euclidNorm (unitVec v) = 1 := by
  rw [euclidNorm_apply, dotProduct_unitVec_self hv, Real.sqrt_one]

/-- Polar decomposition identity: `euclidNorm v • unitVec v = v` for every `v : Fin 3 → ℝ`. -/
theorem euclidNorm_smul_unitVec (v : Fin 3 → ℝ) : euclidNorm v • unitVec v = v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [unitVec_apply, smul_smul, mul_inv_cancel₀ (euclidNorm_pos_iff.mpr hv).ne', one_smul]

end EuclidNormAndUnitVec

/-! ### 2. Three-axis pointing triad and `SO(3)` command frame -/

section PointingTriad

/-- The pointing boresight unit axis $\hat{z}(\rho) = \rho / \|\rho\|$. -/
@[expose] noncomputable def pointingZ (ρ : Fin 3 → ℝ) : Fin 3 → ℝ := unitVec ρ

/-- Definitional unfolding of `PaperLib.Dynamics.pointingZ`. -/
theorem pointingZ_def (ρ : Fin 3 → ℝ) : pointingZ ρ = unitVec ρ := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingZ`. -/
@[simp, grind =] theorem pointingZ_apply (ρ : Fin 3 → ℝ) : pointingZ ρ = unitVec ρ := rfl

/-- The transverse pointing unit axis $\hat{x}(\rho, k) = (\hat{z}(\rho) \times k) /
\|\hat{z}(\rho) \times k\|$. -/
@[expose] noncomputable def pointingX (ρ k : Fin 3 → ℝ) : Fin 3 → ℝ := unitVec (pointingZ ρ ⨯₃ k)

/-- Definitional unfolding of `PaperLib.Dynamics.pointingX`. -/
theorem pointingX_def (ρ k : Fin 3 → ℝ) : pointingX ρ k = unitVec (pointingZ ρ ⨯₃ k) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingX`. -/
@[simp, grind =] theorem pointingX_apply (ρ k : Fin 3 → ℝ) :
    pointingX ρ k = unitVec (pointingZ ρ ⨯₃ k) := rfl

/-- The binormal pointing unit axis $\hat{y}(\rho, k) = \hat{z}(\rho) \times \hat{x}(\rho, k)$. -/
@[expose] noncomputable def pointingY (ρ k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  pointingZ ρ ⨯₃ pointingX ρ k

/-- Definitional unfolding of `PaperLib.Dynamics.pointingY`. -/
theorem pointingY_def (ρ k : Fin 3 → ℝ) :
    pointingY ρ k = pointingZ ρ ⨯₃ pointingX ρ k := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingY`. -/
@[simp, grind =] theorem pointingY_apply (ρ k : Fin 3 → ℝ) :
    pointingY ρ k = pointingZ ρ ⨯₃ pointingX ρ k := rfl

/-- The $3 \times 3$ attitude command matrix with columns
$(\hat{x}(\rho, k), \hat{y}(\rho, k), \hat{x}(\rho, k) \times \hat{y}(\rho, k))$. -/
@[expose] noncomputable def pointingFrame (ρ k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (pointingX ρ k) (pointingY ρ k)

/-- Definitional unfolding of `PaperLib.Dynamics.pointingFrame`. -/
theorem pointingFrame_def (ρ k : Fin 3 → ℝ) :
    pointingFrame ρ k =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (pointingX ρ k) (pointingY ρ k) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingFrame`. -/
@[simp, grind =] theorem pointingFrame_apply (ρ k : Fin 3 → ℝ) :
    pointingFrame ρ k =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (pointingX ρ k) (pointingY ρ k) := rfl

/-- For $\rho \neq 0$, non-collinearity $\hat{z}(\rho) \times k \neq 0$ is equivalent to
$\rho \times k \neq 0$. -/
theorem pointingZ_cross_ne_zero_iff {ρ k : Fin 3 → ℝ} (hρ : ρ ≠ 0) :
    pointingZ ρ ⨯₃ k ≠ 0 ↔ ρ ⨯₃ k ≠ 0 := by
  rw [pointingZ_apply, unitVec_apply, LinearMap.map_smul₂]
  exact smul_ne_zero_iff.trans (and_iff_right (inv_ne_zero (euclidNorm_pos_iff.mpr hρ).ne'))

/-- Unit-norm property of the boresight axis: $\hat{z}(\rho) \cdot \hat{z}(\rho) = 1$ for
$\rho \neq 0$. -/
theorem pointingZ_dot_self {ρ : Fin 3 → ℝ} (hρ : ρ ≠ 0) : pointingZ ρ ⬝ᵥ pointingZ ρ = 1 := by
  rw [pointingZ_apply, dotProduct_unitVec_self hρ]

/-- Unit-norm property of the first transverse axis: $\hat{x}(\rho, k) \cdot \hat{x}(\rho, k) = 1$
whenever $\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingX_dot_self {ρ k : Fin 3 → ℝ} (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingX ρ k ⬝ᵥ pointingX ρ k = 1 := by
  rw [pointingX_apply, dotProduct_unitVec_self hk]

/-- Orthogonality of $\hat{z}(\rho)$ and $\hat{x}(\rho, k)$. -/
theorem pointingZ_dot_pointingX (ρ k : Fin 3 → ℝ) : pointingZ ρ ⬝ᵥ pointingX ρ k = 0 := by
  rw [pointingX_apply, unitVec_apply, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero]

/-- Unit-norm property of $\hat{y}(\rho, k)$ when $\rho \neq 0$ and
$\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingY_dot_self {ρ k : Fin 3 → ℝ} (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingY ρ k ⬝ᵥ pointingY ρ k = 1 := by
  rw [pointingY_apply, cross_dot_cross, pointingZ_dot_self hρ, pointingX_dot_self hk,
    dotProduct_comm (pointingX ρ k), pointingZ_dot_pointingX]
  ring

/-- Orthogonality of $\hat{z}(\rho)$ and $\hat{y}(\rho, k)$. -/
theorem pointingZ_dot_pointingY (ρ k : Fin 3 → ℝ) : pointingZ ρ ⬝ᵥ pointingY ρ k = 0 := by
  rw [pointingY_apply, dot_self_cross]

/-- Orthogonality of $\hat{x}(\rho, k)$ and $\hat{y}(\rho, k)$. -/
theorem pointingX_dot_pointingY (ρ k : Fin 3 → ℝ) : pointingX ρ k ⬝ᵥ pointingY ρ k = 0 := by
  rw [pointingY_apply, dot_cross_self]

/-- Right-handed closure $\hat{x}(\rho, k) \times \hat{y}(\rho, k) = \hat{z}(\rho)$ whenever
$\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingX_cross_pointingY {ρ k : Fin 3 → ℝ} (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingX ρ k ⨯₃ pointingY ρ k = pointingZ ρ := by
  rw [pointingY_apply, cross_cross_eq_smul_sub_smul', pointingX_dot_self hk, one_smul,
    pointingZ_dot_pointingX, zero_smul, sub_zero]

/-- Right-handed closure $\hat{y}(\rho, k) \times \hat{z}(\rho) = \hat{x}(\rho, k)$ whenever
$\rho \neq 0$. -/
theorem pointingY_cross_pointingZ {ρ k : Fin 3 → ℝ} (hρ : ρ ≠ 0) :
    pointingY ρ k ⨯₃ pointingZ ρ = pointingX ρ k := by
  rw [pointingY_apply, cross_cross_eq_smul_sub_smul, pointingZ_dot_self hρ, one_smul,
    dotProduct_comm (pointingX ρ k), pointingZ_dot_pointingX, zero_smul, sub_zero]

/-- The first column of `pointingFrame ρ k` is `pointingX ρ k`. -/
theorem pointingFrame_col_zero (ρ k : Fin 3 → ℝ) :
    (pointingFrame ρ k).col 0 = pointingX ρ k := by
  rw [pointingFrame_apply, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero]

/-- The second column of `pointingFrame ρ k` is `pointingY ρ k`. -/
theorem pointingFrame_col_one (ρ k : Fin 3 → ℝ) :
    (pointingFrame ρ k).col 1 = pointingY ρ k := by
  rw [pointingFrame_apply, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one]

/-- The third column of `pointingFrame ρ k` is `pointingZ ρ` whenever
$\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingFrame_col_two {ρ k : Fin 3 → ℝ} (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    (pointingFrame ρ k).col 2 = pointingZ ρ := by
  rw [pointingFrame_apply, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two,
    pointingX_cross_pointingY hk]

/-- For $\rho \neq 0$ and $\hat{z}(\rho) \times k \neq 0$, `pointingFrame ρ k` belongs to
$\mathrm{SO}(3)$. -/
theorem pointingFrame_mem_specialOrthogonalGroup {ρ k : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingFrame ρ k ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [pointingFrame_apply, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
  exact ⟨pointingX_dot_self hk, pointingY_dot_self hρ hk, pointingX_dot_pointingY ρ k⟩

/-- The reference vector $k$ is orthogonal to $\hat{x}(\rho, k)$. -/
theorem dotProduct_pointingX_ref (ρ k : Fin 3 → ℝ) : k ⬝ᵥ pointingX ρ k = 0 := by
  rw [pointingX_apply, unitVec_apply, dotProduct_smul, smul_eq_mul, dot_cross_self, mul_zero]

/-- Projection of the reference vector $k$ onto $\hat{y}(\rho, k)$:
$k \cdot \hat{y}(\rho, k) = -\|\hat{z}(\rho) \times k\|$. -/
theorem dotProduct_pointingY_ref (ρ k : Fin 3 → ℝ) :
    k ⬝ᵥ pointingY ρ k = -euclidNorm (pointingZ ρ ⨯₃ k) := by
  set w := pointingZ ρ ⨯₃ k
  have htriple : k ⬝ᵥ (pointingZ ρ ⨯₃ unitVec w) = -(unitVec w ⬝ᵥ w) := by
    rw [triple_product_permutation, triple_product_permutation, ← cross_anticomm, dotProduct_neg]
  rw [pointingY_apply, pointingX_apply, htriple, unitVec_apply, smul_dotProduct, smul_eq_mul]
  by_cases hw : euclidNorm w = 0
  · rw [hw, inv_zero, zero_mul, neg_zero]
  · have hmul : (euclidNorm w)⁻¹ * (w ⬝ᵥ w) = euclidNorm w := by
      rw [← euclidNorm_sq w, sq, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    rw [hmul]

/-- Strict negativity $k \cdot \hat{y}(\rho, k) < 0$ whenever $\hat{z}(\rho) \times k \neq 0$. -/
theorem dotProduct_pointingY_ref_neg {ρ k : Fin 3 → ℝ} (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    k ⬝ᵥ pointingY ρ k < 0 := by
  rw [dotProduct_pointingY_ref, neg_lt_zero]
  exact euclidNorm_pos_iff.mpr hk

/-- Nonvanishing $k \cdot \hat{y}(\rho, k) \neq 0$ whenever $\hat{z}(\rho) \times k \neq 0$. -/
theorem dotProduct_pointingY_ref_ne_zero {ρ k : Fin 3 → ℝ} (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    k ⬝ᵥ pointingY ρ k ≠ 0 :=
  (dotProduct_pointingY_ref_neg hk).ne

/-- Orthogonal projection formula for $\hat{y}(\rho, k)$ in terms of $\hat{z}(\rho)$ and $k$:
$\hat{y}(\rho, k) =
\|\hat{z}(\rho) \times k\|^{-1}\bigl((\hat{z}(\rho) \cdot k)\hat{z}(\rho) - k\bigr)$. -/
theorem pointingY_eq_perp_ref (ρ k : Fin 3 → ℝ) :
    pointingY ρ k =
      (euclidNorm (pointingZ ρ ⨯₃ k))⁻¹ • ((pointingZ ρ ⬝ᵥ k) • pointingZ ρ - k) := by
  rw [pointingY_apply, pointingX_apply, unitVec_apply, map_smul, cross_cross_eq_smul_sub_smul']
  by_cases hρ : ρ = 0
  · subst hρ
    simp
  · rw [pointingZ_dot_self hρ, one_smul]

/-- Expansion of the reference vector $k$ in the $(\hat{y}(\rho, k), \hat{z}(\rho))$ plane for
$\rho \neq 0$:
$k = (k \cdot \hat{y}(\rho, k))\,\hat{y}(\rho, k) + (k \cdot \hat{z}(\rho))\,\hat{z}(\rho)$. -/
theorem ref_eq_pointingFrame_expansion {ρ k : Fin 3 → ℝ} (hρ : ρ ≠ 0) :
    k = (k ⬝ᵥ pointingY ρ k) • pointingY ρ k + (k ⬝ᵥ pointingZ ρ) • pointingZ ρ := by
  rw [dotProduct_pointingY_ref, pointingY_eq_perp_ref]
  by_cases hk : pointingZ ρ ⨯₃ k = 0
  · have hzero : pointingZ ρ ⨯₃ (pointingZ ρ ⨯₃ k) = 0 := by rw [hk, map_zero]
    rw [cross_cross_eq_smul_sub_smul', pointingZ_dot_self hρ, one_smul, sub_eq_zero] at hzero
    rw [hk, euclidNorm_eq_zero_iff.mpr rfl, neg_zero, zero_smul, zero_add,
      dotProduct_comm k (pointingZ ρ), hzero]
  · have hnorm : euclidNorm (pointingZ ρ ⨯₃ k) ≠ 0 := (euclidNorm_pos_iff.mpr hk).ne'
    rw [neg_smul, smul_smul, mul_inv_cancel₀ hnorm, one_smul, neg_sub,
      dotProduct_comm k (pointingZ ρ), sub_add_cancel]

end PointingTriad

/-! ### 3. Transverse angular velocity and quadratic control convexity -/

section TransverseAngularVelocity

/-- The transverse (minimal-rotation) angular velocity vector
$\omega_{\perp}(\rho, \rho') = (\rho \cdot \rho)^{-1}(\rho \times \rho')$. -/
@[expose] noncomputable def transverseAngularVel (ρ ρ' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (ρ ⬝ᵥ ρ)⁻¹ • (ρ ⨯₃ ρ')

/-- Definitional unfolding of `PaperLib.Dynamics.transverseAngularVel`. -/
theorem transverseAngularVel_def (ρ ρ' : Fin 3 → ℝ) :
    transverseAngularVel ρ ρ' = (ρ ⬝ᵥ ρ)⁻¹ • (ρ ⨯₃ ρ') := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.transverseAngularVel`. -/
@[simp, grind =] theorem transverseAngularVel_apply (ρ ρ' : Fin 3 → ℝ) :
    transverseAngularVel ρ ρ' = (ρ ⬝ᵥ ρ)⁻¹ • (ρ ⨯₃ ρ') := rfl

/-- The transverse angular velocity $\omega_{\perp}(\rho, \rho')$ has zero boresight component:
$\omega_{\perp}(\rho, \rho') \cdot \hat{z}(\rho) = 0$. -/
theorem dotProduct_transverseAngularVel_pointingZ (ρ ρ' : Fin 3 → ℝ) :
    transverseAngularVel ρ ρ' ⬝ᵥ pointingZ ρ = 0 := by
  rw [transverseAngularVel_apply, pointingZ_apply, unitVec_apply, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm (ρ ⨯₃ ρ') ρ, dot_self_cross, mul_zero, mul_zero]

/-- Boresight transport identity:
$\omega_{\perp}(\rho, \rho') \times \hat{z}(\rho) =
\|\rho\|^{-1}\bigl(\rho' - (\hat{z}(\rho) \cdot \rho')\hat{z}(\rho)\bigr)$. -/
theorem transverseAngularVel_cross_pointingZ (ρ ρ' : Fin 3 → ℝ) :
    transverseAngularVel ρ ρ' ⨯₃ pointingZ ρ =
      (euclidNorm ρ)⁻¹ • (ρ' - (pointingZ ρ ⬝ᵥ ρ') • pointingZ ρ) := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp
  · have hn : euclidNorm ρ ≠ 0 := (euclidNorm_pos_iff.mpr hρ).ne'
    rw [transverseAngularVel_apply, pointingZ_apply, unitVec_apply, LinearMap.map_smul₂, map_smul,
      smul_smul, cross_cross_eq_smul_sub_smul, smul_sub, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_dotProduct, smul_eq_mul, smul_smul]
    congr 1
    · congr 1
      rw [← euclidNorm_sq]
      field_simp
    · congr 1
      rw [← euclidNorm_sq, dotProduct_comm ρ' ρ]
      field_simp

/-- Squared Euclidean norm of `transverseAngularVel ρ ρ'` for $\rho \neq 0$:
$\|\omega_{\perp}(\rho, \rho')\|^2 = \bigl(\|\rho'\|^2 - (\hat{z}(\rho) \cdot \rho')^2\bigr) /
(\rho \cdot \rho)$. -/
theorem dotProduct_transverseAngularVel_self {ρ ρ' : Fin 3 → ℝ} (hρ : ρ ≠ 0) :
    transverseAngularVel ρ ρ' ⬝ᵥ transverseAngularVel ρ ρ' =
      (ρ' ⬝ᵥ ρ' - (pointingZ ρ ⬝ᵥ ρ') ^ 2) / (ρ ⬝ᵥ ρ) := by
  have hn : euclidNorm ρ ≠ 0 := (euclidNorm_pos_iff.mpr hρ).ne'
  rw [transverseAngularVel_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    cross_dot_cross_self, pointingZ_apply, unitVec_apply, smul_dotProduct, smul_eq_mul,
    ← euclidNorm_sq]
  field_simp

private lemma dotProduct_affine_expand (ρ ν w₀ : Fin 3 → ℝ) (u : ℝ) :
    (u • ν + w₀) ⬝ᵥ (u • ν + w₀) - (pointingZ ρ ⬝ᵥ (u • ν + w₀)) ^ 2 =
      (ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) * u ^ 2 +
        2 * (ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀)) * u +
        (w₀ ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ w₀) ^ 2) := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm w₀ ν, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Quadratic expansion of $\|\omega_{\perp}(\rho, u\nu + w_0)\|^2$ as a function of the scalar
control $u \in \mathbb{R}$ for $\rho \neq 0$. -/
theorem dotProduct_transverseAngularVel_affine (ρ ν w₀ : Fin 3 → ℝ) (hρ : ρ ≠ 0) (u : ℝ) :
    transverseAngularVel ρ (u • ν + w₀) ⬝ᵥ transverseAngularVel ρ (u • ν + w₀) =
      ((ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) * u ^ 2 +
        2 * (ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀)) * u +
        (w₀ ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ w₀) ^ 2)) / (ρ ⬝ᵥ ρ) := by
  rw [dotProduct_transverseAngularVel_self hρ, dotProduct_affine_expand]

/-- First derivative with respect to $u$ of $u \mapsto \|\omega_{\perp}(\rho, u\nu + w_0)\|^2$
for $\rho \neq 0$. -/
theorem hasDerivAt_transverseAngularVelNormSq_affine
    (ρ ν w₀ : Fin 3 → ℝ) (hρ : ρ ≠ 0) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ transverseAngularVel ρ (s • ν + w₀) ⬝ᵥ
        transverseAngularVel ρ (s • ν + w₀))
      (2 * ((ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) * u +
        (ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀))) / (ρ ⬝ᵥ ρ))
      u := by
  let a : ℝ := ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2
  let b : ℝ := ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀)
  let c : ℝ := w₀ ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ w₀) ^ 2
  have hpoly : HasDerivAt (fun s : ℝ ↦ (a * s ^ 2 + 2 * b * s + c) / (ρ ⬝ᵥ ρ))
      ((a * (2 * u ^ 1) + 2 * b * 1 + 0) / (ρ ⬝ᵥ ρ)) u :=
    ((((hasDerivAt_pow 2 u).const_mul a).add ((hasDerivAt_id u).const_mul (2 * b))).add
      (hasDerivAt_const u c)).div_const (ρ ⬝ᵥ ρ)
  refine (hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    dotProduct_transverseAngularVel_affine ρ ν w₀ hρ s)).congr_deriv ?_
  dsimp only [a, b]
  ring

/-- Second derivative `HasDerivAt` with respect to $u$ of
$u \mapsto \|\omega_{\perp}(\rho, u\nu + w_0)\|^2$, equal to
$2\bigl(\|\nu\|^2 - (\hat{z}(\rho) \cdot \nu)^2\bigr) / (\rho \cdot \rho)$. -/
theorem hasDerivAt_transverseAngularVelNormSq_affine_snd
    (ρ ν w₀ : Fin 3 → ℝ) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 2 * ((ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) * s +
        (ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀))) / (ρ ⬝ᵥ ρ))
      (2 * (ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) / (ρ ⬝ᵥ ρ))
      u := by
  let a : ℝ := ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2
  let b : ℝ := ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀)
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (a * s + b) / (ρ ⬝ᵥ ρ))
      (2 * (a * 1 + 0) / (ρ ⬝ᵥ ρ)) u :=
    ((((hasDerivAt_id u).const_mul a).add (hasDerivAt_const u b)).const_mul 2).div_const
      (ρ ⬝ᵥ ρ)
  refine hlin.congr_deriv ?_
  dsimp only [a]
  ring

/-- Iterated `deriv` form of the second derivative of
$u \mapsto \|\omega_{\perp}(\rho, u\nu + w_0)\|^2$ for $\rho \neq 0$. -/
theorem sndDeriv_transverseAngularVelNormSq_affine
    (ρ ν w₀ : Fin 3 → ℝ) (hρ : ρ ≠ 0) (u : ℝ) :
    deriv (deriv (fun s : ℝ ↦ transverseAngularVel ρ (s • ν + w₀) ⬝ᵥ
      transverseAngularVel ρ (s • ν + w₀))) u =
      2 * (ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) / (ρ ⬝ᵥ ρ) := by
  have h1 : deriv (fun s : ℝ ↦ transverseAngularVel ρ (s • ν + w₀) ⬝ᵥ
      transverseAngularVel ρ (s • ν + w₀)) =
      fun s : ℝ ↦ 2 * ((ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) * s +
        (ν ⬝ᵥ w₀ - (pointingZ ρ ⬝ᵥ ν) * (pointingZ ρ ⬝ᵥ w₀))) / (ρ ⬝ᵥ ρ) :=
    funext fun s ↦ (hasDerivAt_transverseAngularVelNormSq_affine ρ ν w₀ hρ s).deriv
  rw [h1]
  exact (hasDerivAt_transverseAngularVelNormSq_affine_snd ρ ν w₀ u).deriv

/-- Nonnegativity of the quadratic curvature coefficient
$2\bigl(\|\nu\|^2 - (\hat{z}(\rho) \cdot \nu)^2\bigr) / (\rho \cdot \rho) \ge 0$. -/
theorem transverseAngularVelNormSq_affine_sndDeriv_nonneg (ρ ν : Fin 3 → ℝ) :
    0 ≤ 2 * (ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) / (ρ ⬝ᵥ ρ) := by
  have hnum : 0 ≤ ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2 := by
    by_cases hρ : ρ = 0
    · subst hρ
      simp [dotProduct_self_nonneg]
    · have hcs := sq_dotProduct_le_dotProduct_self (pointingZ ρ) ν
      rw [pointingZ_dot_self hρ, one_mul] at hcs
      linarith
  exact div_nonneg (mul_nonneg (by norm_num) hnum) (dotProduct_self_nonneg ρ)

/-- Strict positivity of the quadratic curvature coefficient
$2\bigl(\|\nu\|^2 - (\hat{z}(\rho) \cdot \nu)^2\bigr) / (\rho \cdot \rho) > 0$ whenever
$\rho \times \nu \neq 0$, establishing strict convexity in $u$. -/
theorem transverseAngularVelNormSq_affine_sndDeriv_pos {ρ ν : Fin 3 → ℝ} (h : ρ ⨯₃ ν ≠ 0) :
    0 < 2 * (ν ⬝ᵥ ν - (pointingZ ρ ⬝ᵥ ν) ^ 2) / (ρ ⬝ᵥ ρ) := by
  have hρ : ρ ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero, LinearMap.zero_apply])
  have hzk : pointingZ ρ ⨯₃ ν ≠ 0 := (pointingZ_cross_ne_zero_iff hρ).mpr h
  have hcs := sq_dotProduct_lt_of_cross_ne_zero hzk
  rw [pointingZ_dot_self hρ, one_mul] at hcs
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hcs)) (dotProduct_self_pos_iff.mpr hρ)

end TransverseAngularVelocity

/-! ### 4. Positive and negative witnesses -/

section Witnesses

/-- Positive non-degeneracy witness: $\rho = (1, 2, 2)$ and $k = (1, 0, 0)$ yield a valid
pointing triad with `pointingFrame ρ k ∈ SO(3)`. -/
private theorem pointingFrame_witness_mem_so3 :
    ∃ ρ k : Fin 3 → ℝ, ρ ≠ 0 ∧ pointingZ ρ ⨯₃ k ≠ 0 ∧
      pointingFrame ρ k ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let ρ : Fin 3 → ℝ := ![1, 2, 2]
  let k : Fin 3 → ℝ := ![1, 0, 0]
  have hρ : ρ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [ρ] at h0
  have hcross : ρ ⨯₃ k ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [ρ, k] at h1
  have hk : pointingZ ρ ⨯₃ k ≠ 0 := (pointingZ_cross_ne_zero_iff hρ).mpr hcross
  exact ⟨ρ, k, hρ, hk, pointingFrame_mem_specialOrthogonalGroup hρ hk⟩

/-- Collinear singularity witness: for nonzero anti-parallel vectors $\rho = (1, 2, 2)$ and
$k = (-2, -4, -4)$, the cross product $\hat{z}(\rho) \times k$ vanishes. -/
private theorem pointingZ_cross_eq_zero_witness :
    ∃ ρ k : Fin 3 → ℝ, ρ ≠ 0 ∧ k ≠ 0 ∧ pointingZ ρ ⨯₃ k = 0 := by
  let ρ : Fin 3 → ℝ := ![1, 2, 2]
  let k : Fin 3 → ℝ := ![-2, -4, -4]
  have hρ : ρ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [ρ] at h0
  have hk : k ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [k] at h0
  have hcross : ρ ⨯₃ k = 0 := by
    ext i
    fin_cases i <;> simp [ρ, k] <;> ring
  have hzk : pointingZ ρ ⨯₃ k = 0 := by
    rw [pointingZ_apply, unitVec_apply, LinearMap.map_smul₂, hcross, smul_zero]
  exact ⟨ρ, k, hρ, hk, hzk⟩

end Witnesses

end PaperLib.Dynamics
