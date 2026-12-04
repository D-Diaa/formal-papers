module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Modified Equinoctial Orbital Elements and Gauss Variational Equations

This module formalizes the nonsingular Modified Equinoctial Orbital Elements (MEE)
$x = (p, f, g, h, k, L)^T \in \mathbb{R}^6$ (Walker–Ireland–Owens 1985; Walker 1986;
Junkins–Taheri 2019) on the canonical Euclidean carriers `EuclideanSpace ℝ (Fin 6)` and
`EuclideanSpace ℝ (Fin 3)`, together with the equinoctial and local-vertical local-horizontal
(LVLH / RTN) orthonormal frames, Cartesian orbital invariants, Gauss variational equations,
exact kinematic equivalence with the perturbed Newtonian two-body problem, smoothness on the
physical domain, full column rank of the control input matrix, and concrete orbit and sharpness
witnesses:

1. **Auxiliary scalar maps**: the dimensionless radial denominator `Dynamics.meeW`
   ($w = 1 + f \cos L + g \sin L$), the stereographic factor `Dynamics.meeSSq`
   ($s^2 = 1 + h^2 + k^2 \ge 1$), and the orbital radius `Dynamics.meeRadius` ($r = p / w$).
2. **Equinoctial and LVLH orthonormal frames**: the right-handed orthonormal equinoctial triad
   `Dynamics.meeFrameF`, `Dynamics.meeFrameG`, `Dynamics.meeFrameH`, the rotated LVLH (RTN)
   triad `Dynamics.meeRadialDir`, `Dynamics.meeTransverseDir`, `Dynamics.meeNormalDir`, and
   the linear isometry `Dynamics.meeLVLHToInertial` mapping LVLH accelerations to inertial
   coordinates.
3. **MEE-to-Cartesian map and two-body invariants**: position `Dynamics.meePos`, velocity
   `Dynamics.meeVel`, its LVLH decomposition `Dynamics.meeVel_eq_lvlh`, and exact algebraic
   verifications of radial distance `Dynamics.norm_meePos`, radial velocity inner product
   `Dynamics.inner_meePos_meeVel`, specific angular momentum `Dynamics.cross_meePos_meeVel`,
   vis-viva specific orbital energy `Dynamics.vis_viva_mee`, and the Laplace–Runge–Lenz
   eccentricity vector `Dynamics.eccentricity_vec_mee`.
4. **Gauss variational equations and full column rank**: drift `Dynamics.meeDrift`, control input
   matrix `Dynamics.meeControlMatrix`, control application `Dynamics.meeControlApply`, total
   vector field `Dynamics.meeDynamics`, full column rank $3$ on $\mu > 0$, $p > 0$, $w \neq 0$
   (`Dynamics.meeControlMatrix_mulVec_injective`, `Dynamics.rank_meeControlMatrix`), and
   rank-$0$ degeneracy at $p = 0$.
5. **Exact Newtonian two-body kinematic equivalence**: Darboux frame derivative laws for the
   LVLH triad (`Dynamics.hasDerivAt_meeRadialDir_of_meeDynamics`,
   `Dynamics.hasDerivAt_meeTransverseDir_of_meeDynamics`,
   `Dynamics.hasDerivAt_meeNormalDir_of_meeDynamics`) and exact equivalence with the perturbed
   Newtonian equations of motion (`Dynamics.hasDerivAt_meePos_of_meeDynamics`,
   `Dynamics.hasDerivAt_meeVel_of_meeDynamics`).
6. **Smoothness and circular equatorial orbit witness**: $C^\infty$ regularity of the drift and
   control matrix on $\{x : x_0 > 0 \wedge w(x) > 0\}$ (`Dynamics.contDiffOn_meeDrift`,
   `Dynamics.contDiffOn_meeControlMatrix_entry`), and an explicit circular equatorial orbit
   `Dynamics.meeCircularOrbit` demonstrating nonsingularity at $e = 0$ and $i = 0$.

## Main declarations

- `Dynamics.meeW`, `Dynamics.meeSSq`, `Dynamics.meeRadius`, `Dynamics.one_le_meeSSq`,
  `Dynamics.meeSSq_pos`, `Dynamics.meeRadius_pos`.
- `Dynamics.meeFrameF`, `Dynamics.meeFrameG`, `Dynamics.meeFrameH`, `Dynamics.meeRadialDir`,
  `Dynamics.meeTransverseDir`, `Dynamics.meeNormalDir`, `Dynamics.meeLVLHToInertial`,
  `Dynamics.inner_meeLVLHToInertial`, `Dynamics.norm_meeLVLHToInertial`.
- `Dynamics.meePos`, `Dynamics.meeVel`, `Dynamics.meeVel_eq_lvlh`, `Dynamics.norm_meePos`,
  `Dynamics.inner_meePos_meeVel`, `Dynamics.cross_meePos_meeVel`,
  `Dynamics.norm_cross_meePos_meeVel`, `Dynamics.vis_viva_mee`,
  `Dynamics.eccentricity_vec_mee`, `Dynamics.norm_eccentricity_vec_mee`.
- `Dynamics.meeDrift`, `Dynamics.meeControlMatrix`, `Dynamics.meeControlApply`,
  `Dynamics.meeDynamics`, `Dynamics.meeControlMatrix_mulVec_injective`,
  `Dynamics.ker_meeControlMatrix_mulVecLin`, `Dynamics.rank_meeControlMatrix`.
- `Dynamics.hasDerivAt_meeRadialDir_of_meeDynamics`,
  `Dynamics.hasDerivAt_meeTransverseDir_of_meeDynamics`,
  `Dynamics.hasDerivAt_meeNormalDir_of_meeDynamics`,
  `Dynamics.hasDerivAt_meePos_of_meeDynamics`,
  `Dynamics.hasDerivAt_meeVel_of_meeDynamics`.
- `Dynamics.contDiffOn_meeDrift`, `Dynamics.contDiffOn_meeControlMatrix_entry`.
- `Dynamics.meeCircularOrbit`, `Dynamics.hasDerivAt_meeCircularOrbit`,
  `Dynamics.meePos_meeCircularOrbit`, `Dynamics.meeVel_meeCircularOrbit`,
  `Dynamics.witness_meeCircularOrbit_newtonian`,
  `Dynamics.meeControlMatrix_eq_zero_of_p_eq_zero`,
  `Dynamics.rank_meeControlMatrix_eq_zero_of_p_eq_zero`,
  `Dynamics.not_injective_meeControlMatrix_of_p_eq_zero`.
-/

@[expose] public section

namespace Dynamics

open Matrix

/-! ### Auxiliary scalar maps -/

section AuxScalars

/-- Auxiliary radial denominator $w(x) = 1 + f \cos L + g \sin L$ for Modified Equinoctial
Orbital Elements $x = (p, f, g, h, k, L)^T$. -/
noncomputable def meeW (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)

/-- Definitional characterization of `Dynamics.meeW`. -/
theorem meeW_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeW x = 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) := rfl

@[simp, grind =]
lemma meeW_toLp (p f g h k L : ℝ) :
    meeW (WithLp.toLp 2 ![p, f, g, h, k, L]) = 1 + f * Real.cos L + g * Real.sin L := by
  simp [meeW_def]

/-- Stereographic inclination factor $s^2(x) = 1 + h^2 + k^2$ for Modified Equinoctial Orbital
Elements $x = (p, f, g, h, k, L)^T$. -/
def meeSSq (x : EuclideanSpace ℝ (Fin 6)) : ℝ := 1 + x 3 ^ 2 + x 4 ^ 2

/-- Definitional characterization of `Dynamics.meeSSq`. -/
theorem meeSSq_def (x : EuclideanSpace ℝ (Fin 6)) : meeSSq x = 1 + x 3 ^ 2 + x 4 ^ 2 := rfl

@[simp, grind =]
lemma meeSSq_toLp (p f g h k L : ℝ) :
    meeSSq (WithLp.toLp 2 ![p, f, g, h, k, L]) = 1 + h ^ 2 + k ^ 2 := by
  simp [meeSSq_def]

/-- The stereographic factor `Dynamics.meeSSq` is always at least $1$. -/
theorem one_le_meeSSq (x : EuclideanSpace ℝ (Fin 6)) : 1 ≤ meeSSq x := by
  rw [meeSSq_def]; nlinarith [sq_nonneg (x 3), sq_nonneg (x 4)]

/-- The stereographic factor `Dynamics.meeSSq` is strictly positive for every state. -/
theorem meeSSq_pos (x : EuclideanSpace ℝ (Fin 6)) : 0 < meeSSq x := by
  linarith [one_le_meeSSq x]

lemma meeSSq_ne_zero (x : EuclideanSpace ℝ (Fin 6)) : meeSSq x ≠ 0 := (meeSSq_pos x).ne'

/-- Orbital radius $r(x) = p / w(x)$ in Modified Equinoctial Orbital Elements. -/
noncomputable def meeRadius (x : EuclideanSpace ℝ (Fin 6)) : ℝ := x 0 / meeW x

/-- Definitional characterization of `Dynamics.meeRadius`. -/
theorem meeRadius_def (x : EuclideanSpace ℝ (Fin 6)) : meeRadius x = x 0 / meeW x := rfl

@[simp, grind =]
lemma meeRadius_toLp (p f g h k L : ℝ) :
    meeRadius (WithLp.toLp 2 ![p, f, g, h, k, L]) = p / (1 + f * Real.cos L + g * Real.sin L) := by
  simp [meeRadius_def]

/-- The orbital radius `Dynamics.meeRadius` is strictly positive whenever $p > 0$ and
$w(x) > 0$. -/
theorem meeRadius_pos {x : EuclideanSpace ℝ (Fin 6)} (hp : 0 < x 0) (hw : 0 < meeW x) :
    0 < meeRadius x := div_pos hp hw

end AuxScalars

/-! ### Equinoctial and LVLH (RTN) orthonormal frames -/

section OrthonormalFrames

private lemma inner_eq_sum_three (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_eq_one_of_inner_self_eq_one {u : EuclideanSpace ℝ (Fin 3)}
    (h : inner ℝ u u = 1) : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by rwa [← real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u]

private lemma cross_of_orthonormal {u v w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (hcross : crossProduct u.ofLp v.ofLp = w.ofLp) :
    crossProduct v.ofLp w.ofLp = u.ofLp ∧ crossProduct w.ofLp u.ofLp = v.ofLp := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [inner_eq_sum_three] at h1; linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h1 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [inner_eq_sum_three] at h1; linarith
  have huv' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by rwa [← inner_eq_sum_three]
  have hw0 : w 0 = u 1 * v 2 - u 2 * v 1 := by simpa [cross_apply] using (congr_fun hcross 0).symm
  have hw1 : w 1 = u 2 * v 0 - u 0 * v 2 := by simpa [cross_apply] using (congr_fun hcross 1).symm
  have hw2 : w 2 = u 0 * v 1 - u 1 * v 0 := by simpa [cross_apply] using (congr_fun hcross 2).symm
  constructor <;> funext i <;> rw [cross_apply] <;> fin_cases i
  · change v 1 * w 2 - v 2 * w 1 = u 0; rw [hw1, hw2]; linear_combination u 0 * hv2 - v 0 * huv'
  · change v 2 * w 0 - v 0 * w 2 = u 1; rw [hw0, hw2]; linear_combination u 1 * hv2 - v 1 * huv'
  · change v 0 * w 1 - v 1 * w 0 = u 2; rw [hw0, hw1]; linear_combination u 2 * hv2 - v 2 * huv'
  · change w 1 * u 2 - w 2 * u 1 = v 0; rw [hw1, hw2]; linear_combination v 0 * hu2 - u 0 * huv'
  · change w 2 * u 0 - w 0 * u 2 = v 1; rw [hw0, hw2]; linear_combination v 1 * hu2 - u 1 * huv'
  · change w 0 * u 1 - w 1 * u 0 = v 2; rw [hw0, hw1]; linear_combination v 2 * hu2 - u 2 * huv'

/-- First equinoctial unit basis vector $\hat{f}(x) \in \mathbb{R}^3$. -/
noncomputable def meeFrameF (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(1 + x 3 ^ 2 - x 4 ^ 2) / meeSSq x,
      (2 * x 3 * x 4) / meeSSq x,
      -(2 * x 4) / meeSSq x]

/-- Definitional characterization of `Dynamics.meeFrameF`. -/
theorem meeFrameF_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameF x = WithLp.toLp 2
      ![(1 + x 3 ^ 2 - x 4 ^ 2) / meeSSq x,
        (2 * x 3 * x 4) / meeSSq x,
        -(2 * x 4) / meeSSq x] := rfl

@[simp, grind =]
lemma meeFrameF_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    meeFrameF x i =
      ![(1 + x 3 ^ 2 - x 4 ^ 2) / meeSSq x,
        (2 * x 3 * x 4) / meeSSq x,
        -(2 * x 4) / meeSSq x] i := rfl

private lemma meeFrameF_zero (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameF x 0 = (1 + x 3 ^ 2 - x 4 ^ 2) / meeSSq x := rfl

private lemma meeFrameF_one (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameF x 1 = (2 * x 3 * x 4) / meeSSq x := rfl

private lemma meeFrameF_two (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameF x 2 = -(2 * x 4) / meeSSq x := rfl

/-- Second equinoctial unit basis vector $\hat{g}(x) \in \mathbb{R}^3$. -/
noncomputable def meeFrameG (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(2 * x 3 * x 4) / meeSSq x,
      (1 - x 3 ^ 2 + x 4 ^ 2) / meeSSq x,
      (2 * x 3) / meeSSq x]

/-- Definitional characterization of `Dynamics.meeFrameG`. -/
theorem meeFrameG_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameG x = WithLp.toLp 2
      ![(2 * x 3 * x 4) / meeSSq x,
        (1 - x 3 ^ 2 + x 4 ^ 2) / meeSSq x,
        (2 * x 3) / meeSSq x] := rfl

@[simp, grind =]
lemma meeFrameG_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    meeFrameG x i =
      ![(2 * x 3 * x 4) / meeSSq x,
        (1 - x 3 ^ 2 + x 4 ^ 2) / meeSSq x,
        (2 * x 3) / meeSSq x] i := rfl

private lemma meeFrameG_zero (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameG x 0 = (2 * x 3 * x 4) / meeSSq x := rfl

private lemma meeFrameG_one (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameG x 1 = (1 - x 3 ^ 2 + x 4 ^ 2) / meeSSq x := rfl

private lemma meeFrameG_two (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameG x 2 = (2 * x 3) / meeSSq x := rfl

/-- Third equinoctial unit basis vector (orbit normal) $\hat{h}(x) \in \mathbb{R}^3$. -/
noncomputable def meeFrameH (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(2 * x 4) / meeSSq x,
      -(2 * x 3) / meeSSq x,
      (1 - x 3 ^ 2 - x 4 ^ 2) / meeSSq x]

/-- Definitional characterization of `Dynamics.meeFrameH`. -/
theorem meeFrameH_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameH x = WithLp.toLp 2
      ![(2 * x 4) / meeSSq x,
        -(2 * x 3) / meeSSq x,
        (1 - x 3 ^ 2 - x 4 ^ 2) / meeSSq x] := rfl

@[simp, grind =]
lemma meeFrameH_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 3) :
    meeFrameH x i =
      ![(2 * x 4) / meeSSq x,
        -(2 * x 3) / meeSSq x,
        (1 - x 3 ^ 2 - x 4 ^ 2) / meeSSq x] i := rfl

private lemma meeFrameH_zero (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameH x 0 = (2 * x 4) / meeSSq x := rfl

private lemma meeFrameH_one (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameH x 1 = -(2 * x 3) / meeSSq x := rfl

private lemma meeFrameH_two (x : EuclideanSpace ℝ (Fin 6)) :
    meeFrameH x 2 = (1 - x 3 ^ 2 - x 4 ^ 2) / meeSSq x := rfl

/-- The first equinoctial basis vector `Dynamics.meeFrameF` has unit Euclidean norm. -/
@[simp]
theorem norm_meeFrameF (x : EuclideanSpace ℝ (Fin 6)) : ‖meeFrameF x‖ = 1 := by
  apply norm_eq_one_of_inner_self_eq_one
  rw [inner_eq_sum_three, meeFrameF_zero, meeFrameF_one, meeFrameF_two]
  have hs := meeSSq_ne_zero x; field_simp [hs]; rw [meeSSq_def]; ring

/-- The second equinoctial basis vector `Dynamics.meeFrameG` has unit Euclidean norm. -/
@[simp]
theorem norm_meeFrameG (x : EuclideanSpace ℝ (Fin 6)) : ‖meeFrameG x‖ = 1 := by
  apply norm_eq_one_of_inner_self_eq_one
  rw [inner_eq_sum_three, meeFrameG_zero, meeFrameG_one, meeFrameG_two]
  have hs := meeSSq_ne_zero x; field_simp [hs]; rw [meeSSq_def]; ring

/-- The third equinoctial basis vector `Dynamics.meeFrameH` has unit Euclidean norm. -/
@[simp]
theorem norm_meeFrameH (x : EuclideanSpace ℝ (Fin 6)) : ‖meeFrameH x‖ = 1 := by
  apply norm_eq_one_of_inner_self_eq_one
  rw [inner_eq_sum_three, meeFrameH_zero, meeFrameH_one, meeFrameH_two]
  have hs := meeSSq_ne_zero x; field_simp [hs]; rw [meeSSq_def]; ring

/-- Orthogonality of `Dynamics.meeFrameF` and `Dynamics.meeFrameG`. -/
@[simp]
theorem inner_meeFrameF_meeFrameG (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meeFrameF x) (meeFrameG x) = 0 := by
  rw [inner_eq_sum_three, meeFrameF_zero, meeFrameF_one, meeFrameF_two,
    meeFrameG_zero, meeFrameG_one, meeFrameG_two]
  have hs := meeSSq_ne_zero x; field_simp [hs]; ring

/-- Orthogonality of `Dynamics.meeFrameF` and `Dynamics.meeFrameH`. -/
@[simp]
theorem inner_meeFrameF_meeFrameH (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meeFrameF x) (meeFrameH x) = 0 := by
  rw [inner_eq_sum_three, meeFrameF_zero, meeFrameF_one, meeFrameF_two,
    meeFrameH_zero, meeFrameH_one, meeFrameH_two]
  have hs := meeSSq_ne_zero x; field_simp [hs]; ring

/-- Orthogonality of `Dynamics.meeFrameG` and `Dynamics.meeFrameH`. -/
@[simp]
theorem inner_meeFrameG_meeFrameH (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meeFrameG x) (meeFrameH x) = 0 := by
  rw [inner_eq_sum_three, meeFrameG_zero, meeFrameG_one, meeFrameG_two,
    meeFrameH_zero, meeFrameH_one, meeFrameH_two]
  have hs := meeSSq_ne_zero x; field_simp [hs]; ring

/-- Right-handedness of the equinoctial frame: $\hat{f}(x) \times \hat{g}(x) = \hat{h}(x)$. -/
theorem cross_meeFrameF_meeFrameG (x : EuclideanSpace ℝ (Fin 6)) :
    crossProduct (meeFrameF x).ofLp (meeFrameG x).ofLp = (meeFrameH x).ofLp := by
  have hs := meeSSq_ne_zero x
  funext i; rw [cross_apply]; fin_cases i
  · change meeFrameF x 1 * meeFrameG x 2 - meeFrameF x 2 * meeFrameG x 1 = meeFrameH x 0
    rw [meeFrameF_one, meeFrameF_two, meeFrameG_one, meeFrameG_two, meeFrameH_zero]
    field_simp [hs]; rw [meeSSq_def]; ring
  · change meeFrameF x 2 * meeFrameG x 0 - meeFrameF x 0 * meeFrameG x 2 = meeFrameH x 1
    rw [meeFrameF_zero, meeFrameF_two, meeFrameG_zero, meeFrameG_two, meeFrameH_one]
    field_simp [hs]; rw [meeSSq_def]; ring
  · change meeFrameF x 0 * meeFrameG x 1 - meeFrameF x 1 * meeFrameG x 0 = meeFrameH x 2
    rw [meeFrameF_zero, meeFrameF_one, meeFrameG_zero, meeFrameG_one, meeFrameH_two]
    field_simp [hs]; rw [meeSSq_def]; ring

/-- Cyclic cross product of the equinoctial frame: $\hat{g}(x) \times \hat{h}(x) = \hat{f}(x)$. -/
theorem cross_meeFrameG_meeFrameH (x : EuclideanSpace ℝ (Fin 6)) :
    crossProduct (meeFrameG x).ofLp (meeFrameH x).ofLp = (meeFrameF x).ofLp :=
  (cross_of_orthonormal (norm_meeFrameF x) (norm_meeFrameG x)
    (inner_meeFrameF_meeFrameG x) (cross_meeFrameF_meeFrameG x)).1

/-- Cyclic cross product of the equinoctial frame: $\hat{h}(x) \times \hat{f}(x) = \hat{g}(x)$. -/
theorem cross_meeFrameH_meeFrameF (x : EuclideanSpace ℝ (Fin 6)) :
    crossProduct (meeFrameH x).ofLp (meeFrameF x).ofLp = (meeFrameG x).ofLp :=
  (cross_of_orthonormal (norm_meeFrameF x) (norm_meeFrameG x)
    (inner_meeFrameF_meeFrameG x) (cross_meeFrameF_meeFrameG x)).2

/-- Radial LVLH unit direction $\hat{r}(x) = \cos L\,\hat{f}(x) + \sin L\,\hat{g}(x)$. -/
noncomputable def meeRadialDir (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos (x 5) • meeFrameF x + Real.sin (x 5) • meeFrameG x

/-- Definitional characterization of `Dynamics.meeRadialDir`. -/
theorem meeRadialDir_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeRadialDir x = Real.cos (x 5) • meeFrameF x + Real.sin (x 5) • meeFrameG x := rfl

/-- Transverse (in-plane tangential) LVLH unit direction
$\hat{t}(x) = -\sin L\,\hat{f}(x) + \cos L\,\hat{g}(x)$. -/
noncomputable def meeTransverseDir (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  -Real.sin (x 5) • meeFrameF x + Real.cos (x 5) • meeFrameG x

/-- Definitional characterization of `Dynamics.meeTransverseDir`. -/
theorem meeTransverseDir_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeTransverseDir x = -Real.sin (x 5) • meeFrameF x + Real.cos (x 5) • meeFrameG x := rfl

/-- Orbit-normal LVLH unit direction $\hat{n}(x) = \hat{h}(x)$. -/
noncomputable def meeNormalDir (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  meeFrameH x

/-- Definitional characterization of `Dynamics.meeNormalDir`. -/
theorem meeNormalDir_def (x : EuclideanSpace ℝ (Fin 6)) :
    meeNormalDir x = meeFrameH x := rfl

/-- The radial LVLH direction `Dynamics.meeRadialDir` has unit Euclidean norm. -/
@[simp]
theorem norm_meeRadialDir (x : EuclideanSpace ℝ (Fin 6)) : ‖meeRadialDir x‖ = 1 := by
  apply norm_eq_one_of_inner_self_eq_one
  rw [meeRadialDir_def, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
    norm_meeFrameF, norm_meeFrameG]
  rw [inner_meeFrameF_meeFrameG, real_inner_comm (meeFrameF x) (meeFrameG x),
    inner_meeFrameF_meeFrameG]
  nlinarith [Real.sin_sq_add_cos_sq (x 5)]

/-- The transverse LVLH direction `Dynamics.meeTransverseDir` has unit Euclidean norm. -/
@[simp]
theorem norm_meeTransverseDir (x : EuclideanSpace ℝ (Fin 6)) : ‖meeTransverseDir x‖ = 1 := by
  apply norm_eq_one_of_inner_self_eq_one
  rw [meeTransverseDir_def, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
    norm_meeFrameF, norm_meeFrameG]
  rw [inner_meeFrameF_meeFrameG, real_inner_comm (meeFrameF x) (meeFrameG x),
    inner_meeFrameF_meeFrameG]
  nlinarith [Real.sin_sq_add_cos_sq (x 5)]

/-- The orbit-normal LVLH direction `Dynamics.meeNormalDir` has unit Euclidean norm. -/
@[simp]
theorem norm_meeNormalDir (x : EuclideanSpace ℝ (Fin 6)) : ‖meeNormalDir x‖ = 1 :=
  norm_meeFrameH x

/-- Orthogonality of `Dynamics.meeRadialDir` and `Dynamics.meeTransverseDir`. -/
@[simp]
theorem inner_meeRadialDir_meeTransverseDir (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meeRadialDir x) (meeTransverseDir x) = 0 := by
  rw [meeRadialDir_def, meeTransverseDir_def, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
    norm_meeFrameF, norm_meeFrameG]
  rw [inner_meeFrameF_meeFrameG, real_inner_comm (meeFrameF x) (meeFrameG x),
    inner_meeFrameF_meeFrameG]
  ring

/-- Orthogonality of `Dynamics.meeRadialDir` and `Dynamics.meeNormalDir`. -/
@[simp]
theorem inner_meeRadialDir_meeNormalDir (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meeRadialDir x) (meeNormalDir x) = 0 := by
  rw [meeRadialDir_def, meeNormalDir_def, inner_add_left]
  simp only [inner_smul_left, conj_trivial, inner_meeFrameF_meeFrameH, inner_meeFrameG_meeFrameH,
    mul_zero, add_zero]

/-- Orthogonality of `Dynamics.meeTransverseDir` and `Dynamics.meeNormalDir`. -/
@[simp]
theorem inner_meeTransverseDir_meeNormalDir (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meeTransverseDir x) (meeNormalDir x) = 0 := by
  rw [meeTransverseDir_def, meeNormalDir_def, inner_add_left]
  simp only [inner_smul_left, conj_trivial, inner_meeFrameF_meeFrameH, inner_meeFrameG_meeFrameH,
    mul_zero, add_zero]

/-- Right-handedness of the LVLH frame: $\hat{r}(x) \times \hat{t}(x) = \hat{n}(x)$. -/
theorem cross_meeRadialDir_meeTransverseDir (x : EuclideanSpace ℝ (Fin 6)) :
    crossProduct (meeRadialDir x).ofLp (meeTransverseDir x).ofLp = (meeNormalDir x).ofLp := by
  rw [meeRadialDir_def, meeTransverseDir_def, meeNormalDir_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, cross_self, smul_zero, zero_add, add_zero]
  rw [← cross_anticomm (meeFrameF x).ofLp (meeFrameG x).ofLp, cross_meeFrameF_meeFrameG]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hsc := Real.sin_sq_add_cos_sq (x 5)
  linear_combination (meeFrameH x).ofLp i * hsc

/-- Cyclic cross product of the LVLH frame: $\hat{t}(x) \times \hat{n}(x) = \hat{r}(x)$. -/
theorem cross_meeTransverseDir_meeNormalDir (x : EuclideanSpace ℝ (Fin 6)) :
    crossProduct (meeTransverseDir x).ofLp (meeNormalDir x).ofLp = (meeRadialDir x).ofLp :=
  (cross_of_orthonormal (norm_meeRadialDir x) (norm_meeTransverseDir x)
    (inner_meeRadialDir_meeTransverseDir x) (cross_meeRadialDir_meeTransverseDir x)).1

/-- Cyclic cross product of the LVLH frame: $\hat{n}(x) \times \hat{r}(x) = \hat{t}(x)$. -/
theorem cross_meeNormalDir_meeRadialDir (x : EuclideanSpace ℝ (Fin 6)) :
    crossProduct (meeNormalDir x).ofLp (meeRadialDir x).ofLp = (meeTransverseDir x).ofLp :=
  (cross_of_orthonormal (norm_meeRadialDir x) (norm_meeTransverseDir x)
    (inner_meeRadialDir_meeTransverseDir x) (cross_meeRadialDir_meeTransverseDir x)).2

/-- Linear map transforming an acceleration vector $a = (a_r, a_t, a_n)^T$ expressed in the LVLH
(RTN) basis into the inertial frame:
$a_r \hat{r}(x) + a_t \hat{t}(x) + a_n \hat{n}(x)$. -/
noncomputable def meeLVLHToInertial (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  a 0 • meeRadialDir x + a 1 • meeTransverseDir x + a 2 • meeNormalDir x

/-- Definitional characterization of `Dynamics.meeLVLHToInertial`. -/
theorem meeLVLHToInertial_def (x : EuclideanSpace ℝ (Fin 6)) (a : EuclideanSpace ℝ (Fin 3)) :
    meeLVLHToInertial x a =
      a 0 • meeRadialDir x + a 1 • meeTransverseDir x + a 2 • meeNormalDir x := rfl

@[simp]
lemma meeLVLHToInertial_zero (x : EuclideanSpace ℝ (Fin 6)) : meeLVLHToInertial x 0 = 0 := by
  simp [meeLVLHToInertial_def]

@[simp]
lemma meeLVLHToInertial_add (x : EuclideanSpace ℝ (Fin 6)) (a b : EuclideanSpace ℝ (Fin 3)) :
    meeLVLHToInertial x (a + b) = meeLVLHToInertial x a + meeLVLHToInertial x b := by
  simp only [meeLVLHToInertial_def, PiLp.add_apply, add_smul]; abel

@[simp]
lemma meeLVLHToInertial_smul (x : EuclideanSpace ℝ (Fin 6)) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) :
    meeLVLHToInertial x (c • a) = c • meeLVLHToInertial x a := by
  simp only [meeLVLHToInertial_def, PiLp.smul_apply, smul_eq_mul, smul_add, mul_smul]

@[simp]
lemma meeLVLHToInertial_neg (x : EuclideanSpace ℝ (Fin 6)) (a : EuclideanSpace ℝ (Fin 3)) :
    meeLVLHToInertial x (-a) = -meeLVLHToInertial x a := by
  simp only [meeLVLHToInertial_def, PiLp.neg_apply, neg_smul]; abel

@[simp]
lemma meeLVLHToInertial_sub (x : EuclideanSpace ℝ (Fin 6)) (a b : EuclideanSpace ℝ (Fin 3)) :
    meeLVLHToInertial x (a - b) = meeLVLHToInertial x a - meeLVLHToInertial x b := by
  rw [sub_eq_add_neg, meeLVLHToInertial_add, meeLVLHToInertial_neg, ← sub_eq_add_neg]

/-- The LVLH-to-inertial transformation preserves the Euclidean inner product. -/
@[simp]
theorem inner_meeLVLHToInertial (x : EuclideanSpace ℝ (Fin 6))
    (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (meeLVLHToInertial x a) (meeLVLHToInertial x b) = inner ℝ a b := by
  rw [meeLVLHToInertial_def, meeLVLHToInertial_def, inner_eq_sum_three a b]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, norm_meeRadialDir, norm_meeTransverseDir, norm_meeNormalDir]
  rw [inner_meeRadialDir_meeTransverseDir, inner_meeRadialDir_meeNormalDir,
    inner_meeTransverseDir_meeNormalDir, real_inner_comm (meeRadialDir x) (meeTransverseDir x),
    real_inner_comm (meeRadialDir x) (meeNormalDir x),
    real_inner_comm (meeTransverseDir x) (meeNormalDir x), inner_meeRadialDir_meeTransverseDir,
    inner_meeRadialDir_meeNormalDir, inner_meeTransverseDir_meeNormalDir]
  ring

/-- The LVLH-to-inertial transformation is a linear isometry:
$\|\mathrm{meeLVLHToInertial}(x, a)\| = \|a\|$. -/
@[simp]
theorem norm_meeLVLHToInertial (x : EuclideanSpace ℝ (Fin 6)) (a : EuclideanSpace ℝ (Fin 3)) :
    ‖meeLVLHToInertial x a‖ = ‖a‖ := by
  have hsq : ‖meeLVLHToInertial x a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_meeLVLHToInertial]
  nlinarith [norm_nonneg (meeLVLHToInertial x a), norm_nonneg a]

end OrthonormalFrames

/-! ### MEE-to-Cartesian map and two-body orbital invariants -/

section CartesianInvariants

/-- Inertial Cartesian position vector $r(x) = \frac{p}{w(x)}\hat{r}(x) \in \mathbb{R}^3$
associated with Modified Equinoctial Orbital Elements $x$. -/
noncomputable def meePos (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  meeRadius x • meeRadialDir x

/-- Definitional characterization of `Dynamics.meePos`. -/
theorem meePos_def (x : EuclideanSpace ℝ (Fin 6)) : meePos x = meeRadius x • meeRadialDir x := rfl

/-- Inertial Cartesian velocity vector
$v(\mu, x) = \sqrt{\mu / p}\bigl(-(\sin L + g)\hat{f}(x) + (\cos L + f)\hat{g}(x)\bigr)$
for gravitational parameter $\mu$ and Modified Equinoctial Orbital Elements $x$. -/
noncomputable def meeVel (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (μ / x 0) •
    (-(Real.sin (x 5) + x 2) • meeFrameF x + (Real.cos (x 5) + x 1) • meeFrameG x)

/-- Definitional characterization of `Dynamics.meeVel`. -/
theorem meeVel_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    meeVel μ x = Real.sqrt (μ / x 0) •
      (-(Real.sin (x 5) + x 2) • meeFrameF x + (Real.cos (x 5) + x 1) • meeFrameG x) := rfl

/-- Exact LVLH decomposition of the inertial velocity vector:
$v(\mu, x) = \sqrt{\mu / p}\bigl((f \sin L - g \cos L)\hat{r}(x) + w(x)\hat{t}(x)\bigr)$. -/
theorem meeVel_eq_lvlh (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    meeVel μ x = Real.sqrt (μ / x 0) •
      ((x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) • meeRadialDir x +
        meeW x • meeTransverseDir x) := by
  rw [meeVel_def, meeRadialDir_def, meeTransverseDir_def, meeW_def]
  congr 1
  have hsc := Real.sin_sq_add_cos_sq (x 5)
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hf : (x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) * Real.cos (x 5) +
      (1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) * -Real.sin (x 5) =
      -(Real.sin (x 5) + x 2) := by
    linear_combination -x 2 * hsc
  have hg : (x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) * Real.sin (x 5) +
      (1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) * Real.cos (x 5) =
      Real.cos (x 5) + x 1 := by
    linear_combination x 1 * hsc
  rw [← hf, ← hg]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Euclidean norm of the Cartesian position vector: for $p > 0$ and $w(x) > 0$,
$\|r(x)\| = \mathrm{meeRadius}(x) = p / w(x)$. -/
theorem norm_meePos {x : EuclideanSpace ℝ (Fin 6)} (hp : 0 < x 0) (hw : 0 < meeW x) :
    ‖meePos x‖ = meeRadius x := by
  rw [meePos_def, norm_smul, norm_meeRadialDir, mul_one,
    Real.norm_of_nonneg (meeRadius_pos hp hw).le]

/-- Radial velocity inner product identity:
$\langle r(x), v(\mu, x) \rangle = \mathrm{meeRadius}(x)\sqrt{\mu / p}\,(f \sin L - g \cos L)$. -/
theorem inner_meePos_meeVel (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (meePos x) (meeVel μ x) =
      meeRadius x * Real.sqrt (μ / x 0) * (x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) := by
  rw [meePos_def, meeVel_eq_lvlh, inner_smul_left, inner_smul_right, inner_add_right,
    inner_smul_right, inner_smul_right]
  simp only [conj_trivial, real_inner_self_eq_norm_sq, norm_meeRadialDir, one_pow,
    inner_meeRadialDir_meeTransverseDir, mul_zero, add_zero]
  ring

private lemma sqrt_mul_eq_mul_sqrt_div {μ p : ℝ} (hp : 0 < p) :
    Real.sqrt (μ * p) = p * Real.sqrt (μ / p) := by
  have hp2 : Real.sqrt (p ^ 2) = p := Real.sqrt_sq hp.le
  calc
    Real.sqrt (μ * p) = Real.sqrt (p ^ 2 * (μ / p)) := by congr 1; field_simp [hp.ne']
    _ = Real.sqrt (p ^ 2) * Real.sqrt (μ / p) := Real.sqrt_mul (sq_nonneg p) _
    _ = p * Real.sqrt (μ / p) := by rw [hp2]

/-- Specific angular momentum invariant: for $\mu > 0$, $p > 0$, and $w(x) > 0$,
$r(x) \times v(\mu, x) = \sqrt{\mu p}\,\hat{h}(x)$. -/
theorem cross_meePos_meeVel {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : 0 < meeW x) :
    crossProduct (meePos x).ofLp (meeVel μ x).ofLp =
      (Real.sqrt (μ * x 0) • meeFrameH x).ofLp := by
  have _ := hμ
  rw [meePos_def, meeVel_eq_lvlh]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, map_smul, map_add, LinearMap.smul_apply,
    cross_self, smul_zero, zero_add]
  rw [cross_meeRadialDir_meeTransverseDir, meeNormalDir_def, smul_smul, smul_smul]
  congr 1
  rw [meeRadius_def]
  have hmul : (Real.sqrt (μ / x 0) * meeW x) * (x 0 / meeW x) = x 0 * Real.sqrt (μ / x 0) := by
    field_simp [hw.ne']
  rw [hmul, ← sqrt_mul_eq_mul_sqrt_div hp]

/-- Specific angular momentum magnitude: for $\mu > 0$, $p > 0$, and $w(x) > 0$,
$\|r(x) \times v(\mu, x)\| = \sqrt{\mu p}$. -/
theorem norm_cross_meePos_meeVel {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : 0 < meeW x) :
    ‖WithLp.toLp 2 (crossProduct (meePos x).ofLp (meeVel μ x).ofLp)‖ = Real.sqrt (μ * x 0) := by
  rw [cross_meePos_meeVel hμ hp hw, WithLp.toLp_ofLp, norm_smul, norm_meeFrameH, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Vis-viva specific orbital energy invariant: for $\mu > 0$, $p > 0$, and $w(x) > 0$,
$\frac{1}{2}\|v(\mu, x)\|^2 - \frac{\mu}{\|r(x)\|} = \frac{\mu}{2p}(f^2 + g^2 - 1)$. -/
theorem vis_viva_mee {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : 0 < meeW x) :
    ‖meeVel μ x‖ ^ 2 / 2 - μ / ‖meePos x‖ = (μ / (2 * x 0)) * (x 1 ^ 2 + x 2 ^ 2 - 1) := by
  have hvsq : ‖meeVel μ x‖ ^ 2 =
      (μ / x 0) * ((x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) ^ 2 + meeW x ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, meeVel_eq_lvlh, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      norm_meeRadialDir, norm_meeTransverseDir]
    rw [inner_meeRadialDir_meeTransverseDir, real_inner_comm (meeRadialDir x) (meeTransverseDir x),
      inner_meeRadialDir_meeTransverseDir]
    have hsq : Real.sqrt (μ / x 0) * Real.sqrt (μ / x 0) = μ / x 0 :=
      Real.mul_self_sqrt (div_nonneg hμ.le hp.le)
    linear_combination ((x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) ^ 2 + meeW x ^ 2) * hsq
  have htrig : (x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) ^ 2 + meeW x ^ 2 =
      2 * meeW x - 1 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [meeW_def]; linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq (x 5)
  rw [hvsq, htrig, norm_meePos hp hw, meeRadius_def]; field_simp [hp.ne', hw.ne']; ring

/-- Laplace–Runge–Lenz eccentricity vector invariant: for $\mu > 0$, $p > 0$, and $w(x) > 0$,
$\frac{1}{\mu}(v \times (r \times v)) - \frac{r}{\|r\|} = f\,\hat{f}(x) + g\,\hat{g}(x)$. -/
theorem eccentricity_vec_mee {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : 0 < meeW x) :
    (1 / μ) • WithLp.toLp 2
      (crossProduct (meeVel μ x).ofLp (crossProduct (meePos x).ofLp (meeVel μ x).ofLp)) -
      (1 / ‖meePos x‖) • meePos x =
      x 1 • meeFrameF x + x 2 • meeFrameG x := by
  rw [cross_meePos_meeVel hμ hp hw, norm_meePos hp hw, meePos_def, smul_smul,
    one_div_mul_cancel (meeRadius_pos hp hw).ne', one_smul]
  have hcross_vh :
      WithLp.toLp 2 (crossProduct (meeVel μ x).ofLp (Real.sqrt (μ * x 0) • meeFrameH x).ofLp) =
        μ • (meeW x • meeRadialDir x -
          (x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) • meeTransverseDir x) := by
    rw [meeVel_eq_lvlh]
    have hprod : Real.sqrt (μ / x 0) * Real.sqrt (μ * x 0) = μ := by
      rw [← Real.sqrt_mul (div_nonneg hμ.le hp.le)]
      have hval : μ / x 0 * (μ * x 0) = μ ^ 2 := by field_simp [hp.ne']
      rw [hval, Real.sqrt_sq hμ.le]
    have hrn : crossProduct (meeRadialDir x).ofLp (meeFrameH x).ofLp =
        -(meeTransverseDir x).ofLp := by
      rw [← meeNormalDir_def, ← cross_anticomm, cross_meeNormalDir_meeRadialDir]
    have htn : crossProduct (meeTransverseDir x).ofLp (meeFrameH x).ofLp =
        (meeRadialDir x).ofLp := by
      rw [← meeNormalDir_def, cross_meeTransverseDir_meeNormalDir]
    ext i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, hrn, htn, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (meeW x * meeRadialDir x i -
      (x 1 * Real.sin (x 5) - x 2 * Real.cos (x 5)) * meeTransverseDir x i) * hprod
  rw [hcross_vh, smul_smul, one_div_mul_cancel hμ.ne', one_smul, meeRadialDir_def,
    meeTransverseDir_def, meeW_def]
  have hsc := Real.sin_sq_add_cos_sq (x 5)
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (x 1 * meeFrameF x i + x 2 * meeFrameG x i) * hsc

/-- Magnitude of the eccentricity vector: for $\mu > 0$, $p > 0$, and $w(x) > 0$,
$\left\|\frac{1}{\mu}(v \times (r \times v)) - \frac{r}{\|r\|}\right\| = \sqrt{f^2 + g^2}$. -/
theorem norm_eccentricity_vec_mee {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : 0 < meeW x) :
    ‖(1 / μ) • WithLp.toLp 2
        (crossProduct (meeVel μ x).ofLp (crossProduct (meePos x).ofLp (meeVel μ x).ofLp)) -
      (1 / ‖meePos x‖) • meePos x‖ = Real.sqrt (x 1 ^ 2 + x 2 ^ 2) := by
  rw [eccentricity_vec_mee hμ hp hw]
  have hsq : ‖x 1 • meeFrameF x + x 2 • meeFrameG x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      norm_meeFrameF, norm_meeFrameG]
    rw [inner_meeFrameF_meeFrameG, real_inner_comm (meeFrameF x) (meeFrameG x),
      inner_meeFrameF_meeFrameG]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

end CartesianInvariants

/-! ### Gauss variational equations and full column rank -/

section GaussVariationalEquations

/-- Unperturbed Keplerian drift vector field $A(\mu, x) \in \mathbb{R}^6$ in Modified
Equinoctial Orbital Elements, with sole nonzero entry $\dot{L}_0 = \sqrt{\mu p}\,(w / p)^2$. -/
noncomputable def meeDrift (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 0, 0, 0, 0, Real.sqrt (μ * x 0) * (meeW x / x 0) ^ 2]

/-- Definitional characterization of `Dynamics.meeDrift`. -/
theorem meeDrift_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    meeDrift μ x =
      WithLp.toLp 2 ![0, 0, 0, 0, 0, Real.sqrt (μ * x 0) * (meeW x / x 0) ^ 2] := rfl

@[simp, grind =]
lemma meeDrift_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    meeDrift μ x i =
      ![0, 0, 0, 0, 0, Real.sqrt (μ * x 0) * (meeW x / x 0) ^ 2] i := rfl

/-- Gauss variational $6 \times 3$ control input matrix $B(\mu, x)$ mapping LVLH perturbing
accelerations $a = (a_r, a_t, a_n)^T$ to MEE state rates. -/
noncomputable def meeControlMatrix (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then Real.sqrt (x 0 / μ) * (2 * x 0 / meeW x)
    else if i.1 = 1 ∧ j.1 = 0 then Real.sqrt (x 0 / μ) * Real.sin (x 5)
    else if i.1 = 1 ∧ j.1 = 1 then
      Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.cos (x 5) + x 1) / meeW x
    else if i.1 = 1 ∧ j.1 = 2 then
      -(Real.sqrt (x 0 / μ) * (x 2 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)))
    else if i.1 = 2 ∧ j.1 = 0 then -(Real.sqrt (x 0 / μ) * Real.cos (x 5))
    else if i.1 = 2 ∧ j.1 = 1 then
      Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.sin (x 5) + x 2) / meeW x
    else if i.1 = 2 ∧ j.1 = 2 then
      Real.sqrt (x 0 / μ) * (x 1 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5))
    else if i.1 = 3 ∧ j.1 = 2 then
      Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.cos (x 5)
    else if i.1 = 4 ∧ j.1 = 2 then
      Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.sin (x 5)
    else if i.1 = 5 ∧ j.1 = 2 then
      Real.sqrt (x 0 / μ) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) / meeW x
    else 0

/-- Definitional characterization of `Dynamics.meeControlMatrix`. -/
theorem meeControlMatrix_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    meeControlMatrix μ x = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 1 then Real.sqrt (x 0 / μ) * (2 * x 0 / meeW x)
      else if i.1 = 1 ∧ j.1 = 0 then Real.sqrt (x 0 / μ) * Real.sin (x 5)
      else if i.1 = 1 ∧ j.1 = 1 then
        Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.cos (x 5) + x 1) / meeW x
      else if i.1 = 1 ∧ j.1 = 2 then
        -(Real.sqrt (x 0 / μ) * (x 2 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)))
      else if i.1 = 2 ∧ j.1 = 0 then -(Real.sqrt (x 0 / μ) * Real.cos (x 5))
      else if i.1 = 2 ∧ j.1 = 1 then
        Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.sin (x 5) + x 2) / meeW x
      else if i.1 = 2 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (x 1 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5))
      else if i.1 = 3 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.cos (x 5)
      else if i.1 = 4 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.sin (x 5)
      else if i.1 = 5 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) / meeW x
      else 0 := rfl

@[simp, grind =]
lemma meeControlMatrix_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) (j : Fin 3) :
    meeControlMatrix μ x i j =
      if i.1 = 0 ∧ j.1 = 1 then Real.sqrt (x 0 / μ) * (2 * x 0 / meeW x)
      else if i.1 = 1 ∧ j.1 = 0 then Real.sqrt (x 0 / μ) * Real.sin (x 5)
      else if i.1 = 1 ∧ j.1 = 1 then
        Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.cos (x 5) + x 1) / meeW x
      else if i.1 = 1 ∧ j.1 = 2 then
        -(Real.sqrt (x 0 / μ) * (x 2 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)))
      else if i.1 = 2 ∧ j.1 = 0 then -(Real.sqrt (x 0 / μ) * Real.cos (x 5))
      else if i.1 = 2 ∧ j.1 = 1 then
        Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.sin (x 5) + x 2) / meeW x
      else if i.1 = 2 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (x 1 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5))
      else if i.1 = 3 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.cos (x 5)
      else if i.1 = 4 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.sin (x 5)
      else if i.1 = 5 ∧ j.1 = 2 then
        Real.sqrt (x 0 / μ) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) / meeW x
      else 0 := rfl

/-- Application of the Gauss variational control matrix to an LVLH acceleration vector
$a \in \mathbb{R}^3$. -/
noncomputable def meeControlApply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ((meeControlMatrix μ x).mulVec a.ofLp)

/-- Definitional characterization of `Dynamics.meeControlApply`. -/
theorem meeControlApply_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) :
    meeControlApply μ x a = WithLp.toLp 2 ((meeControlMatrix μ x).mulVec a.ofLp) := rfl

@[simp, grind =]
lemma meeControlApply_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 6) :
    meeControlApply μ x a i = ((meeControlMatrix μ x).mulVec a.ofLp) i := rfl

@[simp]
lemma meeControlApply_zero (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    meeControlApply μ x 0 = 0 := by
  ext i
  simp [meeControlApply_apply]

@[simp]
lemma meeControlApply_add (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a b : EuclideanSpace ℝ (Fin 3)) :
    meeControlApply μ x (a + b) = meeControlApply μ x a + meeControlApply μ x b := by
  ext i
  simp [meeControlApply_apply, Matrix.mulVec_add]

@[simp]
lemma meeControlApply_smul (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) :
    meeControlApply μ x (c • a) = c • meeControlApply μ x a := by
  ext i
  simp [meeControlApply_apply, Matrix.mulVec_smul]

/-- Total Gauss variational vector field $A(\mu, x) + B(\mu, x) a$ in Modified Equinoctial
Orbital Elements. -/
noncomputable def meeDynamics (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  meeDrift μ x + meeControlApply μ x a

/-- Definitional characterization of `Dynamics.meeDynamics`. -/
theorem meeDynamics_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) :
    meeDynamics μ x a = meeDrift μ x + meeControlApply μ x a := rfl

@[simp, grind =]
lemma meeDynamics_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 6) :
    meeDynamics μ x a i = meeDrift μ x i + meeControlApply μ x a i := rfl

@[simp]
lemma meeDynamics_zero (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    meeDynamics μ x 0 = meeDrift μ x := by
  rw [meeDynamics_def, meeControlApply_zero, add_zero]

/-- Full column injectivity of the Gauss variational control matrix: for $\mu > 0$, $p > 0$, and
$w(x) \neq 0$, $a \mapsto B(\mu, x) a$ is injective for all eccentricities, inclinations, and true
longitudes. -/
theorem meeControlMatrix_mulVec_injective {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : meeW x ≠ 0) :
    Function.Injective (meeControlMatrix μ x).mulVec := by
  change Function.Injective (meeControlMatrix μ x).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [Matrix.mulVecLin_apply] at ha
  have hq : Real.sqrt (x 0 / μ) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hp hμ)).ne'
  have hs2 : meeSSq x ≠ 0 := meeSSq_ne_zero x
  have hrow0 : Real.sqrt (x 0 / μ) * (2 * x 0 / meeW x) * a 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun ha 0
  have ha1 : a 1 = 0 := (mul_eq_zero.mp hrow0).resolve_left
    (mul_ne_zero hq (div_ne_zero (mul_ne_zero two_ne_zero hp.ne') hw))
  have hrow3 : Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.cos (x 5) * a 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun ha 3
  have hrow4 : Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.sin (x 5) * a 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun ha 4
  have ha2 : a 2 = 0 := by
    have hcomb : Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * a 2 = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (x 5)
      linear_combination Real.cos (x 5) * hrow3 + Real.sin (x 5) * hrow4 -
        Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * a 2 * hsc
    exact (mul_eq_zero.mp hcomb).resolve_left
      (mul_ne_zero hq (div_ne_zero hs2 (mul_ne_zero two_ne_zero hw)))
  have hrow1 : Real.sqrt (x 0 / μ) * Real.sin (x 5) * a 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha1, ha2] using congr_fun ha 1
  have hrow2 : -(Real.sqrt (x 0 / μ) * Real.cos (x 5)) * a 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha1, ha2] using congr_fun ha 2
  have ha0 : a 0 = 0 := by
    have hcomb : Real.sqrt (x 0 / μ) * a 0 = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (x 5)
      linear_combination Real.sin (x 5) * hrow1 - Real.cos (x 5) * hrow2 -
        Real.sqrt (x 0 / μ) * a 0 * hsc
    exact (mul_eq_zero.mp hcomb).resolve_left hq
  funext j; fin_cases j <;> assumption

/-- Trivial kernel of the Gauss variational control matrix on $\mu > 0$, $p > 0$,
$w(x) \neq 0$. -/
theorem ker_meeControlMatrix_mulVecLin {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : meeW x ≠ 0) :
    LinearMap.ker (meeControlMatrix μ x).mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr (meeControlMatrix_mulVec_injective hμ hp hw)

/-- Full column rank of the Gauss variational control matrix: for $\mu > 0$, $p > 0$, and
$w(x) \neq 0$, $\mathrm{rank}(B(\mu, x)) = 3$. -/
theorem rank_meeControlMatrix {μ : ℝ} {x : EuclideanSpace ℝ (Fin 6)}
    (hμ : 0 < μ) (hp : 0 < x 0) (hw : meeW x ≠ 0) :
    (meeControlMatrix μ x).rank = 3 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (meeControlMatrix_mulVec_injective hμ hp hw)]
  simp

/-- Sharpness degeneracy: when the semi-latus rectum vanishes ($p = x_0 = 0$), the Gauss
variational control matrix `Dynamics.meeControlMatrix` is identically zero. -/
theorem meeControlMatrix_eq_zero_of_p_eq_zero (μ : ℝ) {x : EuclideanSpace ℝ (Fin 6)}
    (hp : x 0 = 0) : meeControlMatrix μ x = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hp]

/-- Sharpness degeneracy: when $p = x_0 = 0$, the control matrix has rank $0$. -/
theorem rank_meeControlMatrix_eq_zero_of_p_eq_zero (μ : ℝ) {x : EuclideanSpace ℝ (Fin 6)}
    (hp : x 0 = 0) : (meeControlMatrix μ x).rank = 0 := by
  rw [meeControlMatrix_eq_zero_of_p_eq_zero μ hp, Matrix.rank_zero]

/-- Sharpness counterexample: when $p = x_0 = 0$, the Gauss variational control matrix fails to
be injective. -/
theorem not_injective_meeControlMatrix_of_p_eq_zero (μ : ℝ) {x : EuclideanSpace ℝ (Fin 6)}
    (hp : x 0 = 0) : ¬ Function.Injective (meeControlMatrix μ x).mulVec := by
  intro hinj
  have h1 : meeControlMatrix μ x *ᵥ Pi.single 0 (1 : ℝ) = 0 := by
    rw [meeControlMatrix_eq_zero_of_p_eq_zero μ hp, Matrix.zero_mulVec]
  have h0 : meeControlMatrix μ x *ᵥ 0 = 0 := by
    rw [meeControlMatrix_eq_zero_of_p_eq_zero μ hp, Matrix.zero_mulVec]
  have heq : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = 0 := hinj (h1.trans h0.symm)
  have hne : (1 : ℝ) = 0 := by simpa using congr_fun heq 0
  exact one_ne_zero hne

end GaussVariationalEquations

/-! ### Exact Newtonian two-body and perturbation kinematic equivalence -/

section KinematicEquivalence

private lemma hasDerivAt_euclideanSpace_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hf : HasDerivAt f f' t) (i : Fin d) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_euclideanSpace_of_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : ∀ i : Fin d, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr h)

private lemma hasDerivAt_cos_coord {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ Real.cos (x s 5)) (-(Real.sin (x t 5) * x' 5)) t := by
  have hc : HasDerivAt (Real.cos ∘ fun s ↦ x s 5) (-Real.sin (x t 5) * x' 5) t :=
    (Real.hasDerivAt_cos (x t 5)).comp t (hasDerivAt_euclideanSpace_coord hx 5)
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_sin_coord {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ Real.sin (x s 5)) (Real.cos (x t 5) * x' 5) t := by
  have hs : HasDerivAt (Real.sin ∘ fun s ↦ x s 5) (Real.cos (x t 5) * x' 5) t :=
    (Real.hasDerivAt_sin (x t 5)).comp t (hasDerivAt_euclideanSpace_coord hx 5)
  exact hs

private lemma hasDerivAt_meeSSq {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ meeSSq (x s)) (2 * x t 3 * x' 3 + 2 * x t 4 * x' 4) t := by
  have hh := hasDerivAt_euclideanSpace_coord hx 3
  have hk := hasDerivAt_euclideanSpace_coord hx 4
  exact (((hasDerivAt_const t (1 : ℝ)).add (hh.pow 2)).add (hk.pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_two_hk {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ 2 * x s 3 * x s 4) (2 * x' 3 * x t 4 + 2 * x t 3 * x' 4) t :=
  (((hasDerivAt_euclideanSpace_coord hx 3).const_mul 2).mul
    (hasDerivAt_euclideanSpace_coord hx 4)).congr_deriv (by ring)

private lemma hasDerivAt_one_add_h2_sub_k2 {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ 1 + x s 3 ^ 2 - x s 4 ^ 2) (2 * x t 3 * x' 3 - 2 * x t 4 * x' 4) t :=
  (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_euclideanSpace_coord hx 3).pow 2)).sub
    ((hasDerivAt_euclideanSpace_coord hx 4).pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_h2_add_k2 {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ 1 - x s 3 ^ 2 + x s 4 ^ 2)
      (-(2 * x t 3 * x' 3) + 2 * x t 4 * x' 4) t :=
  (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_euclideanSpace_coord hx 3).pow 2)).add
    ((hasDerivAt_euclideanSpace_coord hx 4).pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_h2_sub_k2 {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ 1 - x s 3 ^ 2 - x s 4 ^ 2)
      (-(2 * x t 3 * x' 3) - 2 * x t 4 * x' 4) t :=
  (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_euclideanSpace_coord hx 3).pow 2)).sub
    ((hasDerivAt_euclideanSpace_coord hx 4).pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_meeFrameF {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ meeFrameF (x s))
      ((2 * (x t 4 * x' 3 - x t 3 * x' 4) / meeSSq (x t)) • meeFrameG (x t) +
        (-(2 * x' 4) / meeSSq (x t)) • meeFrameH (x t)) t := by
  have hsne := meeSSq_ne_zero (x t)
  refine hasDerivAt_euclideanSpace_of_coord fun i ↦ ?_
  fin_cases i
  · refine ((hasDerivAt_one_add_h2_sub_k2 hx).div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameG (x t) 0 + _ * meeFrameH (x t) 0
    rw [meeFrameG_zero, meeFrameH_zero]; field_simp [hsne]; rw [meeSSq_def]; ring
  · refine ((hasDerivAt_two_hk hx).div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameG (x t) 1 + _ * meeFrameH (x t) 1
    rw [meeFrameG_one, meeFrameH_one]; field_simp [hsne]; rw [meeSSq_def]; ring
  · have hnum : HasDerivAt (fun s ↦ -(2 * x s 4)) (-(2 * x' 4)) t :=
      ((hasDerivAt_euclideanSpace_coord hx 4).const_mul 2).neg
    refine (hnum.div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameG (x t) 2 + _ * meeFrameH (x t) 2
    rw [meeFrameG_two, meeFrameH_two]; field_simp [hsne]; rw [meeSSq_def]; ring

private lemma hasDerivAt_meeFrameG {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ meeFrameG (x s))
      ((-(2 * (x t 4 * x' 3 - x t 3 * x' 4)) / meeSSq (x t)) • meeFrameF (x t) +
        (2 * x' 3 / meeSSq (x t)) • meeFrameH (x t)) t := by
  have hsne := meeSSq_ne_zero (x t)
  refine hasDerivAt_euclideanSpace_of_coord fun i ↦ ?_
  fin_cases i
  · refine ((hasDerivAt_two_hk hx).div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameF (x t) 0 + _ * meeFrameH (x t) 0
    rw [meeFrameF_zero, meeFrameH_zero]; field_simp [hsne]; rw [meeSSq_def]; ring
  · refine ((hasDerivAt_one_sub_h2_add_k2 hx).div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameF (x t) 1 + _ * meeFrameH (x t) 1
    rw [meeFrameF_one, meeFrameH_one]; field_simp [hsne]; rw [meeSSq_def]; ring
  · have hnum : HasDerivAt (fun s ↦ 2 * x s 3) (2 * x' 3) t :=
      (hasDerivAt_euclideanSpace_coord hx 3).const_mul 2
    refine (hnum.div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameF (x t) 2 + _ * meeFrameH (x t) 2
    rw [meeFrameF_two, meeFrameH_two]; field_simp [hsne]; rw [meeSSq_def]; ring

private lemma hasDerivAt_meeFrameH {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {x' : EuclideanSpace ℝ (Fin 6)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ meeFrameH (x s))
      ((2 * x' 4 / meeSSq (x t)) • meeFrameF (x t) +
        (-(2 * x' 3) / meeSSq (x t)) • meeFrameG (x t)) t := by
  have hsne := meeSSq_ne_zero (x t)
  refine hasDerivAt_euclideanSpace_of_coord fun i ↦ ?_
  fin_cases i
  · have hnum : HasDerivAt (fun s ↦ 2 * x s 4) (2 * x' 4) t :=
      (hasDerivAt_euclideanSpace_coord hx 4).const_mul 2
    refine (hnum.div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameF (x t) 0 + _ * meeFrameG (x t) 0
    rw [meeFrameF_zero, meeFrameG_zero]; field_simp [hsne]; rw [meeSSq_def]; ring
  · have hnum : HasDerivAt (fun s ↦ -(2 * x s 3)) (-(2 * x' 3)) t :=
      ((hasDerivAt_euclideanSpace_coord hx 3).const_mul 2).neg
    refine (hnum.div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameF (x t) 1 + _ * meeFrameG (x t) 1
    rw [meeFrameF_one, meeFrameG_one]; field_simp [hsne]; rw [meeSSq_def]; ring
  · refine ((hasDerivAt_one_sub_h2_sub_k2 hx).div (hasDerivAt_meeSSq hx) hsne).congr_deriv ?_
    change _ = _ * meeFrameF (x t) 2 + _ * meeFrameG (x t) 2
    rw [meeFrameF_two, meeFrameG_two]; field_simp [hsne]; rw [meeSSq_def]; ring

private lemma meeDynamics_coords (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6))
    (a : EuclideanSpace ℝ (Fin 3)) :
    meeDynamics μ x a 0 = Real.sqrt (x 0 / μ) * (2 * x 0 / meeW x) * a 1 ∧
    meeDynamics μ x a 1 =
      Real.sqrt (x 0 / μ) * Real.sin (x 5) * a 0 +
      Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.cos (x 5) + x 1) / meeW x * a 1 -
      Real.sqrt (x 0 / μ) * (x 2 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) * a 2 ∧
    meeDynamics μ x a 2 =
      -(Real.sqrt (x 0 / μ) * Real.cos (x 5)) * a 0 +
      Real.sqrt (x 0 / μ) * ((meeW x + 1) * Real.sin (x 5) + x 2) / meeW x * a 1 +
      Real.sqrt (x 0 / μ) * (x 1 / meeW x) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) * a 2 ∧
    meeDynamics μ x a 3 =
      Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.cos (x 5) * a 2 ∧
    meeDynamics μ x a 4 =
      Real.sqrt (x 0 / μ) * (meeSSq x / (2 * meeW x)) * Real.sin (x 5) * a 2 ∧
    meeDynamics μ x a 5 =
      Real.sqrt (μ * x 0) * (meeW x / x 0) ^ 2 +
      Real.sqrt (x 0 / μ) * (x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) / meeW x * a 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [meeDynamics_apply, meeDrift_apply, meeControlApply_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [meeDynamics_apply, meeDrift_apply, meeControlApply_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]; ring
  · simp [meeDynamics_apply, meeDrift_apply, meeControlApply_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [meeDynamics_apply, meeDrift_apply, meeControlApply_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [meeDynamics_apply, meeDrift_apply, meeControlApply_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [meeDynamics_apply, meeDrift_apply, meeControlApply_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- First LVLH Darboux equation along Gauss variational dynamics: the perturbing normal
acceleration cancels out of $\dot{\hat{r}}$, leaving
$\frac{d}{dt}\hat{r}(x(t)) = \sqrt{\mu p}\,(w / p)^2\,\hat{t}(x(t))$. -/
theorem hasDerivAt_meeRadialDir_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t) (hw : meeW (x t) ≠ 0) :
    HasDerivAt (fun s ↦ meeRadialDir (x s))
      ((Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2) • meeTransverseDir (x t)) t := by
  have hcomb := ((hasDerivAt_cos_coord hx).smul (hasDerivAt_meeFrameF hx)).add
    ((hasDerivAt_sin_coord hx).smul (hasDerivAt_meeFrameG hx))
  refine hcomb.congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨_, _, _, hh', hk', hL'⟩
  have hsne := meeSSq_ne_zero (x t)
  rw [meeTransverseDir_def]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hh', hk', hL']
  field_simp [hsne, hw]; ring

/-- Second LVLH Darboux equation along Gauss variational dynamics:
$\frac{d}{dt}\hat{t}(x(t)) = -\sqrt{\mu p}\,(w / p)^2\,\hat{r}(x(t)) +
\frac{\sqrt{p / \mu}\,a_n}{w}\,\hat{n}(x(t))$. -/
theorem hasDerivAt_meeTransverseDir_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t) (hw : meeW (x t) ≠ 0) :
    HasDerivAt (fun s ↦ meeTransverseDir (x s))
      (-(Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2) • meeRadialDir (x t) +
        (Real.sqrt (x t 0 / μ) * a 2 / meeW (x t)) • meeNormalDir (x t)) t := by
  have hcomb := ((hasDerivAt_sin_coord hx).neg.smul (hasDerivAt_meeFrameF hx)).add
    ((hasDerivAt_cos_coord hx).smul (hasDerivAt_meeFrameG hx))
  refine hcomb.congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨_, _, _, hh', hk', hL'⟩
  have hsne := meeSSq_ne_zero (x t)
  have hsc := Real.sin_sq_add_cos_sq (x t 5)
  rw [meeRadialDir_def, meeNormalDir_def]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.neg_apply, hh', hk', hL']
  field_simp [hsne, hw]
  linear_combination Real.sqrt (x t 0 / μ) * a 2 * meeFrameH (x t) i * hsc

/-- Third LVLH Darboux equation along Gauss variational dynamics:
$\frac{d}{dt}\hat{n}(x(t)) = -\frac{\sqrt{p / \mu}\,a_n}{w}\,\hat{t}(x(t))$. -/
theorem hasDerivAt_meeNormalDir_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t) (hw : meeW (x t) ≠ 0) :
    HasDerivAt (fun s ↦ meeNormalDir (x s))
      (-(Real.sqrt (x t 0 / μ) * a 2 / meeW (x t)) • meeTransverseDir (x t)) t := by
  refine (hasDerivAt_meeFrameH hx).congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨_, _, _, hh', hk', _⟩
  have hsne := meeSSq_ne_zero (x t)
  rw [meeTransverseDir_def]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hh', hk']
  field_simp [hsne, hw]; ring

private lemma hasDerivAt_meeW_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t) (hw : meeW (x t) ≠ 0) :
    HasDerivAt (fun s ↦ meeW (x s))
      (2 * Real.sqrt (x t 0 / μ) * a 1 -
        (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5)) *
          (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2)) t := by
  have hf := hasDerivAt_euclideanSpace_coord hx 1
  have hg := hasDerivAt_euclideanSpace_coord hx 2
  have hcomb := ((hasDerivAt_const t (1 : ℝ)).add (hf.mul (hasDerivAt_cos_coord hx))).add
    (hg.mul (hasDerivAt_sin_coord hx))
  refine hcomb.congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨_, hf', hg', _, _, hL'⟩
  have hsc := Real.sin_sq_add_cos_sq (x t 5)
  have hwdef : x t 1 * Real.cos (x t 5) + x t 2 * Real.sin (x t 5) = meeW (x t) - 1 := by
    rw [meeW_def]; ring
  rw [hf', hg', hL']; field_simp [hw]
  linear_combination Real.sqrt (x t 0 / μ) * a 1 * ((meeW (x t) + 1) * hsc + hwdef)

private lemma hasDerivAt_meeRadius_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t) (hp : 0 < x t 0) (hw : 0 < meeW (x t)) :
    HasDerivAt (fun s ↦ meeRadius (x s))
      (Real.sqrt (μ / x t 0) * (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5))) t := by
  refine ((hasDerivAt_euclideanSpace_coord hx 0).div
    (hasDerivAt_meeW_of_meeDynamics hx hw.ne') hw.ne').congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨hp', _, _, _, _, _⟩
  rw [hp', sqrt_mul_eq_mul_sqrt_div hp]; field_simp [hp.ne', hw.ne']; ring

/-- **Newtonian position kinematics**: along any trajectory $x(t)$ satisfying the Gauss
variational equations $\dot{x}(t) = A(\mu, x(t)) + B(\mu, x(t)) a$ with $\mu > 0$, $p(t) > 0$,
and $w(x(t)) > 0$, the derivative of the Cartesian position vector equals the Cartesian velocity
vector: $\frac{d}{dt} r(x(t)) = v(\mu, x(t))$. -/
theorem hasDerivAt_meePos_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t)
    (hμ : 0 < μ) (hp : 0 < x t 0) (hw : 0 < meeW (x t)) :
    HasDerivAt (fun s ↦ meePos (x s)) (meeVel μ (x t)) t := by
  have _ := hμ
  refine ((hasDerivAt_meeRadius_of_meeDynamics hx hp hw).smul
    (hasDerivAt_meeRadialDir_of_meeDynamics hx hw.ne')).congr_deriv ?_
  rw [meeVel_eq_lvlh, meeRadius_def, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
  have hcoeff : x t 0 / meeW (x t) * (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2) =
      Real.sqrt (μ / x t 0) * meeW (x t) := by
    rw [sqrt_mul_eq_mul_sqrt_div hp]; field_simp [hp.ne', hw.ne']
  rw [hcoeff]

private lemma hasDerivAt_sqrt_mu_div_p {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t)
    (hμ : 0 < μ) (hp : 0 < x t 0) (hw : 0 < meeW (x t)) :
    HasDerivAt (fun s ↦ Real.sqrt (μ / x s 0)) (-(a 1 / meeW (x t))) t := by
  have hp_d := hasDerivAt_euclideanSpace_coord hx 0
  have hdiv : HasDerivAt (fun s ↦ μ / x s 0) (-(μ * meeDynamics μ (x t) a 0 / x t 0 ^ 2)) t :=
    ((hasDerivAt_const t μ).div hp_d hp.ne').congr_deriv (by ring)
  refine (hdiv.sqrt (div_pos hμ hp).ne').congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨hp', _, _, _, _, _⟩; rw [hp']
  have hprod : Real.sqrt (x t 0 / μ) * Real.sqrt (μ / x t 0) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hp.le hμ.le)]
    have h1 : x t 0 / μ * (μ / x t 0) = 1 := by field_simp [hμ.ne', hp.ne']
    rw [h1, Real.sqrt_one]
  have hqne : Real.sqrt (μ / x t 0) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hμ hp)).ne'
  have hkey : μ * Real.sqrt (x t 0 / μ) = x t 0 * Real.sqrt (μ / x t 0) := by
    have hsq : Real.sqrt (μ / x t 0) * Real.sqrt (μ / x t 0) = μ / x t 0 :=
      Real.mul_self_sqrt (div_nonneg hμ.le hp.le)
    calc
      μ * Real.sqrt (x t 0 / μ) = (μ / x t 0) * x t 0 * Real.sqrt (x t 0 / μ) := by
          field_simp [hp.ne']
      _ = x t 0 * (Real.sqrt (μ / x t 0) * Real.sqrt (μ / x t 0)) * Real.sqrt (x t 0 / μ) := by
          rw [hsq]; ring
      _ = x t 0 * Real.sqrt (μ / x t 0) * (Real.sqrt (x t 0 / μ) * Real.sqrt (μ / x t 0)) := by ring
      _ = x t 0 * Real.sqrt (μ / x t 0) := by rw [hprod, mul_one]
  field_simp [hp.ne', hw.ne', hqne]
  linear_combination -(a 1 * hkey)

private lemma hasDerivAt_meeRadialFactor_of_meeDynamics {μ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t) (hw : meeW (x t) ≠ 0) :
    HasDerivAt (fun s ↦ x s 1 * Real.sin (x s 5) - x s 2 * Real.cos (x s 5))
      (Real.sqrt (x t 0 / μ) * a 0 +
        Real.sqrt (x t 0 / μ) * (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5)) /
          meeW (x t) * a 1 +
        (meeW (x t) - 1) * (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2)) t := by
  have hf := hasDerivAt_euclideanSpace_coord hx 1
  have hg := hasDerivAt_euclideanSpace_coord hx 2
  have hcomb := (hf.mul (hasDerivAt_sin_coord hx)).sub (hg.mul (hasDerivAt_cos_coord hx))
  refine hcomb.congr_deriv ?_
  rcases meeDynamics_coords μ (x t) a with ⟨_, hf', hg', _, _, hL'⟩
  have hsc := Real.sin_sq_add_cos_sq (x t 5)
  have hwdef : x t 1 * Real.cos (x t 5) + x t 2 * Real.sin (x t 5) = meeW (x t) - 1 := by
    rw [meeW_def]; ring
  rw [hf', hg', hL']
  set ω := Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2
  field_simp [hw]
  linear_combination
    Real.sqrt (x t 0 / μ) * meeW (x t) * a 0 * hsc +
    ω * meeW (x t) * hwdef

/-- **Newtonian two-body + perturbation velocity dynamics**: along any trajectory $x(t)$
satisfying the Gauss variational equations $\dot{x}(t) = A(\mu, x(t)) + B(\mu, x(t)) a$ with
$\mu > 0$, $p(t) > 0$, and $w(x(t)) > 0$, the inertial acceleration satisfies
$\frac{d}{dt} v(\mu, x(t)) = -\frac{\mu}{\|r(x(t))\|^3} r(x(t)) +
\mathrm{meeLVLHToInertial}(x(t), a)$. -/
theorem hasDerivAt_meeVel_of_meeDynamics {μ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (meeDynamics μ (x t) a) t)
    (hμ : 0 < μ) (hp : 0 < x t 0) (hw : 0 < meeW (x t)) :
    HasDerivAt (fun s ↦ meeVel μ (x s))
      (-(μ / ‖meePos (x t)‖ ^ 3) • meePos (x t) + meeLVLHToInertial (x t) a) t := by
  let vr_fn : ℝ → ℝ := fun s ↦
    Real.sqrt (μ / x s 0) * (x s 1 * Real.sin (x s 5) - x s 2 * Real.cos (x s 5))
  let vt_fn : ℝ → ℝ := fun s ↦ Real.sqrt (μ / x s 0) * meeW (x s)
  let vr' : ℝ :=
    -(a 1 / meeW (x t)) * (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5)) +
      Real.sqrt (μ / x t 0) *
        (Real.sqrt (x t 0 / μ) * a 0 +
          Real.sqrt (x t 0 / μ) * (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5)) /
            meeW (x t) * a 1 +
          (meeW (x t) - 1) * (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2))
  let vt' : ℝ :=
    -(a 1 / meeW (x t)) * meeW (x t) +
      Real.sqrt (μ / x t 0) *
        (2 * Real.sqrt (x t 0 / μ) * a 1 -
          (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5)) *
            (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2))
  have heq : (fun s ↦ meeVel μ (x s)) =
      fun s ↦ vr_fn s • meeRadialDir (x s) + vt_fn s • meeTransverseDir (x s) := by
    funext s; rw [meeVel_eq_lvlh, smul_add, smul_smul, smul_smul]
  rw [heq]
  have hvr : HasDerivAt vr_fn vr' t :=
    (hasDerivAt_sqrt_mu_div_p hx hμ hp hw).mul (hasDerivAt_meeRadialFactor_of_meeDynamics hx hw.ne')
  have hvt : HasDerivAt vt_fn vt' t :=
    (hasDerivAt_sqrt_mu_div_p hx hμ hp hw).mul (hasDerivAt_meeW_of_meeDynamics hx hw.ne')
  have hcomb := (hvr.smul (hasDerivAt_meeRadialDir_of_meeDynamics hx hw.ne')).add
    (hvt.smul (hasDerivAt_meeTransverseDir_of_meeDynamics hx hw.ne'))
  refine hcomb.congr_deriv ?_
  have hprod1 : Real.sqrt (μ / x t 0) * Real.sqrt (x t 0 / μ) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hμ.le hp.le)]
    have h1 : μ / x t 0 * (x t 0 / μ) = 1 := by field_simp [hμ.ne', hp.ne']
    rw [h1, Real.sqrt_one]
  have hprod2 : Real.sqrt (μ / x t 0) * Real.sqrt (μ * x t 0) = μ := by
    rw [← Real.sqrt_mul (div_nonneg hμ.le hp.le)]
    have h1 : μ / x t 0 * (μ * x t 0) = μ ^ 2 := by field_simp [hp.ne']
    rw [h1, Real.sqrt_sq hμ.le]
  rw [norm_meePos hp hw, meePos_def, meeRadius_def, meeLVLHToInertial_def]
  have hr_coeff :
      (vr' - vt_fn t * (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2)) =
      -(μ / (x t 0 / meeW (x t)) ^ 3) * (x t 0 / meeW (x t)) + a 0 := by
    dsimp [vr', vt_fn]; field_simp [hp.ne', hw.ne']
    linear_combination (a 0 * meeW (x t) * x t 0 ^ 2 +
      a 1 * (x t 1 * Real.sin (x t 5) - x t 2 * Real.cos (x t 5)) * x t 0 ^ 2) * hprod1 -
      meeW (x t) ^ 3 * hprod2
  have ht_coeff :
      (vr_fn t * (Real.sqrt (μ * x t 0) * (meeW (x t) / x t 0) ^ 2) + vt') = a 1 := by
    dsimp [vr_fn, vt']; have hmul : Real.sqrt (μ / x t 0) * Real.sqrt (x t 0 / μ) = 1 := hprod1
    field_simp [hw.ne']; linear_combination 2 * x t 0 ^ 2 * a 1 * hmul
  have hn_coeff :
      vt_fn t * (Real.sqrt (x t 0 / μ) * a 2 / meeW (x t)) = a 2 := by
    dsimp [vt_fn]; field_simp [hw.ne']; linear_combination a 2 * hprod1
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination meeRadialDir (x t) i * hr_coeff +
    meeTransverseDir (x t) i * ht_coeff + meeNormalDir (x t) i * hn_coeff

end KinematicEquivalence

/-! ### Smoothness on the physical MEE domain -/

section Smoothness

private lemma contDiff_coord (i : Fin 6) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 6) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).contDiff

/-- Smoothness ($C^\infty$) of `Dynamics.meeW` on the entire state space. -/
theorem contDiff_meeW : ContDiff ℝ (⊤ : ℕ∞) meeW :=
  (contDiff_const.add ((contDiff_coord 1).mul (Real.contDiff_cos.comp (contDiff_coord 5)))).add
    ((contDiff_coord 2).mul (Real.contDiff_sin.comp (contDiff_coord 5)))

/-- Smoothness ($C^\infty$) of `Dynamics.meeSSq` on the entire state space. -/
theorem contDiff_meeSSq : ContDiff ℝ (⊤ : ℕ∞) meeSSq :=
  (contDiff_const.add ((contDiff_coord 3).pow 2)).add ((contDiff_coord 4).pow 2)

/-- Smoothness ($C^\infty$) of `Dynamics.meeRadius` on $\{x : x_0 > 0 \wedge w(x) > 0\}$. -/
theorem contDiffOn_meeRadius :
    ContDiffOn ℝ (⊤ : ℕ∞) meeRadius {x | 0 < x 0 ∧ 0 < meeW x} :=
  (contDiff_coord 0).contDiffOn.div contDiff_meeW.contDiffOn fun _ hx ↦ hx.2.ne'

/-- Smoothness ($C^\infty$) of the Keplerian MEE drift field `Dynamics.meeDrift` on the physical
domain $\{x : x_0 > 0 \wedge w(x) > 0\}$ for $\mu > 0$. -/
theorem contDiffOn_meeDrift {μ : ℝ} (hμ : 0 < μ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (meeDrift μ) {x | 0 < x 0 ∧ 0 < meeW x} := by
  let S : Set (EuclideanSpace ℝ (Fin 6)) := {x | 0 < x 0 ∧ 0 < meeW x}
  have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0) S :=
    (contDiff_coord 0).contDiffOn
  have h5 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.sqrt (μ * x 0) * (meeW x / x 0) ^ 2) S :=
    ((contDiffOn_const.mul h0).sqrt fun _ hx ↦ (mul_pos hμ hx.1).ne').mul
      ((contDiff_meeW.contDiffOn.div h0 fun _ hx ↦ hx.1.ne').pow 2)
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 6) ↦
        ![(0 : ℝ), 0, 0, 0, 0, Real.sqrt (μ * x 0) * (meeW x / x 0) ^ 2]) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i <;> first | exact contDiffOn_const | exact h5
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

/-- Entrywise smoothness ($C^\infty$) of the Gauss variational control matrix
`Dynamics.meeControlMatrix` on $\{x : x_0 > 0 \wedge w(x) > 0\}$ for $\mu > 0$. -/
theorem contDiffOn_meeControlMatrix_entry {μ : ℝ} (hμ : 0 < μ) (i : Fin 6) (j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ meeControlMatrix μ x i j) {x | 0 < x 0 ∧ 0 < meeW x} := by
  let S : Set (EuclideanSpace ℝ (Fin 6)) := {x | 0 < x 0 ∧ 0 < meeW x}
  have hc_coord : ∀ k : Fin 6,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 6) ↦ x k) S :=
    fun k ↦ (contDiff_coord k).contDiffOn
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.cos (x 5)) S :=
    Real.contDiff_cos.comp_contDiffOn (hc_coord 5)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.sin (x 5)) S :=
    Real.contDiff_sin.comp_contDiffOn (hc_coord 5)
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) meeW S := contDiff_meeW.contDiffOn
  have hs2 : ContDiffOn ℝ (⊤ : ℕ∞) meeSSq S := contDiff_meeSSq.contDiffOn
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.sqrt (x 0 / μ)) S :=
    ((hc_coord 0).div contDiffOn_const fun _ _ ↦ hμ.ne').sqrt fun _ hx ↦ (div_pos hx.1 hμ).ne'
  have hhk : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 3 * Real.sin (x 5) - x 4 * Real.cos (x 5)) S :=
    ((hc_coord 3).mul hs).sub ((hc_coord 4).mul hc)
  have hwne : ∀ x ∈ S, meeW x ≠ 0 := fun _ hx ↦ hx.2.ne'
  have h2wne : ∀ x ∈ S, 2 * meeW x ≠ 0 := fun _ hx ↦ mul_ne_zero two_ne_zero hx.2.ne'
  fin_cases i <;> fin_cases j <;> simp only [meeControlMatrix_apply] <;> try exact contDiffOn_const
  · exact hq.mul ((contDiffOn_const.mul (hc_coord 0)).div hw hwne)
  · exact hq.mul hs
  · exact (hq.mul (((hw.add contDiffOn_const).mul hc).add (hc_coord 1))).div hw hwne
  · exact ((hq.mul ((hc_coord 2).div hw hwne)).mul hhk).neg
  · exact (hq.mul hc).neg
  · exact (hq.mul (((hw.add contDiffOn_const).mul hs).add (hc_coord 2))).div hw hwne
  · exact (hq.mul ((hc_coord 1).div hw hwne)).mul hhk
  · exact (hq.mul (hs2.div (contDiffOn_const.mul hw) h2wne)).mul hc
  · exact (hq.mul (hs2.div (contDiffOn_const.mul hw) h2wne)).mul hs
  · exact (hq.mul hhk).div hw hwne

end Smoothness

/-! ### Circular equatorial orbit witness (nonsingularity at $e = 0, i = 0$) -/

section CircularOrbitWitness

/-- Explicit circular equatorial Keplerian orbit of radius $R$, gravitational parameter $\mu$,
and initial true longitude $L_0$ in Modified Equinoctial Orbital Elements:
$x(t) = (R, 0, 0, 0, 0, L_0 + \sqrt{\mu / R^3}\, t)^T$. -/
noncomputable def meeCircularOrbit (μ R L₀ t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![R, 0, 0, 0, 0, L₀ + Real.sqrt (μ / R ^ 3) * t]

/-- Definitional characterization of `Dynamics.meeCircularOrbit`. -/
theorem meeCircularOrbit_def (μ R L₀ t : ℝ) :
    meeCircularOrbit μ R L₀ t =
      WithLp.toLp 2 ![R, 0, 0, 0, 0, L₀ + Real.sqrt (μ / R ^ 3) * t] := rfl

@[simp, grind =]
lemma meeCircularOrbit_apply (μ R L₀ t : ℝ) (i : Fin 6) :
    meeCircularOrbit μ R L₀ t i =
      ![R, 0, 0, 0, 0, L₀ + Real.sqrt (μ / R ^ 3) * t] i := rfl

@[simp]
lemma meeW_meeCircularOrbit (μ R L₀ t : ℝ) : meeW (meeCircularOrbit μ R L₀ t) = 1 := by
  simp [meeCircularOrbit_def]

@[simp]
lemma meeSSq_meeCircularOrbit (μ R L₀ t : ℝ) : meeSSq (meeCircularOrbit μ R L₀ t) = 1 := by
  simp [meeCircularOrbit_def]

@[simp]
lemma meeRadius_meeCircularOrbit (μ R L₀ t : ℝ) : meeRadius (meeCircularOrbit μ R L₀ t) = R := by
  simp [meeCircularOrbit_def]

/-- Exact unperturbed Gauss variational ODE satisfaction for the circular equatorial orbit
`Dynamics.meeCircularOrbit` whenever $\mu > 0$ and $R > 0$. -/
theorem hasDerivAt_meeCircularOrbit {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (L₀ t : ℝ) :
    HasDerivAt (meeCircularOrbit μ R L₀) (meeDynamics μ (meeCircularOrbit μ R L₀ t) 0) t := by
  rw [meeDynamics_zero]
  apply hasDerivAt_euclideanSpace_of_coord
  intro i; fin_cases i
  · simpa [meeDrift_apply, meeCircularOrbit_apply] using hasDerivAt_const t R
  · simpa [meeDrift_apply, meeCircularOrbit_apply] using hasDerivAt_const t (0 : ℝ)
  · simpa [meeDrift_apply, meeCircularOrbit_apply] using hasDerivAt_const t (0 : ℝ)
  · simpa [meeDrift_apply, meeCircularOrbit_apply] using hasDerivAt_const t (0 : ℝ)
  · simpa [meeDrift_apply, meeCircularOrbit_apply] using hasDerivAt_const t (0 : ℝ)
  · have hlin : HasDerivAt (fun s ↦ L₀ + Real.sqrt (μ / R ^ 3) * s) (Real.sqrt (μ / R ^ 3)) t :=
      ((hasDerivAt_const t L₀).add ((hasDerivAt_id t).const_mul _)).congr_deriv (by ring)
    refine hlin.congr_deriv ?_
    simp only [meeDrift_apply, meeCircularOrbit_apply, meeW_meeCircularOrbit, Matrix.cons_val_zero]
    change Real.sqrt (μ / R ^ 3) = Real.sqrt (μ * R) * (1 / R) ^ 2
    have hR2 : (1 / R) ^ 2 = Real.sqrt (1 / R ^ 4) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsq : R ^ 4 = (R ^ 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (sq_nonneg R)]; ring
    rw [hR2, ← Real.sqrt_mul (mul_nonneg hμ.le hR.le)]; congr 1; field_simp [hR.ne']

/-- Closed-form Cartesian position along `Dynamics.meeCircularOrbit`:
$(R \cos(L_0 + \omega t),\, R \sin(L_0 + \omega t),\, 0)^T$ with $\omega = \sqrt{\mu / R^3}$. -/
theorem meePos_meeCircularOrbit (μ R L₀ t : ℝ) :
    meePos (meeCircularOrbit μ R L₀ t) =
      WithLp.toLp 2 ![R * Real.cos (L₀ + Real.sqrt (μ / R ^ 3) * t),
        R * Real.sin (L₀ + Real.sqrt (μ / R ^ 3) * t), 0] := by
  ext i; fin_cases i <;>
    simp [meePos_def, meeRadialDir_def, meeFrameF_apply, meeFrameG_apply, meeCircularOrbit_apply]

/-- Closed-form Cartesian velocity along `Dynamics.meeCircularOrbit`:
$(-\sqrt{\mu / R}\sin(L_0 + \omega t),\, \sqrt{\mu / R}\cos(L_0 + \omega t),\, 0)^T$. -/
theorem meeVel_meeCircularOrbit (μ R L₀ t : ℝ) :
    meeVel μ (meeCircularOrbit μ R L₀ t) =
      WithLp.toLp 2 ![-(Real.sqrt (μ / R) * Real.sin (L₀ + Real.sqrt (μ / R ^ 3) * t)),
        Real.sqrt (μ / R) * Real.cos (L₀ + Real.sqrt (μ / R ^ 3) * t), 0] := by
  ext i; fin_cases i <;>
    simp [meeVel_def, meeFrameF_apply, meeFrameG_apply, meeCircularOrbit_apply]

/-- Concrete nonsingularity witness at $e = 0$ and $i = 0$ ($\mu = 1$, $R = 1$, $L_0 = 0$):
`Dynamics.meeCircularOrbit` simultaneously solves the Gauss variational ODE, satisfies the
Newtonian two-body equations of motion, has full control column rank $3$, and achieves unit
radius and speed with zero eccentricity vector. -/
theorem witness_meeCircularOrbit_newtonian (t : ℝ) :
    HasDerivAt (meeCircularOrbit 1 1 0) (meeDynamics 1 (meeCircularOrbit 1 1 0 t) 0) t ∧
    HasDerivAt (fun s ↦ meePos (meeCircularOrbit 1 1 0 s)) (meeVel 1 (meeCircularOrbit 1 1 0 t)) t ∧
    HasDerivAt (fun s ↦ meeVel 1 (meeCircularOrbit 1 1 0 s))
      (-(1 / ‖meePos (meeCircularOrbit 1 1 0 t)‖ ^ 3) • meePos (meeCircularOrbit 1 1 0 t)) t ∧
    (meeControlMatrix 1 (meeCircularOrbit 1 1 0 t)).rank = 3 := by
  have hode := hasDerivAt_meeCircularOrbit zero_lt_one zero_lt_one 0 t
  have hp : (0 : ℝ) < meeCircularOrbit 1 1 0 t 0 := by simp [meeCircularOrbit_apply]
  have hw : (0 : ℝ) < meeW (meeCircularOrbit 1 1 0 t) := by simp
  have hpos := hasDerivAt_meePos_of_meeDynamics hode zero_lt_one hp hw
  have hvel := hasDerivAt_meeVel_of_meeDynamics hode zero_lt_one hp hw
  rw [meeLVLHToInertial_zero, add_zero] at hvel
  exact ⟨hode, hpos, hvel, rank_meeControlMatrix zero_lt_one hp hw.ne'⟩

end CircularOrbitWitness

end Dynamics
