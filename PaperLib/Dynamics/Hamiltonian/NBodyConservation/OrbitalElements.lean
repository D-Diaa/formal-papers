module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import PaperLib.Dynamics.RigidBody.FrameMotion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Classical Two-Body Orbital Elements and Keplerian Invariants

Coordinate-level and vector-analytic theory of the Newtonian two-body problem
$\ddot{r} = -(\mu / \|r\|^3)\,r$ on $\mathbb{R}^3$ (`Fin 3 → ℝ`), reusing
`EuclideanSpace ℝ (Fin 3)` (`EuclideanSpace.equiv (Fin 3) ℝ`), `TauCeti.keplerPeriapsisRadius`,
`TauCeti.keplerApoapsisRadius`, `TauCeti.crossProductMatrix`, `crossProduct` (`⨯₃`), `dotProduct`
(`⬝ᵥ`), and the differentiation lemmas `Dynamics.hasDerivAt_cross` and
`Dynamics.hasDerivAt_dotProduct` from `PaperLib.Dynamics.RigidBody.FrameMotion`:

1. **Euclidean 3-vector norm, `EuclideanSpace` bridges, and triple-product identities**:
   `PaperLib.Dynamics.vec3NormSq`, `PaperLib.Dynamics.vecNorm`, bridges to
   `EuclideanSpace ℝ (Fin 3)` (`PaperLib.Dynamics.vecNorm_eq_euclideanSpace_norm`,
   `PaperLib.Dynamics.vec3NormSq_eq_euclideanSpace_norm_sq`,
   `PaperLib.Dynamics.dotProduct_eq_euclideanSpace_inner`,
   `PaperLib.Dynamics.twoBodyAccel_euclideanSpace_eq`,
   `PaperLib.Dynamics.specificOrbitalEnergy_euclideanSpace_eq`), derivatives
   `PaperLib.Dynamics.hasDerivAt_vecNorm` and `PaperLib.Dynamics.hasDerivAt_inv_vecNorm`, the
   BAC–CAB identity `PaperLib.Dynamics.cross_cross_eq`, Lagrange's identity
   `PaperLib.Dynamics.dot_cross_normSq_sq`, and the guarded Cauchy–Schwarz quotient bound
   `PaperLib.Dynamics.abs_dotProduct_div_vecNorm_le_one`.
2. **Two-body ODE and classical invariants**: `PaperLib.Dynamics.twoBodyAccel`,
   `PaperLib.Dynamics.IsTwoBodySolOn`, specific angular momentum
   `PaperLib.Dynamics.specificAngularMomentum`, specific orbital energy
   `PaperLib.Dynamics.specificOrbitalEnergy`, Laplace–Runge–Lenz eccentricity vector
   `PaperLib.Dynamics.eccentricityVector`, scalar eccentricity
   `PaperLib.Dynamics.keplerEccentricity`, and vis-viva semi-major axis
   `PaperLib.Dynamics.visVivaSemiMajorAxis`.
3. **Conservation laws and Keplerian identities**: constancy of $h$, $\mathcal{E}$, $e$, $\|e\|$,
   and $a$ along any `PaperLib.Dynamics.IsTwoBodySolOn` on an order-connected set
   $I \subseteq \mathbb{R}$, orthogonality $e \cdot h = 0$, the energy–angular-momentum eccentricity
   identity $\mu^2(\|e\|^2 - 1) = 2\mathcal{E}\|h\|^2$, boundedness $\|e\| < 1$ for
   $\mathcal{E} < 0$, the vis-viva equation, the conic orbit equation
   $\|r\| + r \cdot e = \|h\|^2 / \mu$, and explicit identifications with
   `TauCeti.keplerPeriapsisRadius` / `TauCeti.keplerApoapsisRadius`.
4. **Classical orbital elements `(a, e, i, ω, Ω, θ)`**:
   `PaperLib.Dynamics.ClassicalOrbitalElements`, `PaperLib.Dynamics.nodeVector`,
   `PaperLib.Dynamics.inclinationOf`, `PaperLib.Dynamics.raanOf`,
   `PaperLib.Dynamics.argPeriapsisOf`, `PaperLib.Dynamics.trueAnomalyOf`, and
   `PaperLib.Dynamics.orbitalElementsOfState`, with unconditional principal angle range bounds
   $i \in [0, \pi]$, $\Omega, \omega, \theta \in [0, 2\pi)$ and conservation of
   $(a, \|e\|, i, \Omega, \omega)$.
5. **Witnesses**: rotating circular equatorial Kepler orbit
   `PaperLib.Dynamics.circularEquatorialPos` / `PaperLib.Dynamics.circularEquatorialVel` ($e = 0$,
   $a = r_0$, $i = 0$) and an inclined elliptical state witness ($0 < e < 1$, $0 < i < \pi / 2$).

## Main declarations

- `PaperLib.Dynamics.vec3NormSq`, `PaperLib.Dynamics.vecNorm`,
  `PaperLib.Dynamics.vecNorm_nonneg`, `PaperLib.Dynamics.vecNorm_sq`,
  `PaperLib.Dynamics.vecNorm_eq_euclideanSpace_norm`,
  `PaperLib.Dynamics.vec3NormSq_eq_euclideanSpace_norm_sq`,
  `PaperLib.Dynamics.dotProduct_eq_euclideanSpace_inner`,
  `PaperLib.Dynamics.vecNorm_eq_zero_iff`, `PaperLib.Dynamics.vecNorm_pos_iff`,
  `PaperLib.Dynamics.hasDerivAt_vecNorm`, `PaperLib.Dynamics.hasDerivAt_inv_vecNorm`,
  `PaperLib.Dynamics.cross_cross_eq`, `PaperLib.Dynamics.dot_cross_normSq_sq`,
  `PaperLib.Dynamics.abs_dotProduct_le_vecNorm_mul`,
  `PaperLib.Dynamics.abs_dotProduct_div_vecNorm_le_one`
- `PaperLib.Dynamics.twoBodyAccel`, `PaperLib.Dynamics.twoBodyAccel_euclideanSpace_eq`,
  `PaperLib.Dynamics.IsTwoBodySolOn`, `PaperLib.Dynamics.specificAngularMomentum`,
  `PaperLib.Dynamics.specificAngularMomentum_eq_crossProductMatrix_mulVec`,
  `PaperLib.Dynamics.specificOrbitalEnergy`,
  `PaperLib.Dynamics.specificOrbitalEnergy_euclideanSpace_eq`,
  `PaperLib.Dynamics.eccentricityVector`, `PaperLib.Dynamics.keplerEccentricity`,
  `PaperLib.Dynamics.visVivaSemiMajorAxis`
- `PaperLib.Dynamics.hasDerivAt_specificAngularMomentum`,
  `PaperLib.Dynamics.specificAngularMomentum_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.hasDerivAt_specificOrbitalEnergy`,
  `PaperLib.Dynamics.specificOrbitalEnergy_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.hasDerivAt_eccentricityVector`,
  `PaperLib.Dynamics.eccentricityVector_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.keplerEccentricity_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.visVivaSemiMajorAxis_eq_of_isTwoBodySolOn`
- `PaperLib.Dynamics.eccentricityVector_dot_specificAngularMomentum`,
  `PaperLib.Dynamics.keplerEccentricity_sq_sub_one_eq`,
  `PaperLib.Dynamics.keplerEccentricity_lt_one_of_energy_neg`, `PaperLib.Dynamics.visViva_eq`,
  `PaperLib.Dynamics.conic_orbit_equation`, `PaperLib.Dynamics.keplerPeriapsisRadius_eq`,
  `PaperLib.Dynamics.keplerApoapsisRadius_eq`,
  `PaperLib.Dynamics.kepler_turningRadii_sum_eq_two_mul_semiMajorAxis`,
  `PaperLib.Dynamics.kepler_turningRadii_mul_eq`,
  `PaperLib.Dynamics.vecNorm_mem_kepler_turningRadii_Icc`
- `PaperLib.Dynamics.ClassicalOrbitalElements`, `PaperLib.Dynamics.nodeVector`,
  `PaperLib.Dynamics.inclinationOf`, `PaperLib.Dynamics.raanOf`,
  `PaperLib.Dynamics.argPeriapsisOf`, `PaperLib.Dynamics.trueAnomalyOf`,
  `PaperLib.Dynamics.orbitalElementsOfState`, `PaperLib.Dynamics.inclinationOf_mem_Icc`,
  `PaperLib.Dynamics.raanOf_mem_Ico`, `PaperLib.Dynamics.argPeriapsisOf_mem_Ico`,
  `PaperLib.Dynamics.trueAnomalyOf_mem_Ico`,
  `PaperLib.Dynamics.inclinationOf_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.raanOf_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.argPeriapsisOf_eq_of_isTwoBodySolOn`,
  `PaperLib.Dynamics.orbitalElementsOfState_conserved_of_isTwoBodySolOn`
- `PaperLib.Dynamics.circularEquatorialPos`, `PaperLib.Dynamics.circularEquatorialVel`,
  `PaperLib.Dynamics.isTwoBodySolOn_circularEquatorial`,
  `PaperLib.Dynamics.keplerEccentricity_circularEquatorial_eq_zero`,
  `PaperLib.Dynamics.visVivaSemiMajorAxis_circularEquatorial_eq`,
  `PaperLib.Dynamics.inclinationOf_circularEquatorial_eq_zero`

## References

- Bruno Cordani, *The Kepler Problem*, Birkhäuser Basel, 2003, `doi:10.1007/978-3-0348-8051-0`.
- Dino Boccaletti and Giuseppe Pucacco, *Theory of Orbits: Volume 1: Integrable Systems and
  Non-perturbative Methods*, Springer Berlin Heidelberg, 1996.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer New York, 1989,
  `doi:10.1007/978-1-4757-2063-1`.
- Kenneth R. Meyer and Daniel C. Offin, *Introduction to Hamiltonian Dynamical Systems and the
  N-Body Problem*, Springer International Publishing, 2017, `doi:10.1007/978-3-319-53691-0`.
- Carl Ludwig Siegel and Jürgen K. Moser, *Lectures on Celestial Mechanics*, Springer Berlin
  Heidelberg, 1971, `doi:10.1007/978-3-642-87284-6`.
-/

public section

namespace PaperLib.Dynamics

open Matrix
open scoped Matrix
open _root_.Dynamics

/-! ### 1. Euclidean 3-vector norm, derivatives, and triple-product identities -/

section VectorNormAndCross

/-- Squared Euclidean norm `v ⬝ᵥ v` of a 3-vector `v : Fin 3 → ℝ`. -/
@[expose] def vec3NormSq (v : Fin 3 → ℝ) : ℝ := v ⬝ᵥ v

theorem vec3NormSq_def (v : Fin 3 → ℝ) : vec3NormSq v = v ⬝ᵥ v := rfl

@[simp, grind =] theorem vec3NormSq_apply (v : Fin 3 → ℝ) : vec3NormSq v = v ⬝ᵥ v := rfl

/-- The squared Euclidean norm is nonnegative. -/
theorem vec3NormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3NormSq v :=
  Matrix.dotProduct_self_nonneg v

/-- `vec3NormSq v = 0` iff `v = 0`. -/
theorem vec3NormSq_eq_zero_iff (v : Fin 3 → ℝ) : vec3NormSq v = 0 ↔ v = 0 :=
  dotProduct_self_eq_zero

/-- `0 < vec3NormSq v` iff `v ≠ 0`. -/
theorem vec3NormSq_pos_iff (v : Fin 3 → ℝ) : 0 < vec3NormSq v ↔ v ≠ 0 := by
  rw [← not_iff_not, not_lt, le_iff_lt_or_eq]
  simp only [not_ne_iff, not_lt_of_ge (vec3NormSq_nonneg v), false_or, vec3NormSq_eq_zero_iff]

/-- Euclidean norm `Real.sqrt (v ⬝ᵥ v)` of a 3-vector `v : Fin 3 → ℝ`. -/
@[expose] noncomputable def vecNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

theorem vecNorm_def (v : Fin 3 → ℝ) : vecNorm v = Real.sqrt (v ⬝ᵥ v) := rfl

@[simp, grind =] theorem vecNorm_apply (v : Fin 3 → ℝ) : vecNorm v = Real.sqrt (v ⬝ᵥ v) := rfl

/-- The Euclidean norm `vecNorm v` is nonnegative. -/
theorem vecNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

/-- Squaring `vecNorm v` recovers the dot product `v ⬝ᵥ v`. -/
theorem vecNorm_sq (v : Fin 3 → ℝ) : vecNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Matrix.dotProduct_self_nonneg v)

/-- `vecNorm v = 0` iff `v = 0`. -/
theorem vecNorm_eq_zero_iff (v : Fin 3 → ℝ) : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm_def, Real.sqrt_eq_zero (Matrix.dotProduct_self_nonneg v), dotProduct_self_eq_zero]

/-- `0 < vecNorm v` iff `v ≠ 0`. -/
theorem vecNorm_pos_iff (v : Fin 3 → ℝ) : 0 < vecNorm v ↔ v ≠ 0 := by
  rw [vecNorm_def, Real.sqrt_pos, ← vec3NormSq_def, vec3NormSq_pos_iff]

/-- Scaling a vector scales its Euclidean norm by `|c|`. -/
theorem vecNorm_smul (c : ℝ) (v : Fin 3 → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  rw [vecNorm_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← vecNorm_def]

/-- Bridge identifying `dotProduct` with the inner product on `EuclideanSpace ℝ (Fin 3)`. -/
theorem dotProduct_eq_euclideanSpace_inner (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v =
      inner ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm u)
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Bridge identifying `PaperLib.Dynamics.vecNorm` with the canonical norm on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem vecNorm_eq_euclideanSpace_norm (v : Fin 3 → ℝ) :
    vecNorm v = ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm v‖ := by
  have hsq : v ⬝ᵥ v = ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm v‖ ^ 2 := by
    rw [dotProduct_eq_euclideanSpace_inner, real_inner_self_eq_norm_sq]
  rw [vecNorm_def, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Bridge identifying `PaperLib.Dynamics.vec3NormSq` with `‖·‖ ^ 2` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem vec3NormSq_eq_euclideanSpace_norm_sq (v : Fin 3 → ℝ) :
    vec3NormSq v = ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm v‖ ^ 2 := by
  rw [← vecNorm_eq_euclideanSpace_norm, vecNorm_sq, vec3NormSq_def]

/-- BAC–CAB vector triple product identity:
`a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c`. -/
theorem cross_cross_eq (a b c : Fin 3 → ℝ) :
    a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm a b]

/-- Lagrange's norm-squared identity for the cross product:
`(r ⨯₃ v) ⬝ᵥ (r ⨯₃ v) = (r ⬝ᵥ r) * (v ⬝ᵥ v) - (r ⬝ᵥ v) ^ 2`. -/
theorem dot_cross_normSq_sq (r v : Fin 3 → ℝ) :
    (r ⨯₃ v) ⬝ᵥ (r ⨯₃ v) = (r ⬝ᵥ r) * (v ⬝ᵥ v) - (r ⬝ᵥ v) ^ 2 := by
  rw [cross_dot_cross, dotProduct_comm v r, sq]

/-- Cauchy–Schwarz inequality for `Fin 3 → ℝ`: `|u ⬝ᵥ v| ≤ vecNorm u * vecNorm v`. -/
theorem abs_dotProduct_le_vecNorm_mul (u v : Fin 3 → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hlag : 0 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
    rw [← dot_cross_normSq_sq]; exact Matrix.dotProduct_self_nonneg _
  have hsq : |u ⬝ᵥ v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]; linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))).2

/-- Guarded Cauchy–Schwarz cosine bound: `|u ⬝ᵥ v / (vecNorm u * vecNorm v)| ≤ 1` for all
`u, v : Fin 3 → ℝ` (including zero vectors under Lean's `/ 0 = 0` convention). -/
theorem abs_dotProduct_div_vecNorm_le_one (u v : Fin 3 → ℝ) :
    |u ⬝ᵥ v / (vecNorm u * vecNorm v)| ≤ 1 := by
  by_cases h : vecNorm u * vecNorm v = 0
  · rw [h, div_zero, abs_zero]; exact zero_le_one
  · have hpos : 0 < vecNorm u * vecNorm v :=
      lt_of_le_of_ne (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_dotProduct_le_vecNorm_mul u v

/-- Derivative of the Euclidean norm `s ↦ vecNorm (r s)` at `t` when `r t ≠ 0`. -/
theorem hasDerivAt_vecNorm {r : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hr0 : r t ≠ 0) (hr : HasDerivAt r v t) :
    HasDerivAt (fun s ↦ vecNorm (r s)) ((r t ⬝ᵥ v) / vecNorm (r t)) t := by
  have hdot : HasDerivAt (fun s ↦ r s ⬝ᵥ r s) (2 * (r t ⬝ᵥ v)) t :=
    (hasDerivAt_dotProduct hr hr).congr_deriv (by rw [dotProduct_comm v (r t), two_mul])
  have hn0 : vecNorm (r t) ≠ 0 := (vecNorm_pos_iff (r t)).mpr hr0 |>.ne'
  refine (hdot.sqrt (mt dotProduct_self_eq_zero.mp hr0)).congr_deriv ?_
  rw [← vecNorm_def]; field_simp

/-- Derivative of the reciprocal Euclidean distance `s ↦ (vecNorm (r s))⁻¹` at `t` when
`r t ≠ 0`. -/
theorem hasDerivAt_inv_vecNorm {r : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hr0 : r t ≠ 0) (hr : HasDerivAt r v t) :
    HasDerivAt (fun s ↦ (vecNorm (r s))⁻¹) (-(r t ⬝ᵥ v) / vecNorm (r t) ^ 3) t := by
  have hn0 : vecNorm (r t) ≠ 0 := (vecNorm_pos_iff (r t)).mpr hr0 |>.ne'
  refine ((hasDerivAt_vecNorm hr0 hr).inv hn0).congr_deriv ?_; field_simp

end VectorNormAndCross

/-! ### 2. Two-body gravitational ODE and classical invariants -/

section TwoBodyAndInvariants

/-- Newtonian two-body gravitational acceleration `-(μ / ‖r‖ ^ 3) • r` on `Fin 3 → ℝ`. -/
@[expose] noncomputable def twoBodyAccel (μ : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(μ / vecNorm r ^ 3)) • r

theorem twoBodyAccel_def (μ : ℝ) (r : Fin 3 → ℝ) :
    twoBodyAccel μ r = (-(μ / vecNorm r ^ 3)) • r := rfl

@[simp, grind =] theorem twoBodyAccel_apply (μ : ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    twoBodyAccel μ r i = -(μ / vecNorm r ^ 3) * r i := rfl

/-- Expressing `PaperLib.Dynamics.twoBodyAccel` via the canonical
`EuclideanSpace ℝ (Fin 3)` norm. -/
theorem twoBodyAccel_euclideanSpace_eq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    twoBodyAccel μ (EuclideanSpace.equiv (Fin 3) ℝ r) =
      (-(μ / ‖r‖ ^ 3)) • (EuclideanSpace.equiv (Fin 3) ℝ r) := by
  rw [twoBodyAccel_def, vecNorm_eq_euclideanSpace_norm]
  simp

/-- Two-body gravitational acceleration is radial, so `r ⨯₃ twoBodyAccel μ r = 0`. -/
theorem cross_twoBodyAccel_self (μ : ℝ) (r : Fin 3 → ℝ) : r ⨯₃ twoBodyAccel μ r = 0 := by
  rw [twoBodyAccel_def, map_smul, cross_self, smul_zero]

/-- Solution predicate for the two-body problem on `S ⊆ ℝ`: at every `t ∈ S`, `r t ≠ 0`,
`r'(t) = v(t)`, and `v'(t) = twoBodyAccel μ (r t)`. -/
@[expose] def IsTwoBodySolOn (S : Set ℝ) (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ S, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (twoBodyAccel μ (r t)) t

theorem isTwoBodySolOn_def (S : Set ℝ) (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) :
    IsTwoBodySolOn S μ r v =
      (∀ t ∈ S, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (twoBodyAccel μ (r t)) t) := rfl

@[grind =] theorem isTwoBodySolOn_iff {S : Set ℝ} {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} :
    IsTwoBodySolOn S μ r v ↔
      ∀ t ∈ S, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (twoBodyAccel μ (r t)) t := Iff.rfl

/-- Specific angular momentum `h = r ⨯₃ v`. -/
@[expose] def specificAngularMomentum (r v : Fin 3 → ℝ) : Fin 3 → ℝ := r ⨯₃ v

theorem specificAngularMomentum_def (r v : Fin 3 → ℝ) :
    specificAngularMomentum r v = r ⨯₃ v := rfl

@[simp, grind =] theorem specificAngularMomentum_apply (r v : Fin 3 → ℝ) (i : Fin 3) :
    specificAngularMomentum r v i = (r ⨯₃ v) i := rfl

/-- Hat-matrix representation `specificAngularMomentum r v = r^ *ᵥ v`. -/
theorem specificAngularMomentum_eq_crossProductMatrix_mulVec (r v : Fin 3 → ℝ) :
    specificAngularMomentum r v = TauCeti.crossProductMatrix ℝ r *ᵥ v := by
  rw [specificAngularMomentum_def, TauCeti.crossProductMatrix_mulVec]

/-- Specific orbital energy `ε = (v ⬝ᵥ v) / 2 - μ / vecNorm r`. -/
@[expose] noncomputable def specificOrbitalEnergy (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  (v ⬝ᵥ v) / 2 - μ / vecNorm r

theorem specificOrbitalEnergy_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    specificOrbitalEnergy μ r v = (v ⬝ᵥ v) / 2 - μ / vecNorm r := rfl

@[simp, grind =] theorem specificOrbitalEnergy_apply (μ : ℝ) (r v : Fin 3 → ℝ) :
    specificOrbitalEnergy μ r v = (v ⬝ᵥ v) / 2 - μ / vecNorm r := rfl

/-- Expressing `PaperLib.Dynamics.specificOrbitalEnergy` in terms of
`EuclideanSpace ℝ (Fin 3)` norms. -/
theorem specificOrbitalEnergy_euclideanSpace_eq (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    specificOrbitalEnergy μ (EuclideanSpace.equiv (Fin 3) ℝ r)
        (EuclideanSpace.equiv (Fin 3) ℝ v) =
      ‖v‖ ^ 2 / 2 - μ / ‖r‖ := by
  rw [specificOrbitalEnergy_def, vecNorm_eq_euclideanSpace_norm, ← vec3NormSq_apply,
    vec3NormSq_eq_euclideanSpace_norm_sq]
  simp

/-- Laplace–Runge–Lenz eccentricity vector
`e = μ⁻¹ • (v ⨯₃ (r ⨯₃ v)) - (vecNorm r)⁻¹ • r`. -/
@[expose] noncomputable def eccentricityVector (μ : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  μ⁻¹ • (v ⨯₃ (r ⨯₃ v)) - (vecNorm r)⁻¹ • r

theorem eccentricityVector_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    eccentricityVector μ r v = μ⁻¹ • (v ⨯₃ (r ⨯₃ v)) - (vecNorm r)⁻¹ • r := rfl

@[simp, grind =] theorem eccentricityVector_apply (μ : ℝ) (r v : Fin 3 → ℝ) (i : Fin 3) :
    eccentricityVector μ r v i = μ⁻¹ * (v ⨯₃ (r ⨯₃ v)) i - (vecNorm r)⁻¹ * r i := rfl

/-- BAC–CAB expansion of `PaperLib.Dynamics.eccentricityVector`:
`e = (μ⁻¹ * (v ⬝ᵥ v) - (vecNorm r)⁻¹) • r - (μ⁻¹ * (r ⬝ᵥ v)) • v`. -/
theorem eccentricityVector_eq_smul_sub (μ : ℝ) (r v : Fin 3 → ℝ) :
    eccentricityVector μ r v =
      (μ⁻¹ * (v ⬝ᵥ v) - (vecNorm r)⁻¹) • r - (μ⁻¹ * (r ⬝ᵥ v)) • v := by
  rw [eccentricityVector_def, cross_cross_eq, smul_sub, smul_smul, smul_smul, dotProduct_comm v r,
    sub_smul, sub_right_comm]

/-- Scalar eccentricity `e = vecNorm (eccentricityVector μ r v)`. -/
@[expose] noncomputable def keplerEccentricity (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  vecNorm (eccentricityVector μ r v)

theorem keplerEccentricity_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    keplerEccentricity μ r v = vecNorm (eccentricityVector μ r v) := rfl

@[simp, grind =] theorem keplerEccentricity_apply (μ : ℝ) (r v : Fin 3 → ℝ) :
    keplerEccentricity μ r v = vecNorm (eccentricityVector μ r v) := rfl

/-- Scalar eccentricity is always nonnegative. -/
theorem keplerEccentricity_nonneg (μ : ℝ) (r v : Fin 3 → ℝ) : 0 ≤ keplerEccentricity μ r v :=
  vecNorm_nonneg _

/-- Vis-viva semi-major axis `a = -μ / (2 * specificOrbitalEnergy μ r v)`. -/
@[expose] noncomputable def visVivaSemiMajorAxis (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  -μ / (2 * specificOrbitalEnergy μ r v)

theorem visVivaSemiMajorAxis_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    visVivaSemiMajorAxis μ r v = -μ / (2 * specificOrbitalEnergy μ r v) := rfl

@[simp, grind =] theorem visVivaSemiMajorAxis_apply (μ : ℝ) (r v : Fin 3 → ℝ) :
    visVivaSemiMajorAxis μ r v = -μ / (2 * specificOrbitalEnergy μ r v) := rfl

end TwoBodyAndInvariants

/-! ### 3. Conservation laws along two-body trajectories -/

section ConservationLaws

private lemma eq_of_hasDerivAt_zero_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ τ ∈ I, HasDerivAt f 0 τ)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f t = f s := by
  have hle_eq : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → f b = f a := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hf τ (hsub hτ)).hasDerivWithinAt)
      (fun _ _ ↦ by rw [norm_zero])
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rcases le_total s t with hst | hts
  · exact hle_eq hs ht hst
  · exact (hle_eq ht hs hts).symm

/-- Along a two-body solution at `t ∈ I`, the specific angular momentum has derivative `0`. -/
theorem hasDerivAt_specificAngularMomentum {I : Set ℝ} {μ : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hsol : IsTwoBodySolOn I μ r v) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ specificAngularMomentum (r s) (v s)) 0 t := by
  obtain ⟨_, hr, hv⟩ := hsol t ht
  refine (hasDerivAt_cross hr hv).congr_deriv ?_
  rw [cross_self, zero_add, cross_twoBodyAccel_self]

/-- **Conservation of specific angular momentum** along `IsTwoBodySolOn I μ r v` on any
order-connected set `I ⊆ ℝ`. -/
theorem specificAngularMomentum_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    specificAngularMomentum (r t) (v t) = specificAngularMomentum (r s) (v s) :=
  eq_of_hasDerivAt_zero_on hI (fun _ hτ ↦ hasDerivAt_specificAngularMomentum hsol hτ) hs ht

/-- Along a two-body solution at `t ∈ I`, the specific orbital energy has derivative `0`. -/
theorem hasDerivAt_specificOrbitalEnergy {I : Set ℝ} {μ : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hsol : IsTwoBodySolOn I μ r v) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ specificOrbitalEnergy μ (r s) (v s)) 0 t := by
  obtain ⟨hr0, hr, hv⟩ := hsol t ht
  have hkin : HasDerivAt (fun s ↦ (v s ⬝ᵥ v s) / 2) (-(μ / vecNorm (r t) ^ 3) * (r t ⬝ᵥ v t))
      t := by
    refine ((hasDerivAt_dotProduct hv hv).div_const 2).congr_deriv ?_
    rw [twoBodyAccel_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (v t) (r t)]
    ring
  have hpot : HasDerivAt (fun s ↦ μ / vecNorm (r s)) (-(μ / vecNorm (r t) ^ 3) * (r t ⬝ᵥ v t))
      t := by
    have hinv := (hasDerivAt_inv_vecNorm hr0 hr).const_mul μ
    refine (hinv.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [div_eq_mul_inv]
    · ring
  simpa only [specificOrbitalEnergy_def, sub_self] using hkin.fun_sub hpot

/-- **Conservation of specific orbital energy** along `IsTwoBodySolOn I μ r v` on any
order-connected set `I ⊆ ℝ`. -/
theorem specificOrbitalEnergy_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    specificOrbitalEnergy μ (r t) (v t) = specificOrbitalEnergy μ (r s) (v s) :=
  eq_of_hasDerivAt_zero_on hI (fun _ hτ ↦ hasDerivAt_specificOrbitalEnergy hsol hτ) hs ht

/-- Along a two-body solution with `μ ≠ 0` at `t ∈ I`, the eccentricity vector has derivative
`0`. -/
theorem hasDerivAt_eccentricityVector {I : Set ℝ} {μ : ℝ} (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ}
    (hsol : IsTwoBodySolOn I μ r v) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ eccentricityVector μ (r s) (v s)) 0 t := by
  obtain ⟨hr0, hr, hv⟩ := hsol t ht
  have hh : HasDerivAt (fun s ↦ r s ⨯₃ v s) 0 t := hasDerivAt_specificAngularMomentum hsol ht
  have hn0 : vecNorm (r t) ≠ 0 := (vecNorm_pos_iff (r t)).mpr hr0 |>.ne'
  have h1 : HasDerivAt (fun s ↦ μ⁻¹ • (v s ⨯₃ (r s ⨯₃ v s)))
      ((-(r t ⬝ᵥ v t) / vecNorm (r t) ^ 3) • r t + (vecNorm (r t))⁻¹ • v t) t := by
    have hcr := (hasDerivAt_cross hv hh).const_smul μ⁻¹
    refine hcr.congr_deriv ?_
    rw [map_zero, add_zero, twoBodyAccel_def, map_smul, LinearMap.smul_apply, cross_cross_eq,
      smul_smul, smul_sub, smul_smul, smul_smul]
    have hA : μ⁻¹ * -(μ / vecNorm (r t) ^ 3) * (r t ⬝ᵥ v t) =
        -(r t ⬝ᵥ v t) / vecNorm (r t) ^ 3 := by field_simp
    have hB : μ⁻¹ * -(μ / vecNorm (r t) ^ 3) * (r t ⬝ᵥ r t) = -(vecNorm (r t))⁻¹ := by
      rw [← vecNorm_sq (r t)]; field_simp
    rw [hA, hB, neg_smul, sub_neg_eq_add]
  have h2 : HasDerivAt (fun s ↦ (vecNorm (r s))⁻¹ • r s)
      ((-(r t ⬝ᵥ v t) / vecNorm (r t) ^ 3) • r t + (vecNorm (r t))⁻¹ • v t) t :=
    ((hasDerivAt_inv_vecNorm hr0 hr).smul hr).congr_deriv (add_comm _ _)
  simpa only [eccentricityVector_def, sub_self] using h1.fun_sub h2

/-- **Conservation of the eccentricity vector** along `IsTwoBodySolOn I μ r v` (`μ ≠ 0`) on any
order-connected set `I ⊆ ℝ`. -/
theorem eccentricityVector_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    eccentricityVector μ (r t) (v t) = eccentricityVector μ (r s) (v s) :=
  eq_of_hasDerivAt_zero_on hI (fun _ hτ ↦ hasDerivAt_eccentricityVector hμ hsol hτ) hs ht

/-- **Conservation of scalar eccentricity** along `IsTwoBodySolOn I μ r v` (`μ ≠ 0`) on any
order-connected set `I ⊆ ℝ`. -/
theorem keplerEccentricity_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    keplerEccentricity μ (r t) (v t) = keplerEccentricity μ (r s) (v s) := by
  rw [keplerEccentricity_def, eccentricityVector_eq_of_isTwoBodySolOn hI hμ hsol hs ht,
    keplerEccentricity_def]

/-- **Conservation of the vis-viva semi-major axis** along `IsTwoBodySolOn I μ r v` on any
order-connected set `I ⊆ ℝ`. -/
theorem visVivaSemiMajorAxis_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    visVivaSemiMajorAxis μ (r t) (v t) = visVivaSemiMajorAxis μ (r s) (v s) := by
  rw [visVivaSemiMajorAxis_def, specificOrbitalEnergy_eq_of_isTwoBodySolOn hI hsol hs ht,
    visVivaSemiMajorAxis_def]

end ConservationLaws

/-! ### 4. Classical Keplerian identities -/

section KeplerianIdentities

/-- The eccentricity vector is orthogonal to the specific angular momentum: `e ⬝ᵥ h = 0`. -/
theorem eccentricityVector_dot_specificAngularMomentum (μ : ℝ) (r v : Fin 3 → ℝ) :
    eccentricityVector μ r v ⬝ᵥ specificAngularMomentum r v = 0 := by
  rw [eccentricityVector_def, specificAngularMomentum_def, sub_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm (v ⨯₃ (r ⨯₃ v)) (r ⨯₃ v),
    dot_cross_self, dot_self_cross, mul_zero, mul_zero, sub_self]

/-- Energy–angular-momentum eccentricity identity:
`μ ^ 2 * (keplerEccentricity μ r v ^ 2 - 1) =
2 * specificOrbitalEnergy μ r v * vec3NormSq (specificAngularMomentum r v)`. -/
theorem keplerEccentricity_sq_sub_one_eq {μ : ℝ} (hμ : μ ≠ 0) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    (v : Fin 3 → ℝ) :
    μ ^ 2 * (keplerEccentricity μ r v ^ 2 - 1) =
      2 * specificOrbitalEnergy μ r v * vec3NormSq (specificAngularMomentum r v) := by
  have hn0 : vecNorm r ≠ 0 := (vecNorm_pos_iff r).mpr hr |>.ne'
  have hrn : r ⬝ᵥ r = vecNorm r ^ 2 := (vecNorm_sq r).symm
  have hL : vec3NormSq (specificAngularMomentum r v) = vecNorm r ^ 2 * (v ⬝ᵥ v) - (r ⬝ᵥ v) ^ 2 := by
    rw [vec3NormSq_def, specificAngularMomentum_def, dot_cross_normSq_sq, hrn]
  have he : keplerEccentricity μ r v ^ 2 =
      (μ⁻¹ * (v ⬝ᵥ v) - (vecNorm r)⁻¹) ^ 2 * (r ⬝ᵥ r) -
        2 * (μ⁻¹ * (v ⬝ᵥ v) - (vecNorm r)⁻¹) * (μ⁻¹ * (r ⬝ᵥ v)) * (r ⬝ᵥ v) +
        (μ⁻¹ * (r ⬝ᵥ v)) ^ 2 * (v ⬝ᵥ v) := by
    rw [keplerEccentricity_def, vecNorm_sq, eccentricityVector_eq_smul_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm v r]; ring
  rw [he, hrn, hL, specificOrbitalEnergy_def]; field_simp; ring

/-- Bound on eccentricity for negative energy and nonzero angular momentum:
when `0 < μ`, `r ≠ 0`, `specificOrbitalEnergy μ r v < 0`, and `specificAngularMomentum r v ≠ 0`,
we have `keplerEccentricity μ r v < 1`. -/
theorem keplerEccentricity_lt_one_of_energy_neg {μ : ℝ} (hμ : 0 < μ) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    {v : Fin 3 → ℝ} (hE : specificOrbitalEnergy μ r v < 0)
    (hh : specificAngularMomentum r v ≠ 0) : keplerEccentricity μ r v < 1 := by
  have hnorm : 0 < vec3NormSq (specificAngularMomentum r v) := (vec3NormSq_pos_iff _).mpr hh
  have heq := keplerEccentricity_sq_sub_one_eq hμ.ne' hr v
  have hrhs : 2 * specificOrbitalEnergy μ r v * vec3NormSq (specificAngularMomentum r v) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hnorm
  have hsq : keplerEccentricity μ r v ^ 2 < 1 := by nlinarith [sq_pos_of_pos hμ]
  nlinarith [keplerEccentricity_nonneg μ r v]

/-- **Vis-viva equation**: when `μ ≠ 0` and `specificOrbitalEnergy μ r v ≠ 0`,
`v ⬝ᵥ v = μ * (2 / vecNorm r - 1 / visVivaSemiMajorAxis μ r v)`. -/
theorem visViva_eq {μ : ℝ} (hμ : μ ≠ 0) (r v : Fin 3 → ℝ)
    (hE : specificOrbitalEnergy μ r v ≠ 0) :
    v ⬝ᵥ v = μ * (2 / vecNorm r - 1 / visVivaSemiMajorAxis μ r v) := by
  have hE' : (v ⬝ᵥ v) / 2 - μ / vecNorm r ≠ 0 := by
    simpa only [specificOrbitalEnergy_def] using hE
  rw [visVivaSemiMajorAxis_def, specificOrbitalEnergy_def]; field_simp [hE']; ring

/-- **Conic orbit equation**: when `μ ≠ 0`,
`vecNorm r + r ⬝ᵥ eccentricityVector μ r v = vec3NormSq (specificAngularMomentum r v) / μ`. -/
theorem conic_orbit_equation {μ : ℝ} (hμ : μ ≠ 0) (r v : Fin 3 → ℝ) :
    vecNorm r + r ⬝ᵥ eccentricityVector μ r v = vec3NormSq (specificAngularMomentum r v) / μ := by
  have hrn : (vecNorm r)⁻¹ * (r ⬝ᵥ r) = vecNorm r := by
    by_cases hr : r = 0
    · simp [hr]
    · have hn0 : vecNorm r ≠ 0 := (vecNorm_pos_iff r).mpr hr |>.ne'
      rw [← vecNorm_sq r]; field_simp
  rw [eccentricityVector_eq_smul_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, sub_mul, hrn, vec3NormSq_def, specificAngularMomentum_def,
    dot_cross_normSq_sq]
  field_simp; ring

private lemma kepler_discriminant_eq {μ : ℝ} (hμ : μ ≠ 0) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    (v : Fin 3 → ℝ) :
    μ ^ 2 + 2 * specificOrbitalEnergy μ r v *
        vecNorm (specificAngularMomentum r v) ^ 2 / 1 =
      (μ * keplerEccentricity μ r v) ^ 2 := by
  have heq := keplerEccentricity_sq_sub_one_eq hμ hr v
  rw [vecNorm_sq, ← vec3NormSq_def]
  linarith

/-- Identification of `TauCeti.keplerPeriapsisRadius 1 μ ‖h‖ ε` with `a * (1 - e)` for bound
3D Keplerian orbits (`0 < μ`, `r ≠ 0`, `specificOrbitalEnergy μ r v < 0`). -/
theorem keplerPeriapsisRadius_eq {μ : ℝ} (hμ : 0 < μ) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    (v : Fin 3 → ℝ) (hE : specificOrbitalEnergy μ r v < 0) :
    TauCeti.keplerPeriapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v) =
      visVivaSemiMajorAxis μ r v * (1 - keplerEccentricity μ r v) := by
  rw [TauCeti.keplerPeriapsisRadius_def, kepler_discriminant_eq hμ.ne' hr v,
    Real.sqrt_sq (mul_nonneg hμ.le (keplerEccentricity_nonneg μ r v)), visVivaSemiMajorAxis_def]
  have hEne : specificOrbitalEnergy μ r v ≠ 0 := hE.ne
  field_simp [hEne]

/-- Identification of `TauCeti.keplerApoapsisRadius 1 μ ‖h‖ ε` with `a * (1 + e)` for bound
3D Keplerian orbits (`0 < μ`, `r ≠ 0`, `specificOrbitalEnergy μ r v < 0`). -/
theorem keplerApoapsisRadius_eq {μ : ℝ} (hμ : 0 < μ) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    (v : Fin 3 → ℝ) (hE : specificOrbitalEnergy μ r v < 0) :
    TauCeti.keplerApoapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v) =
      visVivaSemiMajorAxis μ r v * (1 + keplerEccentricity μ r v) := by
  rw [TauCeti.keplerApoapsisRadius_def, kepler_discriminant_eq hμ.ne' hr v,
    Real.sqrt_sq (mul_nonneg hμ.le (keplerEccentricity_nonneg μ r v)), visVivaSemiMajorAxis_def]
  have hEne : specificOrbitalEnergy μ r v ≠ 0 := hE.ne
  field_simp [hEne]

/-- Sum of `TauCeti` turning radii equals `2 * visVivaSemiMajorAxis μ r v`. -/
theorem kepler_turningRadii_sum_eq_two_mul_semiMajorAxis {μ : ℝ} (hμ : 0 < μ)
    {r : Fin 3 → ℝ} (hr : r ≠ 0) (v : Fin 3 → ℝ) (hE : specificOrbitalEnergy μ r v < 0) :
    TauCeti.keplerPeriapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v) +
      TauCeti.keplerApoapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v) =
      2 * visVivaSemiMajorAxis μ r v := by
  rw [keplerPeriapsisRadius_eq hμ hr v hE, keplerApoapsisRadius_eq hμ hr v hE]
  ring

/-- Product of `TauCeti` turning radii equals `a ^ 2 * (1 - e ^ 2)`. -/
theorem kepler_turningRadii_mul_eq {μ : ℝ} (hμ : 0 < μ) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    (v : Fin 3 → ℝ) (hE : specificOrbitalEnergy μ r v < 0) :
    TauCeti.keplerPeriapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v) *
      TauCeti.keplerApoapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v) =
      visVivaSemiMajorAxis μ r v ^ 2 * (1 - keplerEccentricity μ r v ^ 2) := by
  rw [keplerPeriapsisRadius_eq hμ hr v hE, keplerApoapsisRadius_eq hμ hr v hE]
  ring

/-- Every bound Keplerian position vector lies radially inside the `TauCeti` turning-radius
interval `[keplerPeriapsisRadius 1 μ ‖h‖ ε, keplerApoapsisRadius 1 μ ‖h‖ ε]`. -/
theorem vecNorm_mem_kepler_turningRadii_Icc {μ : ℝ} (hμ : 0 < μ) {r : Fin 3 → ℝ} (hr : r ≠ 0)
    (v : Fin 3 → ℝ) (hE : specificOrbitalEnergy μ r v < 0) :
    vecNorm r ∈ Set.Icc
      (TauCeti.keplerPeriapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v))
      (TauCeti.keplerApoapsisRadius 1 μ (vecNorm (specificAngularMomentum r v))
        (specificOrbitalEnergy μ r v)) := by
  have hcs := abs_le.mp (abs_dotProduct_le_vecNorm_mul r (eccentricityVector μ r v))
  have hconic := conic_orbit_equation hμ.ne' r v
  have he_sq := keplerEccentricity_sq_sub_one_eq hμ.ne' hr v
  have hp : vec3NormSq (specificAngularMomentum r v) / μ =
      visVivaSemiMajorAxis μ r v * (1 - keplerEccentricity μ r v ^ 2) := by
    rw [visVivaSemiMajorAxis_def]
    have hEne : specificOrbitalEnergy μ r v ≠ 0 := hE.ne
    field_simp [hμ.ne', hEne]
    nlinarith
  have hnr_pos : 0 < vecNorm r := (vecNorm_pos_iff r).mpr hr
  have he_nonneg : 0 ≤ keplerEccentricity μ r v := keplerEccentricity_nonneg μ r v
  have he_le_one : keplerEccentricity μ r v ≤ 1 := by
    have hsq_le : keplerEccentricity μ r v ^ 2 ≤ 1 := by
      have hnonneg : 0 ≤ vec3NormSq (specificAngularMomentum r v) :=
        vec3NormSq_nonneg _
      have hrhs : 2 * specificOrbitalEnergy μ r v * vec3NormSq (specificAngularMomentum r v) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnonneg
      nlinarith [sq_pos_of_pos hμ]
    nlinarith
  have hdot_lo : -(vecNorm r * keplerEccentricity μ r v) ≤ r ⬝ᵥ eccentricityVector μ r v := by
    simpa [keplerEccentricity_def] using hcs.1
  have hdot_hi : r ⬝ᵥ eccentricityVector μ r v ≤ vecNorm r * keplerEccentricity μ r v := by
    simpa [keplerEccentricity_def] using hcs.2
  rw [keplerPeriapsisRadius_eq hμ hr v hE, keplerApoapsisRadius_eq hμ hr v hE]
  constructor
  · have hmul : visVivaSemiMajorAxis μ r v * (1 - keplerEccentricity μ r v ^ 2) ≤
        vecNorm r * (1 + keplerEccentricity μ r v) := by
      linarith [hp, hconic, hdot_hi]
    have h1pe_pos : 0 < 1 + keplerEccentricity μ r v := by linarith
    have hmul' :
        visVivaSemiMajorAxis μ r v * (1 - keplerEccentricity μ r v) *
            (1 + keplerEccentricity μ r v) ≤
          vecNorm r * (1 + keplerEccentricity μ r v) := by
      linarith [hmul]
    exact le_of_mul_le_mul_right hmul' h1pe_pos
  · by_cases he1 : keplerEccentricity μ r v = 1
    · have hE_eq : specificOrbitalEnergy μ r v = (v ⬝ᵥ v) / 2 - μ / vecNorm r :=
        specificOrbitalEnergy_def μ r v
      have hvv_nonneg : 0 ≤ v ⬝ᵥ v := Matrix.dotProduct_self_nonneg v
      have hle_pot : -specificOrbitalEnergy μ r v ≤ μ / vecNorm r := by linarith
      have hr_bound : vecNorm r * (-specificOrbitalEnergy μ r v) ≤ μ := by
        calc vecNorm r * (-specificOrbitalEnergy μ r v)
            ≤ vecNorm r * (μ / vecNorm r) :=
              mul_le_mul_of_nonneg_left hle_pot hnr_pos.le
          _ = μ := mul_div_cancel₀ μ hnr_pos.ne'
      have hr_le_2a : vecNorm r ≤ 2 * visVivaSemiMajorAxis μ r v := by
        rw [visVivaSemiMajorAxis_def, show 2 * (-μ / (2 * specificOrbitalEnergy μ r v)) =
            μ / (-specificOrbitalEnergy μ r v) by ring, le_div_iff₀ (neg_pos.mpr hE)]
        exact hr_bound
      rw [he1]
      linarith
    · have he_lt : keplerEccentricity μ r v < 1 := lt_of_le_of_ne he_le_one he1
      have h1me_pos : 0 < 1 - keplerEccentricity μ r v := sub_pos.mpr he_lt
      have hmul : vecNorm r * (1 - keplerEccentricity μ r v) ≤
          visVivaSemiMajorAxis μ r v * (1 - keplerEccentricity μ r v ^ 2) := by
        linarith [hp, hconic, hdot_lo]
      have hmul' :
          vecNorm r * (1 - keplerEccentricity μ r v) ≤
            visVivaSemiMajorAxis μ r v * (1 + keplerEccentricity μ r v) *
              (1 - keplerEccentricity μ r v) := by
        linarith [hmul]
      exact le_of_mul_le_mul_right hmul' h1me_pos

end KeplerianIdentities

/-! ### 5. Classical orbital elements `(a, e, i, ω, Ω, θ)` -/

section OrbitalElements

/-- Classical Keplerian orbital elements `(a, e, i, ω, Ω, θ)`. -/
@[ext]
structure ClassicalOrbitalElements where
  /-- Vis-viva semi-major axis `a`. -/
  semiMajorAxis : ℝ
  /-- Scalar eccentricity `e = ‖eVec‖`. -/
  eccentricity : ℝ
  /-- Orbital inclination `i ∈ [0, π]`. -/
  inclination : ℝ
  /-- Argument of periapsis `ω ∈ [0, 2π)`. -/
  argPeriapsis : ℝ
  /-- Right ascension of the ascending node `Ω ∈ [0, 2π)`. -/
  raan : ℝ
  /-- True anomaly `θ ∈ [0, 2π)`. -/
  trueAnomaly : ℝ

/-- Ascending node vector `n = k̂ ⨯₃ h` where `k̂ = Pi.single 2 1`. -/
@[expose] def nodeVector (h : Fin 3 → ℝ) : Fin 3 → ℝ := (Pi.single 2 (1 : ℝ)) ⨯₃ h

theorem nodeVector_def (h : Fin 3 → ℝ) : nodeVector h = (Pi.single 2 (1 : ℝ)) ⨯₃ h := rfl

@[simp, grind =] theorem nodeVector_apply (h : Fin 3 → ℝ) (i : Fin 3) :
    nodeVector h i = ((Pi.single 2 (1 : ℝ)) ⨯₃ h) i := rfl

/-- Explicit coordinate triple `![-h 1, h 0, 0]` of `PaperLib.Dynamics.nodeVector h`. -/
theorem nodeVector_eq_vec (h : Fin 3 → ℝ) : nodeVector h = ![-h 1, h 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- Orbital inclination `i ∈ [0, π]` from specific angular momentum `h`, totalized to `0` when
`h = 0`. -/
@[expose] noncomputable def inclinationOf (h : Fin 3 → ℝ) : ℝ :=
  if h = 0 then 0 else Real.arccos (h 2 / vecNorm h)

theorem inclinationOf_def (h : Fin 3 → ℝ) :
    inclinationOf h = if h = 0 then 0 else Real.arccos (h 2 / vecNorm h) := rfl

@[simp, grind =] theorem inclinationOf_apply (h : Fin 3 → ℝ) :
    inclinationOf h = if h = 0 then 0 else Real.arccos (h 2 / vecNorm h) := rfl

/-- Right ascension of the ascending node `Ω ∈ [0, 2π)` from `h`, totalized to `0` when
`nodeVector h = 0` (equatorial limit). -/
@[expose] noncomputable def raanOf (h : Fin 3 → ℝ) : ℝ :=
  let n := nodeVector h
  if n = 0 then 0
  else
    let c := n 0 / vecNorm n
    if 0 ≤ n 1 then Real.arccos c else 2 * Real.pi - Real.arccos c

theorem raanOf_def (h : Fin 3 → ℝ) :
    raanOf h =
      let n := nodeVector h
      if n = 0 then 0
      else
        let c := n 0 / vecNorm n
        if 0 ≤ n 1 then Real.arccos c else 2 * Real.pi - Real.arccos c := rfl

@[simp, grind =] theorem raanOf_apply (h : Fin 3 → ℝ) :
    raanOf h =
      let n := nodeVector h
      if n = 0 then 0
      else
        let c := n 0 / vecNorm n
        if 0 ≤ n 1 then Real.arccos c else 2 * Real.pi - Real.arccos c := rfl

/-- Argument of periapsis `ω ∈ [0, 2π)` from `h` and eccentricity vector `eVec`, totalized to
`0` when `nodeVector h = 0 ∨ eVec = 0` (equatorial or circular limit). -/
@[expose] noncomputable def argPeriapsisOf (h eVec : Fin 3 → ℝ) : ℝ :=
  let n := nodeVector h
  if n = 0 ∨ eVec = 0 then 0
  else
    let c := (n ⬝ᵥ eVec) / (vecNorm n * vecNorm eVec)
    if 0 ≤ eVec 2 then Real.arccos c else 2 * Real.pi - Real.arccos c

theorem argPeriapsisOf_def (h eVec : Fin 3 → ℝ) :
    argPeriapsisOf h eVec =
      let n := nodeVector h
      if n = 0 ∨ eVec = 0 then 0
      else
        let c := (n ⬝ᵥ eVec) / (vecNorm n * vecNorm eVec)
        if 0 ≤ eVec 2 then Real.arccos c else 2 * Real.pi - Real.arccos c := rfl

@[simp, grind =] theorem argPeriapsisOf_apply (h eVec : Fin 3 → ℝ) :
    argPeriapsisOf h eVec =
      let n := nodeVector h
      if n = 0 ∨ eVec = 0 then 0
      else
        let c := (n ⬝ᵥ eVec) / (vecNorm n * vecNorm eVec)
        if 0 ≤ eVec 2 then Real.arccos c else 2 * Real.pi - Real.arccos c := rfl

/-- True anomaly `θ ∈ [0, 2π)` from `(r, v, eVec)`, totalized to `0` when `r = 0 ∨ eVec = 0`
(circular limit) or when `c = 1` on unphysical inputs with `r ⬝ᵥ v < 0`. -/
@[expose] noncomputable def trueAnomalyOf (r v eVec : Fin 3 → ℝ) : ℝ :=
  if r = 0 ∨ eVec = 0 then 0
  else
    let c := (eVec ⬝ᵥ r) / (vecNorm eVec * vecNorm r)
    if 0 ≤ r ⬝ᵥ v then Real.arccos c
    else if c < 1 then 2 * Real.pi - Real.arccos c else 0

theorem trueAnomalyOf_def (r v eVec : Fin 3 → ℝ) :
    trueAnomalyOf r v eVec =
      if r = 0 ∨ eVec = 0 then 0
      else
        let c := (eVec ⬝ᵥ r) / (vecNorm eVec * vecNorm r)
        if 0 ≤ r ⬝ᵥ v then Real.arccos c
        else if c < 1 then 2 * Real.pi - Real.arccos c else 0 := rfl

@[simp, grind =] theorem trueAnomalyOf_apply (r v eVec : Fin 3 → ℝ) :
    trueAnomalyOf r v eVec =
      if r = 0 ∨ eVec = 0 then 0
      else
        let c := (eVec ⬝ᵥ r) / (vecNorm eVec * vecNorm r)
        if 0 ≤ r ⬝ᵥ v then Real.arccos c
        else if c < 1 then 2 * Real.pi - Real.arccos c else 0 := rfl

/-- Classical orbital elements extracted from a Cartesian state `(r, v)` and gravitational
parameter `μ`. -/
@[expose]
noncomputable def orbitalElementsOfState (μ : ℝ) (r v : Fin 3 → ℝ) :
    ClassicalOrbitalElements :=
  let h := specificAngularMomentum r v
  let eVec := eccentricityVector μ r v
  { semiMajorAxis := visVivaSemiMajorAxis μ r v
    eccentricity := keplerEccentricity μ r v
    inclination := inclinationOf h
    argPeriapsis := argPeriapsisOf h eVec
    raan := raanOf h
    trueAnomaly := trueAnomalyOf r v eVec }

theorem orbitalElementsOfState_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    orbitalElementsOfState μ r v =
      let h := specificAngularMomentum r v
      let eVec := eccentricityVector μ r v
      { semiMajorAxis := visVivaSemiMajorAxis μ r v
        eccentricity := keplerEccentricity μ r v
        inclination := inclinationOf h
        argPeriapsis := argPeriapsisOf h eVec
        raan := raanOf h
        trueAnomaly := trueAnomalyOf r v eVec } := rfl

@[simp, grind =] theorem orbitalElementsOfState_semiMajorAxis (μ : ℝ) (r v : Fin 3 → ℝ) :
    (orbitalElementsOfState μ r v).semiMajorAxis = visVivaSemiMajorAxis μ r v := rfl

@[simp, grind =] theorem orbitalElementsOfState_eccentricity (μ : ℝ) (r v : Fin 3 → ℝ) :
    (orbitalElementsOfState μ r v).eccentricity = keplerEccentricity μ r v := rfl

@[simp, grind =] theorem orbitalElementsOfState_inclination (μ : ℝ) (r v : Fin 3 → ℝ) :
    (orbitalElementsOfState μ r v).inclination = inclinationOf (specificAngularMomentum r v) :=
  rfl

@[simp, grind =] theorem orbitalElementsOfState_argPeriapsis (μ : ℝ) (r v : Fin 3 → ℝ) :
    (orbitalElementsOfState μ r v).argPeriapsis =
      argPeriapsisOf (specificAngularMomentum r v) (eccentricityVector μ r v) := rfl

@[simp, grind =] theorem orbitalElementsOfState_raan (μ : ℝ) (r v : Fin 3 → ℝ) :
    (orbitalElementsOfState μ r v).raan = raanOf (specificAngularMomentum r v) := rfl

@[simp, grind =] theorem orbitalElementsOfState_trueAnomaly (μ : ℝ) (r v : Fin 3 → ℝ) :
    (orbitalElementsOfState μ r v).trueAnomaly =
      trueAnomalyOf r v (eccentricityVector μ r v) := rfl

/-- Unconditional inclination range bound `inclinationOf h ∈ [0, π]`. -/
theorem inclinationOf_mem_Icc (h : Fin 3 → ℝ) : inclinationOf h ∈ Set.Icc 0 Real.pi := by
  rw [inclinationOf_def]
  split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private lemma arccos_mem_Ico_two_pi (c : ℝ) : Real.arccos c ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨Real.arccos_nonneg c, (Real.arccos_le_pi c).trans_lt (by linarith [Real.pi_pos])⟩

private lemma two_pi_sub_arccos_mem_Ico {c : ℝ} (hc_lo : -1 ≤ c) (hc_hi : c < 1) :
    2 * Real.pi - Real.arccos c ∈ Set.Ico 0 (2 * Real.pi) := by
  have harc_pos : 0 < Real.arccos c := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos hc_lo hc_hi le_rfl
  have harc_le : Real.arccos c ≤ Real.pi := Real.arccos_le_pi c
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- Unconditional ascending node range bound `raanOf h ∈ [0, 2π)`. -/
theorem raanOf_mem_Ico (h : Fin 3 → ℝ) : raanOf h ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [raanOf_def]; dsimp only
  split_ifs with hn0 hn1
  · exact ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩
  · exact arccos_mem_Ico_two_pi _
  · have hn_pos : 0 < vecNorm (nodeVector h) := (vecNorm_pos_iff _).mpr hn0
    have hdot : nodeVector h 0 / vecNorm (nodeVector h) =
        (nodeVector h ⬝ᵥ Pi.single 0 (1 : ℝ)) /
          (vecNorm (nodeVector h) * vecNorm (Pi.single 0 (1 : ℝ))) := by
      have hu : vecNorm (Pi.single 0 (1 : ℝ)) = 1 := by
        rw [vecNorm_def]; simp [dotProduct, Fin.sum_univ_three]
      rw [hu, mul_one]; simp [dotProduct, Fin.sum_univ_three]
    have hcs := abs_le.mp (hdot ▸ abs_dotProduct_div_vecNorm_le_one (nodeVector h) (Pi.single 0 1))
    have hny : nodeVector h 1 < 0 := lt_of_not_ge hn1
    have hnsq : nodeVector h 0 ^ 2 < vecNorm (nodeVector h) ^ 2 := by
      have h0sq : nodeVector h 0 = -h 1 := by rw [nodeVector_eq_vec]; rfl
      have h1sq : nodeVector h 1 = h 0 := by rw [nodeVector_eq_vec]; rfl
      have hh0 : h 0 ≠ 0 := fun hz ↦ lt_irrefl (0 : ℝ) (by rwa [h1sq, hz] at hny)
      rw [vecNorm_sq, nodeVector_eq_vec, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      rw [h0sq] at *; nlinarith [sq_pos_of_ne_zero hh0]
    have hc_lt : nodeVector h 0 / vecNorm (nodeVector h) < 1 := by
      rw [div_lt_one hn_pos]; nlinarith [vecNorm_nonneg (nodeVector h)]
    exact two_pi_sub_arccos_mem_Ico hcs.1 hc_lt

/-- Unconditional argument-of-periapsis range bound `argPeriapsisOf h eVec ∈ [0, 2π)`. -/
theorem argPeriapsisOf_mem_Ico (h eVec : Fin 3 → ℝ) :
    argPeriapsisOf h eVec ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [argPeriapsisOf_def]; dsimp only
  split_ifs with hzero he2
  · exact ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩
  · exact arccos_mem_Ico_two_pi _
  · rw [not_or] at hzero
    have hn_pos : 0 < vecNorm (nodeVector h) := (vecNorm_pos_iff _).mpr hzero.1
    have he_pos : 0 < vecNorm eVec := (vecNorm_pos_iff _).mpr hzero.2
    have hcs := abs_le.mp (abs_dotProduct_div_vecNorm_le_one (nodeVector h) eVec)
    have hez : eVec 2 < 0 := lt_of_not_ge he2
    have hn2 : nodeVector h 2 = 0 := by rw [nodeVector_eq_vec]; rfl
    have h2d : (nodeVector h ⬝ᵥ eVec) ^ 2 ≤
        (nodeVector h 0 ^ 2 + nodeVector h 1 ^ 2) * (eVec 0 ^ 2 + eVec 1 ^ 2) := by
      rw [dotProduct, Fin.sum_univ_three, hn2, zero_mul, add_zero]
      nlinarith [sq_nonneg (nodeVector h 0 * eVec 1 - nodeVector h 1 * eVec 0)]
    have hn_sq : vecNorm (nodeVector h) ^ 2 = nodeVector h 0 ^ 2 + nodeVector h 1 ^ 2 := by
      rw [vecNorm_sq, dotProduct, Fin.sum_univ_three, hn2]; ring
    have he_sq : eVec 0 ^ 2 + eVec 1 ^ 2 < vecNorm eVec ^ 2 := by
      rw [vecNorm_sq, dotProduct, Fin.sum_univ_three]; linarith [sq_pos_of_neg hez]
    have hlt_sq : (nodeVector h ⬝ᵥ eVec) ^ 2 <
        (vecNorm (nodeVector h) * vecNorm eVec) ^ 2 := by
      rw [mul_pow, hn_sq]
      exact h2d.trans_lt (mul_lt_mul_of_pos_left he_sq (hn_sq ▸ sq_pos_of_pos hn_pos))
    have hden : 0 < vecNorm (nodeVector h) * vecNorm eVec := mul_pos hn_pos he_pos
    have hc_lt : (nodeVector h ⬝ᵥ eVec) / (vecNorm (nodeVector h) * vecNorm eVec) < 1 := by
      rw [div_lt_one hden]; nlinarith
    exact two_pi_sub_arccos_mem_Ico hcs.1 hc_lt

/-- Unconditional true-anomaly range bound `trueAnomalyOf r v eVec ∈ [0, 2π)`. -/
theorem trueAnomalyOf_mem_Ico (r v eVec : Fin 3 → ℝ) :
    trueAnomalyOf r v eVec ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [trueAnomalyOf_def]; dsimp only
  split_ifs with hzero hrv hc1
  · exact ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩
  · exact arccos_mem_Ico_two_pi _
  · exact two_pi_sub_arccos_mem_Ico (abs_le.mp (abs_dotProduct_div_vecNorm_le_one eVec r)).1 hc1
  · exact ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩

/-- On a physical Keplerian state with `μ ≠ 0`, `r ≠ 0`, `eVec ≠ 0`, and `r ⬝ᵥ v < 0`,
`trueAnomalyOf r v (eccentricityVector μ r v)` takes the exact quadrant-flipped value
`2 * Real.pi - Real.arccos ((eVec ⬝ᵥ r) / (vecNorm eVec * vecNorm r))`. -/
theorem trueAnomalyOf_eq_two_pi_sub_of_eccentricityVector {μ : ℝ} (hμ : μ ≠ 0)
    {r v : Fin 3 → ℝ} (hr : r ≠ 0) (he : eccentricityVector μ r v ≠ 0) (hrv : r ⬝ᵥ v < 0) :
    let eVec := eccentricityVector μ r v
    trueAnomalyOf r v eVec =
      2 * Real.pi - Real.arccos ((eVec ⬝ᵥ r) / (vecNorm eVec * vecNorm r)) := by
  intro eVec
  have hc_lt : (eVec ⬝ᵥ r) / (vecNorm eVec * vecNorm r) < 1 := by
    have hden : 0 < vecNorm eVec * vecNorm r :=
      mul_pos ((vecNorm_pos_iff eVec).mpr he) ((vecNorm_pos_iff r).mpr hr)
    rw [div_lt_one hden]
    by_cases hh : r ⨯₃ v = 0
    · have he_eq : eVec = -(vecNorm r)⁻¹ • r := by
        simp only [eVec, eccentricityVector_def, hh, map_zero, smul_zero, zero_sub, neg_smul]
      have hdot : eVec ⬝ᵥ r = -vecNorm r := by
        rw [he_eq, smul_dotProduct, smul_eq_mul, neg_mul, ← vecNorm_sq r]
        have hn0 : vecNorm r ≠ 0 := (vecNorm_pos_iff r).mpr hr |>.ne'
        field_simp
      have he_norm : vecNorm eVec = 1 := by
        rw [he_eq, vecNorm_smul, abs_neg, abs_inv, abs_of_pos ((vecNorm_pos_iff r).mpr hr)]
        exact inv_mul_cancel₀ ((vecNorm_pos_iff r).mpr hr).ne'
      rw [hdot, he_norm, one_mul]; linarith [(vecNorm_pos_iff r).mpr hr]
    · have hcross : r ⨯₃ eVec ≠ 0 := by
        have hre : r ⨯₃ eVec = -(μ⁻¹ * (r ⬝ᵥ v)) • (r ⨯₃ v) := by
          rw [show eVec = eccentricityVector μ r v from rfl, eccentricityVector_eq_smul_sub,
            map_sub, map_smul, map_smul, cross_self, smul_zero, zero_sub, neg_smul]
        rw [hre]
        exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hμ) hrv.ne)) hh
      have hpos : 0 < (r ⨯₃ eVec) ⬝ᵥ (r ⨯₃ eVec) := (vec3NormSq_pos_iff _).mpr hcross
      rw [dot_cross_normSq_sq, ← vecNorm_sq r, ← vecNorm_sq eVec, dotProduct_comm r eVec] at hpos
      nlinarith
  rw [trueAnomalyOf_def]; dsimp only
  split_ifs with h1 h2
  · exact False.elim ((not_or.mpr ⟨hr, he⟩) h1)
  · exact False.elim (hrv.not_ge h2)
  · rfl

/-- Conservation of inclination `i` along `IsTwoBodySolOn I μ r v`. -/
theorem inclinationOf_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    inclinationOf (specificAngularMomentum (r t) (v t)) =
      inclinationOf (specificAngularMomentum (r s) (v s)) := by
  rw [specificAngularMomentum_eq_of_isTwoBodySolOn hI hsol hs ht]

/-- Conservation of ascending node `Ω` along `IsTwoBodySolOn I μ r v`. -/
theorem raanOf_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    raanOf (specificAngularMomentum (r t) (v t)) =
      raanOf (specificAngularMomentum (r s) (v s)) := by
  rw [specificAngularMomentum_eq_of_isTwoBodySolOn hI hsol hs ht]

/-- Conservation of argument of periapsis `ω` along `IsTwoBodySolOn I μ r v` (`μ ≠ 0`). -/
theorem argPeriapsisOf_eq_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected) {μ : ℝ}
    (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    argPeriapsisOf (specificAngularMomentum (r t) (v t)) (eccentricityVector μ (r t) (v t)) =
      argPeriapsisOf (specificAngularMomentum (r s) (v s)) (eccentricityVector μ (r s) (v s)) := by
  rw [specificAngularMomentum_eq_of_isTwoBodySolOn hI hsol hs ht,
    eccentricityVector_eq_of_isTwoBodySolOn hI hμ hsol hs ht]

/-- **Conservation of the five constant orbital elements `(a, e, i, Ω, ω)`** along any
two-body solution `IsTwoBodySolOn I μ r v` (`μ ≠ 0`) on an order-connected set `I ⊆ ℝ`. -/
theorem orbitalElementsOfState_conserved_of_isTwoBodySolOn {I : Set ℝ} (hI : I.OrdConnected)
    {μ : ℝ} (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} (hsol : IsTwoBodySolOn I μ r v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (orbitalElementsOfState μ (r t) (v t)).semiMajorAxis =
        (orbitalElementsOfState μ (r s) (v s)).semiMajorAxis ∧
      (orbitalElementsOfState μ (r t) (v t)).eccentricity =
        (orbitalElementsOfState μ (r s) (v s)).eccentricity ∧
      (orbitalElementsOfState μ (r t) (v t)).inclination =
        (orbitalElementsOfState μ (r s) (v s)).inclination ∧
      (orbitalElementsOfState μ (r t) (v t)).raan =
        (orbitalElementsOfState μ (r s) (v s)).raan ∧
      (orbitalElementsOfState μ (r t) (v t)).argPeriapsis =
        (orbitalElementsOfState μ (r s) (v s)).argPeriapsis :=
  ⟨visVivaSemiMajorAxis_eq_of_isTwoBodySolOn hI hsol hs ht,
   keplerEccentricity_eq_of_isTwoBodySolOn hI hμ hsol hs ht,
   inclinationOf_eq_of_isTwoBodySolOn hI hsol hs ht,
   raanOf_eq_of_isTwoBodySolOn hI hsol hs ht,
   argPeriapsisOf_eq_of_isTwoBodySolOn hI hμ hsol hs ht⟩

end OrbitalElements

/-! ### 6. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Position curve of a circular equatorial Keplerian orbit of radius `r₀` and mean motion `n`. -/
@[expose] noncomputable def circularEquatorialPos (r₀ n t : ℝ) : Fin 3 → ℝ :=
  ![r₀ * Real.cos (n * t), r₀ * Real.sin (n * t), 0]

theorem circularEquatorialPos_def (r₀ n t : ℝ) :
    circularEquatorialPos r₀ n t = ![r₀ * Real.cos (n * t), r₀ * Real.sin (n * t), 0] := rfl

@[simp, grind =] theorem circularEquatorialPos_apply (r₀ n t : ℝ) (i : Fin 3) :
    circularEquatorialPos r₀ n t i =
      (![r₀ * Real.cos (n * t), r₀ * Real.sin (n * t), 0] : Fin 3 → ℝ) i := rfl

/-- Velocity curve of a circular equatorial Keplerian orbit of radius `r₀` and mean motion `n`. -/
@[expose] noncomputable def circularEquatorialVel (r₀ n t : ℝ) : Fin 3 → ℝ :=
  ![-(r₀ * n * Real.sin (n * t)), r₀ * n * Real.cos (n * t), 0]

theorem circularEquatorialVel_def (r₀ n t : ℝ) :
    circularEquatorialVel r₀ n t =
      ![-(r₀ * n * Real.sin (n * t)), r₀ * n * Real.cos (n * t), 0] := rfl

@[simp, grind =] theorem circularEquatorialVel_apply (r₀ n t : ℝ) (i : Fin 3) :
    circularEquatorialVel r₀ n t i =
      (![-(r₀ * n * Real.sin (n * t)), r₀ * n * Real.cos (n * t), 0] : Fin 3 → ℝ) i := rfl

private lemma vec3_dotProduct_eq (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma vecNorm_vec3_eq_sqrt (a b c : ℝ) :
    vecNorm ![a, b, c] = Real.sqrt (a * a + b * b + c * c) := by
  rw [vecNorm_def, vec3_dotProduct_eq]; rfl

private lemma vecNorm_circularEquatorialPos {r₀ n t : ℝ} (hr₀ : 0 < r₀) :
    vecNorm (circularEquatorialPos r₀ n t) = r₀ := by
  rw [circularEquatorialPos_def, vecNorm_vec3_eq_sqrt]
  have hsq : r₀ * Real.cos (n * t) * (r₀ * Real.cos (n * t)) +
      r₀ * Real.sin (n * t) * (r₀ * Real.sin (n * t)) + 0 * 0 = r₀ ^ 2 := by
    linear_combination r₀ ^ 2 * Real.cos_sq_add_sin_sq (n * t)
  rw [hsq, Real.sqrt_sq hr₀.le]

private lemma circularEquatorialVel_normSq (r₀ n t : ℝ) :
    circularEquatorialVel r₀ n t ⬝ᵥ circularEquatorialVel r₀ n t = r₀ ^ 2 * n ^ 2 := by
  rw [vec3_dotProduct_eq]
  simp only [circularEquatorialVel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (r₀ * n) ^ 2 * Real.sin_sq_add_cos_sq (n * t)

private lemma specificAngularMomentum_circularEquatorial (r₀ n t : ℝ) :
    specificAngularMomentum (circularEquatorialPos r₀ n t) (circularEquatorialVel r₀ n t) =
      ![0, 0, r₀ ^ 2 * n] := by
  ext i; fin_cases i <;> simp [circularEquatorialPos_def, circularEquatorialVel_def]
  linear_combination r₀ ^ 2 * n * Real.cos_sq_add_sin_sq (n * t)

/-- **Positive two-body solution witness**: when `0 < r₀` and Kepler's third-law relation
`n ^ 2 * r₀ ^ 3 = μ` holds, the circular equatorial orbit satisfies `IsTwoBodySolOn Set.univ`. -/
theorem isTwoBodySolOn_circularEquatorial {μ r₀ n : ℝ} (hr₀ : 0 < r₀)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) :
    IsTwoBodySolOn Set.univ μ (circularEquatorialPos r₀ n) (circularEquatorialVel r₀ n) := by
  intro t _
  have hnorm : vecNorm (circularEquatorialPos r₀ n t) = r₀ := vecNorm_circularEquatorialPos hr₀
  have hne : circularEquatorialPos r₀ n t ≠ 0 := fun h0 ↦ by
    have h0' : vecNorm (circularEquatorialPos r₀ n t) = 0 := by rw [h0, vecNorm_eq_zero_iff]
    linarith
  have hnt : HasDerivAt (fun s : ℝ ↦ n * s) n t := by simpa using (hasDerivAt_id t).const_mul n
  have hpos : HasDerivAt (circularEquatorialPos r₀ n) (circularEquatorialVel r₀ n t) t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine ((Real.hasDerivAt_cos (n * t)).comp t hnt |>.const_mul r₀).congr_deriv ?_
      change r₀ * (-Real.sin (n * t) * n) = circularEquatorialVel r₀ n t 0
      rw [circularEquatorialVel_apply]; simp only [Matrix.cons_val_zero]; ring
    · refine ((Real.hasDerivAt_sin (n * t)).comp t hnt |>.const_mul r₀).congr_deriv ?_
      change r₀ * (Real.cos (n * t) * n) = circularEquatorialVel r₀ n t 1
      rw [circularEquatorialVel_apply]; dsimp [Matrix.cons_val_one]; ring
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv rfl
  have hvel : HasDerivAt (circularEquatorialVel r₀ n)
      (twoBodyAccel μ (circularEquatorialPos r₀ n t)) t := by
    rw [hasDerivAt_pi]; intro i
    have hcoeff : -(μ / vecNorm (circularEquatorialPos r₀ n t) ^ 3) = -(n ^ 2) := by
      rw [hnorm, ← hkepler]; field_simp [hr₀.ne']
    fin_cases i
    · refine (((Real.hasDerivAt_sin (n * t)).comp t hnt |>.const_mul (r₀ * n)).fun_neg).congr_deriv
        ?_
      change -(r₀ * n * (Real.cos (n * t) * n)) = twoBodyAccel μ (circularEquatorialPos r₀ n t) 0
      rw [twoBodyAccel_apply, hcoeff, circularEquatorialPos_apply]
      simp only [Matrix.cons_val_zero]; ring
    · refine ((Real.hasDerivAt_cos (n * t)).comp t hnt |>.const_mul (r₀ * n)).congr_deriv ?_
      change r₀ * n * (-Real.sin (n * t) * n) = twoBodyAccel μ (circularEquatorialPos r₀ n t) 1
      rw [twoBodyAccel_apply, hcoeff, circularEquatorialPos_apply]
      dsimp [Matrix.cons_val_one]; ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      change 0 = twoBodyAccel μ (circularEquatorialPos r₀ n t) 2
      rw [twoBodyAccel_apply, circularEquatorialPos_apply]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero]
  exact ⟨hne, hpos, hvel⟩

/-- The circular equatorial Keplerian orbit has zero eccentricity (`e = 0`). -/
theorem keplerEccentricity_circularEquatorial_eq_zero {μ r₀ n : ℝ} (hr₀ : 0 < r₀) (hn : n ≠ 0)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) (t : ℝ) :
    keplerEccentricity μ (circularEquatorialPos r₀ n t) (circularEquatorialVel r₀ n t) = 0 := by
  have hnorm : vecNorm (circularEquatorialPos r₀ n t) = r₀ := vecNorm_circularEquatorialPos hr₀
  have hv2 := circularEquatorialVel_normSq r₀ n t
  have hrv : circularEquatorialPos r₀ n t ⬝ᵥ circularEquatorialVel r₀ n t = 0 := by
    rw [vec3_dotProduct_eq]
    simp only [circularEquatorialPos_apply, circularEquatorialVel_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have he : eccentricityVector μ (circularEquatorialPos r₀ n t) (circularEquatorialVel r₀ n t) =
      0 := by
    rw [eccentricityVector_eq_smul_sub, hnorm, hv2, hrv, mul_zero, zero_smul, sub_zero]
    have hzero : μ⁻¹ * (r₀ ^ 2 * n ^ 2) - r₀⁻¹ = 0 := by
      rw [← hkepler]; field_simp [hr₀.ne', hn]; ring
    rw [hzero, zero_smul]
  rw [keplerEccentricity_def, he, vecNorm_eq_zero_iff]

/-- The circular equatorial Keplerian orbit has vis-viva semi-major axis `a = r₀`. -/
theorem visVivaSemiMajorAxis_circularEquatorial_eq {μ r₀ n : ℝ} (hr₀ : 0 < r₀) (hn : n ≠ 0)
    (hkepler : n ^ 2 * r₀ ^ 3 = μ) (t : ℝ) :
    visVivaSemiMajorAxis μ (circularEquatorialPos r₀ n t) (circularEquatorialVel r₀ n t) = r₀ := by
  rw [visVivaSemiMajorAxis_def, specificOrbitalEnergy_def, vecNorm_circularEquatorialPos hr₀,
    circularEquatorialVel_normSq, ← hkepler]
  field_simp [hr₀.ne', hn]; ring

/-- The prograde circular equatorial Keplerian orbit has zero inclination (`i = 0`). -/
theorem inclinationOf_circularEquatorial_eq_zero {r₀ n : ℝ} (hr₀ : 0 < r₀) (hn : 0 < n)
    (t : ℝ) :
    inclinationOf
      (specificAngularMomentum (circularEquatorialPos r₀ n t) (circularEquatorialVel r₀ n t)) =
      0 := by
  rw [specificAngularMomentum_circularEquatorial]
  have hh2 : 0 < r₀ ^ 2 * n := mul_pos (sq_pos_of_pos hr₀) hn
  have hne : (![0, 0, r₀ ^ 2 * n] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h2
    exact hh2.ne' h2
  have hnorm : vecNorm (![0, 0, r₀ ^ 2 * n] : Fin 3 → ℝ) = r₀ ^ 2 * n := by
    rw [vecNorm_vec3_eq_sqrt, mul_zero, zero_add, zero_add, ← sq, Real.sqrt_sq hh2.le]
  rw [inclinationOf_def]; split_ifs with h0
  · exact False.elim (hne h0)
  · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hnorm, div_self hh2.ne',
      Real.arccos_one]

/-- **Inclined elliptical state witness**: at `μ = 1`, `r = ![1, 0, 0]`, `v = ![0, 1, 1 / 2]`,
the extracted `ClassicalOrbitalElements` satisfies `0 < e < 1` (`e = 1 / 4`),
`0 < i < π / 2`, and `a = 4 / 3`. -/
private theorem inclinedEllipticalState_witness :
    let el := orbitalElementsOfState 1 ![1, 0, 0] ![0, 1, 1 / 2]
    el.eccentricity = 1 / 4 ∧ (0 < el.eccentricity ∧ el.eccentricity < 1) ∧
      (0 < el.inclination ∧ el.inclination < Real.pi / 2) ∧ el.semiMajorAxis = 4 / 3 := by
  intro el
  let r : Fin 3 → ℝ := ![1, 0, 0]; let v : Fin 3 → ℝ := ![0, 1, 1 / 2]
  have hnorm : vecNorm r = 1 := by rw [vecNorm_vec3_eq_sqrt]; norm_num
  have hvv : v ⬝ᵥ v = 5 / 4 := by rw [vec3_dotProduct_eq]; norm_num [v]
  have hrv : r ⬝ᵥ v = 0 := by rw [vec3_dotProduct_eq]; norm_num [r, v]
  have heVec : eccentricityVector 1 r v = ![1 / 4, 0, 0] := by
    rw [eccentricityVector_eq_smul_sub, hnorm, hvv, hrv]; ext i; fin_cases i <;> norm_num [r, v]
  have he : el.eccentricity = 1 / 4 := by
    rw [orbitalElementsOfState_eccentricity, keplerEccentricity_def, heVec, vecNorm_vec3_eq_sqrt,
      show (1 / 4 : ℝ) * (1 / 4) + 0 * 0 + 0 * 0 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hh : specificAngularMomentum r v = ![0, -1 / 2, 1] := by
    ext i; fin_cases i <;> norm_num [specificAngularMomentum_def, cross_apply, r, v]
  have hh_ne : specificAngularMomentum r v ≠ 0 := by
    rw [hh]; intro h0; have h2 := congrFun h0 2; norm_num at h2
  have hh_norm : vecNorm (specificAngularMomentum r v) = Real.sqrt 5 / 2 := by
    rw [hh, vecNorm_vec3_eq_sqrt]
    rw [show (0 : ℝ) * 0 + (-1 / 2) * (-1 / 2) + 1 * 1 = 5 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hi : el.inclination = Real.arccos (2 / Real.sqrt 5) := by
    rw [orbitalElementsOfState_inclination, inclinationOf_def]; split_ifs with h0
    · exact False.elim (hh_ne h0)
    · rw [hh_norm, hh]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        div_div_eq_mul_div, one_mul]
  have hcos_pos : 0 < 2 / Real.sqrt 5 := div_pos two_pos (Real.sqrt_pos.mpr (by norm_num))
  have hcos_lt : 2 / Real.sqrt 5 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi_bounds : 0 < el.inclination ∧ el.inclination < Real.pi / 2 := by
    rw [hi]; refine ⟨?_, ?_⟩
    · rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) hcos_lt le_rfl
    · rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by linarith) hcos_pos hcos_lt.le
  have ha : el.semiMajorAxis = 4 / 3 := by
    rw [orbitalElementsOfState_semiMajorAxis, visVivaSemiMajorAxis_def, specificOrbitalEnergy_def,
      hnorm, hvv]; norm_num
  exact ⟨he, ⟨by rw [he]; norm_num, by rw [he]; norm_num⟩, hi_bounds, ha⟩

/-- **Sharpness witness for negative-energy eccentricity bound**: for `μ = 1`, `r = ![1, 0, 0]`,
and `v = ![0, 2, 0]`, the specific orbital energy is positive (`1`) and
`keplerEccentricity 1 r v = 3 > 1` (hyperbolic escape). -/
private theorem hyperbolicState_keplerEccentricity_gt_one_witness :
    0 < specificOrbitalEnergy 1 ![1, 0, 0] ![0, 2, 0] ∧
      1 < keplerEccentricity 1 ![1, 0, 0] ![0, 2, 0] := by
  let r : Fin 3 → ℝ := ![1, 0, 0]; let v : Fin 3 → ℝ := ![0, 2, 0]
  have hnorm : vecNorm r = 1 := by rw [vecNorm_vec3_eq_sqrt]; norm_num
  have hvv : v ⬝ᵥ v = 4 := by rw [vec3_dotProduct_eq]; norm_num [v]
  have hrv : r ⬝ᵥ v = 0 := by rw [vec3_dotProduct_eq]; norm_num [r, v]
  have heVec : eccentricityVector 1 r v = ![3, 0, 0] := by
    rw [eccentricityVector_eq_smul_sub, hnorm, hvv, hrv]; ext i; fin_cases i <;> norm_num [r, v]
  refine ⟨by rw [specificOrbitalEnergy_def, hnorm, hvv]; norm_num, ?_⟩
  rw [keplerEccentricity_def, heVec, vecNorm_vec3_eq_sqrt,
    show (3 : ℝ) * 3 + 0 * 0 + 0 * 0 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Witnesses

end PaperLib.Dynamics
