module

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Saddle-Focus Equilibria, Spectral Invariants, and Shilnikov Cylinder Flows

This module develops the linear algebra, spectral theory, cubic Vieta invariants, explicit
three-dimensional spiral cylinder flow, invariant manifolds, and concrete witnesses for
three-dimensional Shilnikov saddle-focus equilibria in `PaperLib.Dynamics`:

1. **Three-dimensional linear saddle-focus operator and complexified spectrum
   (`PaperLib.Dynamics.saddleFocusMatrix`, `PaperLib.Dynamics.saddleFocusLinear`,
   `PaperLib.Dynamics.charpoly_saddleFocusLinear`,
   `PaperLib.Dynamics.complexifiedSpectrum_saddleFocusLinear`,
   `PaperLib.Dynamics.isHyperbolicSingularity_saddleFocusLinear`)**: the block-diagonal real matrix
   $\mathrm{diag}\bigl(\begin{smallmatrix} -\rho & -\omega \\ \omega & -\rho \end{smallmatrix},
   \lambda\bigr)$, its induced continuous linear operator on `EuclideanSpace ℝ (Fin 3)` with
   $\mathbb{Z}_2$-equivariance and explicit Euclidean Lipschitz bound, its exact real
   characteristic polynomial $(X - \lambda)((X + \rho)^2 + \omega^2)$, its complexified spectrum
   $\{-\rho + i\omega, -\rho - i\omega, \lambda\}$, and hyperbolicity whenever $\rho \neq 0$ and
   $\lambda \neq 0$.
2. **Saddle invariants and the cubic Vieta spectral criterion (`PaperLib.Dynamics.saddleIndex`,
   `PaperLib.Dynamics.saddleValue`, `PaperLib.Dynamics.saddleDiv`,
   `PaperLib.Dynamics.IsShilnikovSaddleFocus`, `PaperLib.Dynamics.monicCubicPoly`,
   `PaperLib.Dynamics.monicCubicPoly_eq_saddleFocus_factor`,
   `PaperLib.Dynamics.saddleDiv_zero_iff_trace_zero`,
   `PaperLib.Dynamics.cubic_vieta_saddleIndex_eq`)**: the saddle index $\nu = \rho / \lambda$,
   saddle value $\sigma = \lambda - \rho$, divergence $\lambda - 2\rho$, Shilnikov regime
   $0 < \rho < \lambda$ with $\omega > 0$, monic cubic factor identification, trace-vanishing
   characterization $\nu = 1/2 \iff \lambda - 2\rho = 0$, and the Vieta polynomial and
   dimensionless ratio relations along level sets $\rho = \xi \lambda$ (including $\xi = 1$).
3. **Explicit 3D spiral trajectory, global flow, and invariant manifolds
   (`PaperLib.Dynamics.saddleFocusTrajectory`, `PaperLib.Dynamics.hasDerivAt_saddleFocusTrajectory`,
   `PaperLib.Dynamics.saddleFocusFlow`, `PaperLib.Dynamics.saddleFocusFlow_eq_flowOfLipschitz`,
   `PaperLib.Dynamics.saddleFocusFlow_neg`, `PaperLib.Dynamics.normSq_xy_saddleFocusFlow`,
   `PaperLib.Dynamics.stableSet_saddleFocusFlow`,
   `PaperLib.Dynamics.unstableSet_saddleFocusFlow`)**: closed-form exponential-trigonometric
   solution curves on `EuclideanSpace ℝ (Fin 3)`, exact verification against
   `TauCeti.flowOfLipschitz`, $\mathbb{Z}_2$-equivariance, radial contraction identity
   $x_0(t)^2 + x_1(t)^2 = e^{-2\rho t}(x_0^2 + x_1^2)$, and exact identification of the stable
   plane $\{x \mid x_2 = 0\}$ and unstable line $\{x \mid x_0 = x_1 = 0\}$ when $\rho, \lambda > 0$.
4. **Non-degenerate and sharpness witnesses (`PaperLib.Dynamics.isShilnikovSaddleFocus_one_one_two`,
   `PaperLib.Dynamics.not_isShilnikovSaddleFocus_two_one_one`,
   `PaperLib.Dynamics.not_isHyperbolicSingularity_saddleFocusLinear_zero_rho`,
   `PaperLib.Dynamics.not_isHyperbolicSingularity_saddleFocusLinear_zero_lam`)**: explicit Shilnikov
   saddle-focus witness at $(\rho, \omega, \lambda) = (1, 1, 2)$ with $\nu = 1/2$ and spiral
   trajectory on `EuclideanSpace ℝ (Fin 3)`, failure of $\nu < 1$ at $(2, 1, 1)$, and sharpness of
   the nonvanishing real-part conditions.

## Main definitions

* `PaperLib.Dynamics.saddleFocusMatrix`, `PaperLib.Dynamics.saddleFocusLinear`: block-diagonal
  $3 \times 3$ saddle-focus matrix and induced continuous linear operator on
  `EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.Dynamics.saddleIndex`, `PaperLib.Dynamics.saddleValue`, `PaperLib.Dynamics.saddleDiv`,
  `PaperLib.Dynamics.IsShilnikovSaddleFocus`: saddle index $\nu = \rho / \lambda$, saddle value
  $\sigma = \lambda - \rho$, divergence $\lambda - 2\rho$, and Shilnikov regime predicate.
* `PaperLib.Dynamics.monicCubicPoly`: monic real cubic polynomial $X^3 + c_2 X^2 + c_1 X + c_0$.
* `PaperLib.Dynamics.saddleFocusTrajectory`, `PaperLib.Dynamics.saddleFocusFlow`: explicit
  spiral trajectory and global continuous $\mathbb{R}$-flow on `EuclideanSpace ℝ (Fin 3)`.

## Main results

* `PaperLib.Dynamics.saddleFocusLinear_neg`, `PaperLib.Dynamics.norm_sq_saddleFocusLinear`,
  `PaperLib.Dynamics.lipschitzWith_saddleFocusLinear`,
  `PaperLib.Dynamics.charpoly_saddleFocusLinear`,
  `PaperLib.Dynamics.complexifiedSpectrum_saddleFocusLinear`,
  `PaperLib.Dynamics.isHyperbolicSingularity_saddleFocusLinear`.
* `PaperLib.Dynamics.isShilnikovSaddleFocus_iff_saddleValue_pos`,
  `PaperLib.Dynamics.monicCubicPoly_eq_saddleFocus_factor`,
  `PaperLib.Dynamics.trace_saddleFocusMatrix`, `PaperLib.Dynamics.saddleDiv_zero_iff_trace_zero`,
  `PaperLib.Dynamics.saddleIndex_eq_half_iff`, `PaperLib.Dynamics.cubic_vieta_saddleIndex_eq`,
  `PaperLib.Dynamics.cubic_vieta_saddleIndex_div_eq`,
  `PaperLib.Dynamics.cubic_vieta_saddleIndex_one_eq`,
  `PaperLib.Dynamics.cubic_vieta_saddleIndex_one_div_eq`.
* `PaperLib.Dynamics.hasDerivAt_saddleFocusTrajectory`,
  `PaperLib.Dynamics.saddleFocusFlow_eq_flowOfLipschitz`, `PaperLib.Dynamics.saddleFocusFlow_neg`,
  `PaperLib.Dynamics.normSq_xy_saddleFocusFlow`, `PaperLib.Dynamics.stableSet_saddleFocusFlow`,
  `PaperLib.Dynamics.unstableSet_saddleFocusFlow`.
* `PaperLib.Dynamics.isShilnikovSaddleFocus_one_one_two`,
  `PaperLib.Dynamics.not_isShilnikovSaddleFocus_two_one_one`,
  `PaperLib.Dynamics.not_isHyperbolicSingularity_saddleFocusLinear_zero_rho`,
  `PaperLib.Dynamics.not_isHyperbolicSingularity_saddleFocusLinear_zero_lam`.

## References

* L. P. Shilnikov, *A contribution to the problem of the structure of an extended neighborhood of a
  rough equilibrium state of saddle-focus type*, Math. USSR-Sb. (1970),
  `doi:10.1070/sm1970v010n01abeh001588`.
* L. P. Shilnikov, A. L. Shilnikov, D. V. Turaev, and L. O. Chua, *Methods of Qualitative Theory
  in Nonlinear Dynamics*, World Scientific, Singapore, 2001, `doi:10.1142/9789812798558`.
* Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences **112**, Springer-Verlag, New York, 2004, `doi:10.1007/978-1-4757-3978-7`.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-1140-2`.
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology
open _root_.Dynamics
open scoped NNReal

/-! ### Three-dimensional linear saddle-focus operator and complexified spectrum -/

section LinearSaddleFocus

/-- The $3 \times 3$ real block-diagonal saddle-focus matrix
$\mathrm{diag}\bigl(\begin{smallmatrix} -\rho & -\omega \\ \omega & -\rho \end{smallmatrix},
\lambda\bigr)$. -/
def saddleFocusMatrix (ρ ω lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -ρ
    | 0, 1 => -ω
    | 1, 0 => ω
    | 1, 1 => -ρ
    | 2, 2 => lam
    | _, _ => 0

/-- Definitional equality for `PaperLib.Dynamics.saddleFocusMatrix`. -/
lemma saddleFocusMatrix_def (ρ ω lam : ℝ) :
    saddleFocusMatrix ρ ω lam =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -ρ
        | 0, 1 => -ω
        | 1, 0 => ω
        | 1, 1 => -ρ
        | 2, 2 => lam
        | _, _ => 0 :=
  by rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.saddleFocusMatrix`. -/
@[simp, grind =]
lemma saddleFocusMatrix_apply (ρ ω lam : ℝ) (i j : Fin 3) :
    saddleFocusMatrix ρ ω lam i j =
      match i, j with
      | 0, 0 => -ρ
      | 0, 1 => -ω
      | 1, 0 => ω
      | 1, 1 => -ρ
      | 2, 2 => lam
      | _, _ => 0 :=
  by rfl

/-- The continuous $\mathbb{R}$-linear saddle-focus operator on `EuclideanSpace ℝ (Fin 3)` induced
by `PaperLib.Dynamics.saddleFocusMatrix`. -/
noncomputable def saddleFocusLinear (ρ ω lam : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (saddleFocusMatrix ρ ω lam))

/-- Definitional equality for `PaperLib.Dynamics.saddleFocusLinear`. -/
lemma saddleFocusLinear_def (ρ ω lam : ℝ) :
    saddleFocusLinear ρ ω lam =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (saddleFocusMatrix ρ ω lam)) :=
  by rfl

/-- First coordinate of `PaperLib.Dynamics.saddleFocusLinear`:
$(L x)_0 = -\rho x_0 - \omega x_1$. -/
@[simp, grind =]
lemma saddleFocusLinear_apply_zero (ρ ω lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusLinear ρ ω lam x 0 = -ρ * x 0 - ω * x 1 := by
  change Matrix.mulVec (saddleFocusMatrix ρ ω lam) x.ofLp 0 = -ρ * x 0 - ω * x 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, saddleFocusMatrix_apply]
  ring

/-- Second coordinate of `PaperLib.Dynamics.saddleFocusLinear`:
$(L x)_1 = \omega x_0 - \rho x_1$. -/
@[simp, grind =]
lemma saddleFocusLinear_apply_one (ρ ω lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusLinear ρ ω lam x 1 = ω * x 0 - ρ * x 1 := by
  change Matrix.mulVec (saddleFocusMatrix ρ ω lam) x.ofLp 1 = ω * x 0 - ρ * x 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, saddleFocusMatrix_apply]
  ring

/-- Third coordinate of `PaperLib.Dynamics.saddleFocusLinear`: $(L x)_2 = \lambda x_2$. -/
@[simp, grind =]
lemma saddleFocusLinear_apply_two (ρ ω lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusLinear ρ ω lam x 2 = lam * x 2 := by
  change Matrix.mulVec (saddleFocusMatrix ρ ω lam) x.ofLp 2 = lam * x 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, saddleFocusMatrix_apply]
  ring

/-- Odd $\mathbb{Z}_2$-symmetry of the linear saddle-focus operator: $L(-x) = -L(x)$. -/
theorem saddleFocusLinear_neg (ρ ω lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusLinear ρ ω lam (-x) = -saddleFocusLinear ρ ω lam x :=
  map_neg (saddleFocusLinear ρ ω lam) x

/-- Exact squared Euclidean norm of `PaperLib.Dynamics.saddleFocusLinear`:
$\|L x\|_2^2 = (\rho^2 + \omega^2)(x_0^2 + x_1^2) + \lambda^2 x_2^2$. -/
theorem norm_sq_saddleFocusLinear (ρ ω lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖saddleFocusLinear ρ ω lam x‖ ^ 2 =
      (ρ ^ 2 + ω ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + lam ^ 2 * x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, saddleFocusLinear_apply_zero,
    saddleFocusLinear_apply_one, saddleFocusLinear_apply_two]
  ring

/-- Global Euclidean Lipschitz bound for `PaperLib.Dynamics.saddleFocusLinear` with constant
$\sqrt{\max(\rho^2 + \omega^2, \lambda^2)}$. -/
theorem lipschitzWith_saddleFocusLinear (ρ ω lam : ℝ) :
    LipschitzWith (Real.toNNReal (Real.sqrt (max (ρ ^ 2 + ω ^ 2) (lam ^ 2))))
      (fun x ↦ saddleFocusLinear ρ ω lam x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  set M : ℝ := max (ρ ^ 2 + ω ^ 2) (lam ^ 2)
  have hM0 : 0 ≤ M := le_max_of_le_right (sq_nonneg lam)
  have hsqrt0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  rw [Real.coe_toNNReal _ hsqrt0, dist_eq_norm, dist_eq_norm, ← map_sub]
  rw [← Real.sqrt_sq (norm_nonneg (saddleFocusLinear ρ ω lam (x - y)))]
  have hsq_le : ‖saddleFocusLinear ρ ω lam (x - y)‖ ^ 2 ≤ (Real.sqrt M * ‖x - y‖) ^ 2 := by
    rw [norm_sq_saddleFocusLinear, mul_pow, Real.sq_sqrt hM0, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    have h1 : ρ ^ 2 + ω ^ 2 ≤ M := le_max_left _ _
    have h2 : lam ^ 2 ≤ M := le_max_right _ _
    nlinarith [sq_nonneg ((x - y) 0), sq_nonneg ((x - y) 1), sq_nonneg ((x - y) 2)]
  calc
    Real.sqrt (‖saddleFocusLinear ρ ω lam (x - y)‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt M * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt M * ‖x - y‖ := Real.sqrt_sq (mul_nonneg hsqrt0 (norm_nonneg _))

/-- Characteristic polynomial of `PaperLib.Dynamics.saddleFocusLinear`:
$\chi_L(X) = (X - \lambda)\bigl((X + \rho)^2 + \omega^2\bigr)$. -/
theorem charpoly_saddleFocusLinear (ρ ω lam : ℝ) :
    (saddleFocusLinear ρ ω lam).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C lam) *
        ((Polynomial.X + Polynomial.C ρ) ^ 2 + Polynomial.C (ω ^ 2)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix _ b]
  change (LinearMap.toMatrix b b (Matrix.toLin b b (saddleFocusMatrix ρ ω lam))).charpoly = _
  rw [LinearMap.toMatrix_toLin, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    saddleFocusMatrix_apply, map_neg, map_zero, map_pow]
  ring

/-- Complexified spectrum of `PaperLib.Dynamics.saddleFocusLinear`:
$\sigma_{\mathbb{C}}(L_{\mathbb{C}}) = \{-\rho + i\omega,\, -\rho - i\omega,\, \lambda\}$. -/
theorem complexifiedSpectrum_saddleFocusLinear (ρ ω lam : ℝ) :
    complexifiedSpectrum (saddleFocusLinear ρ ω lam).toLinearMap =
      {(-ρ : ℂ) + ω * Complex.I, (-ρ : ℂ) - ω * Complex.I, (lam : ℂ)} := by
  ext z
  rw [mem_complexifiedSpectrum_iff_aeval_charpoly, charpoly_saddleFocusLinear]
  simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap]
  have hfac : (z + (ρ : ℂ)) ^ 2 + (ω : ℂ) ^ 2 =
      (z - ((-ρ : ℂ) + (ω : ℂ) * Complex.I)) * (z - ((-ρ : ℂ) - (ω : ℂ) * Complex.I)) := by
    calc
      (z + (ρ : ℂ)) ^ 2 + (ω : ℂ) ^ 2
          = (z + (ρ : ℂ)) ^ 2 - ((ω : ℂ) * Complex.I) ^ 2 := by
              rw [mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add]
      _ = (z - ((-ρ : ℂ) + (ω : ℂ) * Complex.I)) * (z - ((-ρ : ℂ) - (ω : ℂ) * Complex.I)) := by
              ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Whenever $\rho \neq 0$ and $\lambda \neq 0$, the origin is a hyperbolic singularity of the
linear saddle-focus vector field `PaperLib.Dynamics.saddleFocusLinear`. -/
theorem isHyperbolicSingularity_saddleFocusLinear {ρ ω lam : ℝ} (hρ : ρ ≠ 0)
    (hlam : lam ≠ 0) :
    IsHyperbolicSingularity (fun x ↦ saddleFocusLinear ρ ω lam x) 0 := by
  rw [isHyperbolicSingularity_iff]
  refine ⟨(saddleFocusLinear ρ ω lam).differentiableAt, map_zero _, ?_⟩
  rw [(saddleFocusLinear ρ ω lam).hasFDerivAt.fderiv, complexifiedSpectrum_saddleFocusLinear]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simp [hρ]
  · simp [hρ]
  · simp [hlam]

end LinearSaddleFocus

/-! ### Saddle invariants and the cubic Vieta spectral criterion -/

section SaddleInvariantsAndVieta

/-- The saddle index $\nu(\rho, \lambda) \coloneqq \rho / \lambda$ of a 3D saddle-focus
(intended for $\lambda > 0$). -/
noncomputable def saddleIndex (ρ lam : ℝ) : ℝ :=
  ρ / lam

/-- Definitional equality for `PaperLib.Dynamics.saddleIndex`. -/
lemma saddleIndex_def (ρ lam : ℝ) :
    saddleIndex ρ lam = ρ / lam :=
  by rfl

/-- The saddle value $\sigma(\rho, \lambda) \coloneqq \lambda - \rho$ of a 3D saddle-focus. -/
def saddleValue (ρ lam : ℝ) : ℝ :=
  lam - ρ

/-- Definitional equality for `PaperLib.Dynamics.saddleValue`. -/
lemma saddleValue_def (ρ lam : ℝ) :
    saddleValue ρ lam = lam - ρ :=
  by rfl

/-- The trace (volume divergence) $\lambda - 2\rho$ of the 3D saddle-focus matrix. -/
def saddleDiv (ρ lam : ℝ) : ℝ :=
  lam - 2 * ρ

/-- Definitional equality for `PaperLib.Dynamics.saddleDiv`. -/
lemma saddleDiv_def (ρ lam : ℝ) :
    saddleDiv ρ lam = lam - 2 * ρ :=
  by rfl

/-- Predicate that $(\rho, \omega, \lambda)$ defines a Shilnikov saddle-focus equilibrium:
$\rho > 0$, $\omega > 0$, $\lambda > 0$, and $\nu = \rho / \lambda < 1$. -/
def IsShilnikovSaddleFocus (ρ ω lam : ℝ) : Prop :=
  0 < ρ ∧ 0 < ω ∧ 0 < lam ∧ ρ / lam < 1

/-- Definitional equality for `PaperLib.Dynamics.IsShilnikovSaddleFocus`. -/
lemma isShilnikovSaddleFocus_def (ρ ω lam : ℝ) :
    IsShilnikovSaddleFocus ρ ω lam = (0 < ρ ∧ 0 < ω ∧ 0 < lam ∧ ρ / lam < 1) :=
  by rfl

/-- Characterization of `PaperLib.Dynamics.IsShilnikovSaddleFocus`. -/
@[grind =]
lemma isShilnikovSaddleFocus_iff {ρ ω lam : ℝ} :
    IsShilnikovSaddleFocus ρ ω lam ↔ 0 < ρ ∧ 0 < ω ∧ 0 < lam ∧ ρ / lam < 1 :=
  by rfl

/-- Equivalence between the Shilnikov saddle-index inequality $\rho / \lambda < 1$ and positivity
of the saddle value $\sigma = \lambda - \rho > 0$ (when $\lambda > 0$). -/
theorem isShilnikovSaddleFocus_iff_saddleValue_pos {ρ ω lam : ℝ} :
    IsShilnikovSaddleFocus ρ ω lam ↔ 0 < ρ ∧ 0 < ω ∧ 0 < lam ∧ 0 < saddleValue ρ lam := by
  rw [isShilnikovSaddleFocus_iff, saddleValue_def]
  constructor
  · rintro ⟨hρ, hω, hlam, hnu⟩
    refine ⟨hρ, hω, hlam, ?_⟩
    rw [div_lt_one hlam] at hnu
    linarith
  · rintro ⟨hρ, hω, hlam, hval⟩
    refine ⟨hρ, hω, hlam, ?_⟩
    rw [div_lt_one hlam]
    linarith

/-- Every Shilnikov saddle-focus parameter triple $(\rho, \omega, \lambda)$ yields a hyperbolic
singularity of `PaperLib.Dynamics.saddleFocusLinear` at $0$. -/
theorem IsShilnikovSaddleFocus.isHyperbolicSingularity {ρ ω lam : ℝ}
    (h : IsShilnikovSaddleFocus ρ ω lam) :
    IsHyperbolicSingularity (fun x ↦ saddleFocusLinear ρ ω lam x) 0 :=
  isHyperbolicSingularity_saddleFocusLinear h.1.ne' h.2.2.1.ne'

/-- Monic real cubic polynomial $X^3 + c_2 X^2 + c_1 X + c_0$. -/
noncomputable def monicCubicPoly (c₂ c₁ c₀ : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₀

/-- Definitional equality for `PaperLib.Dynamics.monicCubicPoly`. -/
lemma monicCubicPoly_def (c₂ c₁ c₀ : ℝ) :
    monicCubicPoly c₂ c₁ c₀ =
      Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ :=
  by rfl

/-- Pointwise polynomial evaluation of `PaperLib.Dynamics.monicCubicPoly`. -/
@[simp, grind =]
lemma eval_monicCubicPoly (c₂ c₁ c₀ x : ℝ) :
    (monicCubicPoly c₂ c₁ c₀).eval x = x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ := by
  rw [monicCubicPoly_def]
  simp

/-- Expansion of the saddle-focus characteristic polynomial in standard monic cubic form. -/
theorem monicCubicPoly_eq_saddleFocus_factor (ρ ω lam : ℝ) :
    (Polynomial.X - Polynomial.C lam) *
        ((Polynomial.X + Polynomial.C ρ) ^ 2 + Polynomial.C (ω ^ 2)) =
      monicCubicPoly (2 * ρ - lam) (ρ ^ 2 + ω ^ 2 - 2 * ρ * lam) (-lam * (ρ ^ 2 + ω ^ 2)) := by
  rw [monicCubicPoly_def]
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, Polynomial.C_ofNat]
  ring

/-- The matrix trace of `PaperLib.Dynamics.saddleFocusMatrix` equals
`PaperLib.Dynamics.saddleDiv`. -/
theorem trace_saddleFocusMatrix (ρ ω lam : ℝ) :
    (saddleFocusMatrix ρ ω lam).trace = saddleDiv ρ lam := by
  rw [Matrix.trace, Fin.sum_univ_three, saddleDiv_def]
  simp only [Matrix.diag_apply, saddleFocusMatrix_apply]
  ring

/-- Vanishing of the trace-negated cubic coefficient $c_2 = 2\rho - \lambda$ is equivalent to
vanishing of the divergence $\lambda - 2\rho$. -/
theorem saddleDiv_zero_iff_trace_zero (ρ lam : ℝ) :
    2 * ρ - lam = 0 ↔ saddleDiv ρ lam = 0 := by
  rw [saddleDiv_def]
  constructor <;> intro h <;> linarith

/-- When $\lambda > 0$, the critical saddle index $\nu(\rho, \lambda) = 1/2$ holds if and only if
the trace coefficient $2\rho - \lambda$ vanishes. -/
theorem saddleIndex_eq_half_iff {ρ lam : ℝ} (hlam : 0 < lam) :
    saddleIndex ρ lam = 1 / 2 ↔ 2 * ρ - lam = 0 := by
  rw [saddleIndex_def, div_eq_div_iff hlam.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

/-- **Cubic Vieta Spectral Criterion.** Along the level set $\rho = \xi \lambda$ of the
saddle-focus characteristic cubic $X^3 + c_2 X^2 + c_1 X + c_0$, one has
$(1 - 2\xi)\lambda = -c_2$ and $c_2 c_1 (1 - 2\xi)^2 - (1 - 2\xi)^3 c_0 + 2\xi c_2^3 = 0$. -/
theorem cubic_vieta_saddleIndex_eq {ρ ω lam ξ c₂ c₁ c₀ : ℝ}
    (hc₂ : c₂ = 2 * ρ - lam) (hc₁ : c₁ = ρ ^ 2 + ω ^ 2 - 2 * ρ * lam)
    (hc₀ : c₀ = -lam * (ρ ^ 2 + ω ^ 2)) (hρ : ρ = ξ * lam) :
    (1 - 2 * ξ) * lam = -c₂ ∧
      c₂ * c₁ * (1 - 2 * ξ) ^ 2 - (1 - 2 * ξ) ^ 3 * c₀ + 2 * ξ * c₂ ^ 3 = 0 := by
  subst hc₂ hc₁ hc₀ hρ
  constructor <;> ring

/-- **Division-Form Cubic Vieta Spectral Criterion.** When $1 - 2\xi \neq 0$ and $c_2 \neq 0$,
the Vieta identity expresses $c_0 / c_2^3$ affine-linearly in $c_1 / c_2^2$:
$c_0 / c_2^3 = c_1 / \bigl(c_2^2 (1 - 2\xi)\bigr) + 2\xi / (1 - 2\xi)^3$. -/
theorem cubic_vieta_saddleIndex_div_eq {ρ ω lam ξ c₂ c₁ c₀ : ℝ}
    (hc₂ : c₂ = 2 * ρ - lam) (hc₁ : c₁ = ρ ^ 2 + ω ^ 2 - 2 * ρ * lam)
    (hc₀ : c₀ = -lam * (ρ ^ 2 + ω ^ 2)) (hρ : ρ = ξ * lam)
    (hξ : 1 - 2 * ξ ≠ 0) (hc₂_ne : c₂ ≠ 0) :
    c₀ / c₂ ^ 3 = c₁ / (c₂ ^ 2 * (1 - 2 * ξ)) + 2 * ξ / (1 - 2 * ξ) ^ 3 := by
  have hpoly := (cubic_vieta_saddleIndex_eq hc₂ hc₁ hc₀ hρ).2
  field_simp [hc₂_ne, hξ]
  linarith

/-- **Critical Saddle-Index ($\xi = 1$) Vieta Specialization.** When $\rho = \lambda$, the cubic
coefficients satisfy $\lambda = c_2$ and $c_0 + c_2 c_1 + 2 c_2^3 = 0$. -/
theorem cubic_vieta_saddleIndex_one_eq {ρ ω lam c₂ c₁ c₀ : ℝ}
    (hc₂ : c₂ = 2 * ρ - lam) (hc₁ : c₁ = ρ ^ 2 + ω ^ 2 - 2 * ρ * lam)
    (hc₀ : c₀ = -lam * (ρ ^ 2 + ω ^ 2)) (hρ : ρ = lam) :
    lam = c₂ ∧ c₀ + c₂ * c₁ + 2 * c₂ ^ 3 = 0 := by
  have h := cubic_vieta_saddleIndex_eq hc₂ hc₁ hc₀ (ξ := 1) (by simpa using hρ)
  refine ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Division-Form $\xi = 1$ Vieta Specialization.** When $\rho = \lambda$ and $c_2 \neq 0$,
$c_0 / c_2^3 + c_1 / c_2^2 + 2 = 0$. -/
theorem cubic_vieta_saddleIndex_one_div_eq {ρ ω lam c₂ c₁ c₀ : ℝ}
    (hc₂ : c₂ = 2 * ρ - lam) (hc₁ : c₁ = ρ ^ 2 + ω ^ 2 - 2 * ρ * lam)
    (hc₀ : c₀ = -lam * (ρ ^ 2 + ω ^ 2)) (hρ : ρ = lam) (hc₂_ne : c₂ ≠ 0) :
    c₀ / c₂ ^ 3 + c₁ / c₂ ^ 2 + 2 = 0 := by
  have h := cubic_vieta_saddleIndex_one_eq hc₂ hc₁ hc₀ hρ
  field_simp [hc₂_ne]
  linarith [h.2]

end SaddleInvariantsAndVieta

/-! ### Explicit 3D spiral trajectory, global flow, and invariant manifolds -/

section ExplicitSpiralFlow

/-- Explicit 3D linear saddle-focus trajectory through $x_0 \in \mathbb{R}^3$ at time $t$:
$\bigl(e^{-\rho t}(x_0 \cos\omega t - x_1 \sin\omega t),\;
e^{-\rho t}(x_1 \cos\omega t + x_0 \sin\omega t),\; e^{\lambda t} x_2\bigr)$. -/
noncomputable def saddleFocusTrajectory (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    Real.exp (-ρ * t) * (x₀ 0 * Real.cos (ω * t) - x₀ 1 * Real.sin (ω * t)),
    Real.exp (-ρ * t) * (x₀ 1 * Real.cos (ω * t) + x₀ 0 * Real.sin (ω * t)),
    Real.exp (lam * t) * x₀ 2
  ]

/-- Definitional equality for `PaperLib.Dynamics.saddleFocusTrajectory`. -/
lemma saddleFocusTrajectory_def (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    saddleFocusTrajectory ρ ω lam x₀ t =
      WithLp.toLp 2 ![
        Real.exp (-ρ * t) * (x₀ 0 * Real.cos (ω * t) - x₀ 1 * Real.sin (ω * t)),
        Real.exp (-ρ * t) * (x₀ 1 * Real.cos (ω * t) + x₀ 0 * Real.sin (ω * t)),
        Real.exp (lam * t) * x₀ 2
      ] :=
  by rfl

/-- First coordinate of `PaperLib.Dynamics.saddleFocusTrajectory`. -/
@[simp, grind =]
lemma saddleFocusTrajectory_apply_zero (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    saddleFocusTrajectory ρ ω lam x₀ t 0 =
      Real.exp (-ρ * t) * (x₀ 0 * Real.cos (ω * t) - x₀ 1 * Real.sin (ω * t)) :=
  by rfl

/-- Second coordinate of `PaperLib.Dynamics.saddleFocusTrajectory`. -/
@[simp, grind =]
lemma saddleFocusTrajectory_apply_one (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    saddleFocusTrajectory ρ ω lam x₀ t 1 =
      Real.exp (-ρ * t) * (x₀ 1 * Real.cos (ω * t) + x₀ 0 * Real.sin (ω * t)) :=
  by rfl

/-- Third coordinate of `PaperLib.Dynamics.saddleFocusTrajectory`. -/
@[simp, grind =]
lemma saddleFocusTrajectory_apply_two (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    saddleFocusTrajectory ρ ω lam x₀ t 2 = Real.exp (lam * t) * x₀ 2 :=
  by rfl

/-- Initial condition at $t = 0$ for `PaperLib.Dynamics.saddleFocusTrajectory`. -/
@[simp]
theorem saddleFocusTrajectory_zero (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusTrajectory ρ ω lam x₀ 0 = x₀ := by
  ext i
  fin_cases i <;> simp

/-- Time-addition semigroup law for `PaperLib.Dynamics.saddleFocusTrajectory`. -/
theorem saddleFocusTrajectory_add (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    saddleFocusTrajectory ρ ω lam x₀ (t₁ + t₂) =
      saddleFocusTrajectory ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t₂) t₁ := by
  ext i
  fin_cases i
  · change saddleFocusTrajectory ρ ω lam x₀ (t₁ + t₂) 0 =
        saddleFocusTrajectory ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t₂) t₁ 0
    simp only [saddleFocusTrajectory_apply_zero, saddleFocusTrajectory_apply_one, mul_add,
      Real.exp_add, Real.cos_add, Real.sin_add]
    ring
  · change saddleFocusTrajectory ρ ω lam x₀ (t₁ + t₂) 1 =
        saddleFocusTrajectory ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t₂) t₁ 1
    simp only [saddleFocusTrajectory_apply_zero, saddleFocusTrajectory_apply_one, mul_add,
      Real.exp_add, Real.cos_add, Real.sin_add]
    ring
  · change saddleFocusTrajectory ρ ω lam x₀ (t₁ + t₂) 2 =
        saddleFocusTrajectory ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t₂) t₁ 2
    simp only [saddleFocusTrajectory_apply_two, mul_add, Real.exp_add]
    ring

/-- Every trajectory `PaperLib.Dynamics.saddleFocusTrajectory` solves the linear autonomous ODE
$\dot{\gamma}(t) = L_{\rho, \omega, \lambda}(\gamma(t))$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_saddleFocusTrajectory (ρ ω lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    HasDerivAt (saddleFocusTrajectory ρ ω lam x₀)
      (saddleFocusLinear ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t)) t := by
  have hlin (c : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  have hexp_rho : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (-ρ * Real.exp (-ρ * t)) t := by
    simpa only [Function.comp_def, mul_comm (-ρ)] using
      (Real.hasDerivAt_exp (-ρ * t)).comp t (hlin (-ρ))
  have hexp_lam : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
    simpa only [Function.comp_def, mul_comm lam] using
      (Real.hasDerivAt_exp (lam * t)).comp t (hlin lam)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
    have h := (Real.hasDerivAt_cos (ω * t)).comp t (hlin ω)
    simpa only [Function.comp_def, mul_comm, mul_neg, neg_mul] using h
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    have h := (Real.hasDerivAt_sin (ω * t)).comp t (hlin ω)
    simpa only [Function.comp_def, mul_comm] using h
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ saddleFocusTrajectory ρ ω lam x₀ s i)
        (saddleFocusLinear ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t) i) t := by
    intro i
    fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ saddleFocusTrajectory ρ ω lam x₀ s 0)
        (saddleFocusLinear ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t) 0) t
      have hrot := (hcos.const_mul (x₀ 0)).sub (hsin.const_mul (x₀ 1))
      convert (hexp_rho.mul hrot) using 1
      · ext s
        simp [saddleFocusTrajectory_apply_zero]
      · simp only [Pi.sub_apply, saddleFocusLinear_apply_zero, saddleFocusTrajectory_apply_zero,
          saddleFocusTrajectory_apply_one]
        ring
    · change HasDerivAt (fun s : ℝ ↦ saddleFocusTrajectory ρ ω lam x₀ s 1)
        (saddleFocusLinear ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t) 1) t
      have hrot := (hcos.const_mul (x₀ 1)).add (hsin.const_mul (x₀ 0))
      convert (hexp_rho.mul hrot) using 1
      · ext s
        simp [saddleFocusTrajectory_apply_one]
      · simp only [Pi.add_apply, saddleFocusLinear_apply_one, saddleFocusTrajectory_apply_zero,
          saddleFocusTrajectory_apply_one]
        ring
    · change HasDerivAt (fun s : ℝ ↦ saddleFocusTrajectory ρ ω lam x₀ s 2)
        (saddleFocusLinear ρ ω lam (saddleFocusTrajectory ρ ω lam x₀ t) 2) t
      convert (hexp_lam.mul_const (x₀ 2)) using 1
      · ext s
        simp [saddleFocusTrajectory_apply_two]
      · simp only [saddleFocusLinear_apply_two, saddleFocusTrajectory_apply_two]
        ring
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv).hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord)

/-- The explicit global continuous $\mathbb{R}$-flow on `EuclideanSpace ℝ (Fin 3)` generated by
the linear saddle-focus vector field `PaperLib.Dynamics.saddleFocusLinear`. -/
noncomputable def saddleFocusFlow (ρ ω lam : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun t x := saddleFocusTrajectory ρ ω lam x t
  cont' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp <| continuous_pi fun i ↦ ?_
    have hc0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_snd
    have hc1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_snd
    have hc2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 2 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_snd
    have hexp_r : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-ρ * p.1) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have hcos : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos (ω * p.1) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_fst)
    have hsin : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin (ω * p.1) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_fst)
    fin_cases i
    · exact hexp_r.mul ((hc0.mul hcos).sub (hc1.mul hsin))
    · exact hexp_r.mul ((hc1.mul hcos).add (hc0.mul hsin))
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hc2
  map_add' t₁ t₂ x := saddleFocusTrajectory_add ρ ω lam x t₁ t₂
  map_zero' x := saddleFocusTrajectory_zero ρ ω lam x

/-- Definitional equality for `PaperLib.Dynamics.saddleFocusFlow`. -/
lemma saddleFocusFlow_def (ρ ω lam : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusFlow ρ ω lam t x = saddleFocusTrajectory ρ ω lam x t :=
  by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.saddleFocusFlow`. -/
@[simp, grind =]
lemma saddleFocusFlow_apply (ρ ω lam : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusFlow ρ ω lam t x = saddleFocusTrajectory ρ ω lam x t :=
  by rfl

/-- The explicit flow `PaperLib.Dynamics.saddleFocusFlow` coincides with the Picard–Lindelöf
global Lipschitz flow `TauCeti.flowOfLipschitz` of `PaperLib.Dynamics.saddleFocusLinear`. -/
theorem saddleFocusFlow_eq_flowOfLipschitz (ρ ω lam : ℝ) {K : ℝ≥0}
    (hv : LipschitzWith K (fun x ↦ saddleFocusLinear ρ ω lam x)) :
    saddleFocusFlow ρ ω lam =
      TauCeti.flowOfLipschitz (fun x ↦ saddleFocusLinear ρ ω lam x) hv := by
  apply Flow.ext
  intro t x
  simpa only [saddleFocusFlow_apply, saddleFocusTrajectory_zero] using
    TauCeti.eq_flowOfLipschitz hv (fun s ↦ hasDerivAt_saddleFocusTrajectory ρ ω lam x s) t

/-- $\mathbb{Z}_2$-equivariance of `PaperLib.Dynamics.saddleFocusFlow`:
$\varphi_t(-x) = -\varphi_t(x)$. -/
theorem saddleFocusFlow_neg (ρ ω lam : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    saddleFocusFlow ρ ω lam t (-x) = -saddleFocusFlow ρ ω lam t x := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Exact radial contraction identity in the focal $(x_0, x_1)$-plane along
`PaperLib.Dynamics.saddleFocusFlow`: $x_0(t)^2 + x_1(t)^2 = e^{-2\rho t}(x_0^2 + x_1^2)$. -/
theorem normSq_xy_saddleFocusFlow (ρ ω lam : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (saddleFocusFlow ρ ω lam t x 0) ^ 2 + (saddleFocusFlow ρ ω lam t x 1) ^ 2 =
      Real.exp (-2 * ρ * t) * (x 0 ^ 2 + x 1 ^ 2) := by
  simp only [saddleFocusFlow_apply, saddleFocusTrajectory_apply_zero,
    saddleFocusTrajectory_apply_one]
  have hexp : Real.exp (-ρ * t) ^ 2 = Real.exp (-2 * ρ * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hcs := Real.cos_sq_add_sin_sq (ω * t)
  calc
    (Real.exp (-ρ * t) * (x 0 * Real.cos (ω * t) - x 1 * Real.sin (ω * t))) ^ 2 +
        (Real.exp (-ρ * t) * (x 1 * Real.cos (ω * t) + x 0 * Real.sin (ω * t))) ^ 2
        = Real.exp (-ρ * t) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) *
            (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
    _ = Real.exp (-2 * ρ * t) * (x 0 ^ 2 + x 1 ^ 2) := by rw [hexp, hcs, mul_one]

/-- When $\rho > 0$ and $\lambda > 0$, the stable set $W^s(\varphi, 0)$ of
`PaperLib.Dynamics.saddleFocusFlow` is the horizontal focal plane
$\{x \in \mathbb{R}^3 \mid x_2 = 0\}$. -/
theorem stableSet_saddleFocusFlow {ρ ω lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    Flow.stableSet (saddleFocusFlow ρ ω lam) 0 = {x | x 2 = 0} := by
  ext x
  rw [Flow.mem_stableSet, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hcoord2 : Tendsto (fun t : ℝ ↦ saddleFocusFlow ρ ω lam t x 2) atTop (𝓝 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).continuousAt.tendsto.comp hx).congr'
        (Eventually.of_forall fun _ ↦ rfl)
    have habs : Tendsto (fun t : ℝ ↦ |Real.exp (lam * t) * x 2|) atTop (𝓝 0) := by
      simpa only [saddleFocusFlow_apply, saddleFocusTrajectory_apply_two, abs_zero] using
        hcoord2.abs
    have hle : ∀ᶠ t : ℝ in atTop, |x 2| ≤ |Real.exp (lam * t) * x 2| := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam.le ht)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (abs_nonneg _) hexp
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto habs hle) (abs_nonneg _))
  · intro hx2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖ ^ 2) =
          fun t : ℝ ↦ Real.exp (-2 * ρ * t) * (x 0 ^ 2 + x 1 ^ 2) := by
        ext t
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, normSq_xy_saddleFocusFlow]
        simp [hx2]
      rw [heq]
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * ρ * t)) atTop (𝓝 0) := by
        have hbot : Tendsto (fun t : ℝ ↦ (-2 * ρ) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        exact Real.tendsto_exp_atBot.comp hbot
      simpa only [zero_mul] using hexp.mul_const (x 0 ^ 2 + x 1 ^ 2)
    have hnorm : Tendsto (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    simpa only [sub_zero] using hnorm

/-- When $\rho > 0$ and $\lambda > 0$, the unstable set $W^u(\varphi, 0)$ of
`PaperLib.Dynamics.saddleFocusFlow` is the vertical axis
$\{x \in \mathbb{R}^3 \mid x_0 = 0 \wedge x_1 = 0\}$. -/
theorem unstableSet_saddleFocusFlow {ρ ω lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    Flow.unstableSet (saddleFocusFlow ρ ω lam) 0 = {x | x 0 = 0 ∧ x 1 = 0} := by
  ext x
  rw [Flow.mem_unstableSet, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hnorm_sq : Tendsto (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖ ^ 2) atBot (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖) atBot (𝓝 0) := by
        simpa only [sub_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hx)
      simpa only [zero_pow two_ne_zero] using h0.pow 2
    have hle : ∀ᶠ t : ℝ in atBot, x 0 ^ 2 + x 1 ^ 2 ≤ ‖saddleFocusFlow ρ ω lam t x‖ ^ 2 := by
      refine eventually_atBot.mpr ⟨0, fun t ht ↦ ?_⟩
      have hexp : 1 ≤ Real.exp (-2 * ρ * t) := by
        refine Real.one_le_exp ?_
        have : 0 ≤ (-2 * ρ) * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
        linarith
      have hxy : x 0 ^ 2 + x 1 ^ 2 ≤
          (saddleFocusFlow ρ ω lam t x 0) ^ 2 + (saddleFocusFlow ρ ω lam t x 1) ^ 2 := by
        rw [normSq_xy_saddleFocusFlow]
        exact le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hexp
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith [sq_nonneg (saddleFocusFlow ρ ω lam t x 2)]
    have hsum_le : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := ge_of_tendsto hnorm_sq hle
    exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x 1)]) (sq_nonneg _)),
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x 0)]) (sq_nonneg _))⟩
  · rintro ⟨hx0, hx1⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖ ^ 2) atBot (𝓝 0) := by
      have heq : (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖ ^ 2) =
          fun t : ℝ ↦ (Real.exp (lam * t) * x 2) ^ 2 := by
        ext t
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, normSq_xy_saddleFocusFlow]
        simp [hx0, hx1]
      rw [heq]
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atBot (𝓝 0) := by
        have hbot : Tendsto (fun t : ℝ ↦ lam * t) atBot atBot :=
          Tendsto.const_mul_atBot hlam tendsto_id
        exact Real.tendsto_exp_atBot.comp hbot
      simpa only [zero_mul, zero_pow two_ne_zero] using (hexp.mul_const (x 2)).pow 2
    have hnorm : Tendsto (fun t : ℝ ↦ ‖saddleFocusFlow ρ ω lam t x‖) atBot (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    simpa only [sub_zero] using hnorm

end ExplicitSpiralFlow

/-! ### Non-degenerate and sharpness witnesses -/

section Witnesses

/-- **Non-degenerate Shilnikov Saddle-Focus Witness.** The triple $(\rho, \omega, \lambda) =
(1, 1, 2)$ satisfies `PaperLib.Dynamics.IsShilnikovSaddleFocus` with $\nu(1, 2) = 1/2$, defines a
hyperbolic equilibrium at $0 \in \mathbb{R}^3$, and carries the non-zero stable spiral trajectory
$t \mapsto (e^{-t}\cos t, e^{-t}\sin t, 0)$ through $(1, 0, 0) \in W^s(\varphi, 0)$. -/
theorem isShilnikovSaddleFocus_one_one_two :
    IsShilnikovSaddleFocus 1 1 2 ∧
      saddleIndex 1 2 = 1 / 2 ∧
      IsHyperbolicSingularity (fun x ↦ saddleFocusLinear 1 1 2 x) 0 ∧
      (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
      (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        Flow.stableSet (saddleFocusFlow 1 1 2) 0 ∧
      (∀ t : ℝ,
        saddleFocusFlow 1 1 2 t (WithLp.toLp 2 ![1, 0, 0]) =
          WithLp.toLp 2 ![Real.exp (-t) * Real.cos t, Real.exp (-t) * Real.sin t, 0]) := by
  have hsf : IsShilnikovSaddleFocus 1 1 2 := by
    rw [isShilnikovSaddleFocus_iff]
    norm_num
  refine ⟨hsf, by rw [saddleIndex_def], hsf.isHyperbolicSingularity, ?_, ?_, ?_⟩
  · intro h0
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
    norm_num at hcoord
  · rw [stableSet_saddleFocusFlow (by norm_num) (by norm_num), Set.mem_ofPred_eq]
    norm_num
  · intro t
    ext i
    fin_cases i <;> simp

/-- **Negative Saddle-Index Witness.** The triple $(\rho, \omega, \lambda) = (2, 1, 1)$ fails
`PaperLib.Dynamics.IsShilnikovSaddleFocus` because $\nu(2, 1) = 2 \ge 1$. -/
theorem not_isShilnikovSaddleFocus_two_one_one :
    ¬ IsShilnikovSaddleFocus 2 1 1 := by
  rw [isShilnikovSaddleFocus_iff]
  norm_num

/-- **Hyperbolicity Sharpness ($\rho = 0$).** When $\rho = 0$, `PaperLib.Dynamics.saddleFocusLinear`
has purely imaginary spectrum $\{\pm i\omega\}$ and is not a hyperbolic singularity at $0$. -/
theorem not_isHyperbolicSingularity_saddleFocusLinear_zero_rho (ω lam : ℝ) :
    ¬ IsHyperbolicSingularity (fun x ↦ saddleFocusLinear 0 ω lam x) 0 := by
  intro h
  rw [isHyperbolicSingularity_iff, (saddleFocusLinear 0 ω lam).hasFDerivAt.fderiv,
    complexifiedSpectrum_saddleFocusLinear] at h
  have hmem : ((0 : ℝ) : ℂ) + ω * Complex.I ∈
      ({(-(0 : ℝ) : ℂ) + ω * Complex.I, (-(0 : ℝ) : ℂ) - ω * Complex.I,
        (lam : ℂ)} : Set ℂ) := by
    simp
  exact h.2.2 _ hmem (by simp)

/-- **Hyperbolicity Sharpness ($\lambda = 0$).** When $\lambda = 0$,
`PaperLib.Dynamics.saddleFocusLinear` has eigenvalue $0$ and is not a hyperbolic singularity at
$0$. -/
theorem not_isHyperbolicSingularity_saddleFocusLinear_zero_lam (ρ ω : ℝ) :
    ¬ IsHyperbolicSingularity (fun x ↦ saddleFocusLinear ρ ω 0 x) 0 := by
  intro h
  rw [isHyperbolicSingularity_iff, (saddleFocusLinear ρ ω 0).hasFDerivAt.fderiv,
    complexifiedSpectrum_saddleFocusLinear] at h
  have hmem : ((0 : ℝ) : ℂ) ∈
      ({(-ρ : ℂ) + ω * Complex.I, (-ρ : ℂ) - ω * Complex.I, ((0 : ℝ) : ℂ)} : Set ℂ) := by
    simp
  exact h.2.2 _ hmem Complex.zero_re

end Witnesses

end PaperLib.Dynamics
