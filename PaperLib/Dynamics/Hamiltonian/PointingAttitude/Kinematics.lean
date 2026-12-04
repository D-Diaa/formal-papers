module

public import PaperLib.Dynamics.Hamiltonian.PointingAttitude.Frame
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pointing Attitude Kinematics, Angular Acceleration, and Iterated-Exponential Softmax

Under standard Lean axioms, time-varying differential kinematics of the three-axis pointing
attitude frame `PaperLib.Dynamics.pointingFrame`, closed-form body-frame and spatial-frame angular
velocity and angular acceleration for general time-varying line-of-sight $\rho(t)$ and reference
vector $k(t)$, iterated exponential smooth maximum approximations, and continuous-time softmax
convergence:

1. **General time-varying reference vector $k(t)$ pointing angular velocity**:
   `PaperLib.Dynamics.pointingOmegaZ`, `PaperLib.Dynamics.pointingBodyAngularVel`, and
   `PaperLib.Dynamics.pointingSpatialAngularVel`, together with $\mathrm{SO}(3)$ frame
   transformations, triad component projections, and the constant-reference rational specialization
   `PaperLib.Dynamics.pointingOmegaZ_const_ref`.
2. **Differentiability of the moving pointing frame (`HasDerivAt`)**:
   exact first-order derivatives `PaperLib.Dynamics.hasDerivAt_pointingZ_eq`,
   `PaperLib.Dynamics.hasDerivAt_pointingZ`, `PaperLib.Dynamics.hasDerivAt_pointingX`,
   `PaperLib.Dynamics.hasDerivAt_pointingY`, `PaperLib.Dynamics.hasDerivAt_pointingFrame`, and
   `PaperLib.Dynamics.hasDerivAt_pointingFrame_body`, identifying `Dynamics.spatialAngularVel` and
   `Dynamics.bodyAngularVel` along differentiable trajectories.
3. **General time-varying $k(t)$ pointing angular acceleration**:
   `PaperLib.Dynamics.pointingTransverseAccel`, `PaperLib.Dynamics.pointingAlphaZ`,
   `PaperLib.Dynamics.pointingBodyAngularAccel`, and
   `PaperLib.Dynamics.pointingSpatialAngularAccel`, frame transformations, transverse-acceleration
   derivative reformulation, `HasDerivAt` theorems for `PaperLib.Dynamics.transverseAngularVel`,
   `PaperLib.Dynamics.pointingSpatialAngularVel`, and `PaperLib.Dynamics.pointingBodyAngularVel`,
   and constant-$k$ specializations.
4. **Iterated exponential smooth maximum and continuous-time convergence**:
   `PaperLib.Dynamics.iteratedExp`, strict monotonicity, finite-supremum commutation, tower
   attainment, and continuous-time softmax and double-exponential convergence on compact intervals
   $[t_0, t_f]$ (`PaperLib.Dynamics.tendsto_logIntegralExp_div`,
   `PaperLib.Dynamics.tendsto_iteratedExpApprox_max`).

## Main definitions

- `PaperLib.Dynamics.pointingOmegaZ`, `PaperLib.Dynamics.pointingBodyAngularVel`,
  `PaperLib.Dynamics.pointingSpatialAngularVel`: time-varying boresight spin rate and body/spatial
  angular velocities.
- `PaperLib.Dynamics.pointingTransverseAccel`, `PaperLib.Dynamics.pointingAlphaZ`,
  `PaperLib.Dynamics.pointingBodyAngularAccel`, `PaperLib.Dynamics.pointingSpatialAngularAccel`:
  time-varying transverse, boresight, body, and spatial angular accelerations.
- `PaperLib.Dynamics.iteratedExp`: $n$-fold iterated real exponential $E_n(x)$.

## Main results

- **Time-varying $k(t)$ angular velocity**: `PaperLib.Dynamics.pointingFrame_mulVec_bodyAngularVel`,
  `PaperLib.Dynamics.pointingBodyAngularVel_eq_transpose_mulVec`,
  `PaperLib.Dynamics.pointingSpatialAngularVel_dot_pointingX`,
  `PaperLib.Dynamics.pointingSpatialAngularVel_dot_pointingY`,
  `PaperLib.Dynamics.pointingSpatialAngularVel_dot_pointingZ`,
  `PaperLib.Dynamics.pointingOmegaZ_const_ref`.
- **Moving pointing frame derivatives**: `PaperLib.Dynamics.hasDerivAt_pointingZ_eq`,
  `PaperLib.Dynamics.hasDerivAt_pointingZ`, `PaperLib.Dynamics.hasDerivAt_pointingX`,
  `PaperLib.Dynamics.hasDerivAt_pointingY`, `PaperLib.Dynamics.hasDerivAt_pointingFrame`,
  `PaperLib.Dynamics.hasDerivAt_pointingFrame_body`,
  `PaperLib.Dynamics.spatialAngularVel_pointingFrame`,
  `PaperLib.Dynamics.bodyAngularVel_pointingFrame`.
- **Time-varying $k(t)$ angular acceleration**:
  `PaperLib.Dynamics.pointingFrame_mulVec_bodyAngularAccel`,
  `PaperLib.Dynamics.pointingBodyAngularAccel_eq_transpose_mulVec`,
  `PaperLib.Dynamics.pointingAlphaZ_eq_transverseVelDeriv`,
  `PaperLib.Dynamics.hasDerivAt_transverseAngularVel`,
  `PaperLib.Dynamics.hasDerivAt_pointingSpatialAngularVel`,
  `PaperLib.Dynamics.hasDerivAt_pointingBodyAngularVel`,
  `PaperLib.Dynamics.pointingOmegaZ_const_ref_eq`,
  `PaperLib.Dynamics.hasDerivAt_pointingFrame_const_ref`,
  `PaperLib.Dynamics.hasDerivAt_pointingSpatialAngularVel_const_ref`,
  `PaperLib.Dynamics.hasDerivAt_pointingBodyAngularVel_const_ref`.
- **Iterated exponential and continuous-time softmax**:
  `PaperLib.Dynamics.strictMono_iteratedExp`, `PaperLib.Dynamics.iteratedExp_max`,
  `PaperLib.Dynamics.iteratedExp_finset_sup'`, `PaperLib.Dynamics.iteratedExp_lt_succ`,
  `PaperLib.Dynamics.iteratedExp_le_of_le`, `PaperLib.Dynamics.sup'_iteratedExp_range`,
  `PaperLib.Dynamics.tendsto_logIntegralExp_div`,
  `PaperLib.Dynamics.tendsto_iteratedExpApprox_max`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in Mathematics 60,
  Springer, 1989, `doi:10.1007/978-1-4757-2063-1`.
-/

public section

open Dynamics

namespace PaperLib.Dynamics

open Matrix
open scoped Matrix Topology

/-! ### 1. General time-varying reference vector `k(t)` pointing angular velocity -/

section PointingAngularVelocity

/-- Induced boresight spin rate $\Omega_z(\rho, \rho', k, k')$ along $\hat{z}(\rho)$ for a
time-varying line-of-sight $\rho$ and reference vector $k$:
$\Omega_z = \bigl((\omega_{\perp}(\rho, \rho') \cdot \hat{y}(\rho, k))(k \cdot \hat{z}(\rho)) -
k' \cdot \hat{x}(\rho, k)\bigr) / (k \cdot \hat{y}(\rho, k))$. -/
@[expose] noncomputable def pointingOmegaZ (ρ ρ' k k' : Fin 3 → ℝ) : ℝ :=
  ((transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k) * (k ⬝ᵥ pointingZ ρ) -
    k' ⬝ᵥ pointingX ρ k) / (k ⬝ᵥ pointingY ρ k)

/-- Definitional unfolding of `PaperLib.Dynamics.pointingOmegaZ`. -/
theorem pointingOmegaZ_def (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingOmegaZ ρ ρ' k k' =
      ((transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k) * (k ⬝ᵥ pointingZ ρ) -
        k' ⬝ᵥ pointingX ρ k) / (k ⬝ᵥ pointingY ρ k) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingOmegaZ`. -/
@[simp, grind =] theorem pointingOmegaZ_apply (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingOmegaZ ρ ρ' k k' =
      ((transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k) * (k ⬝ᵥ pointingZ ρ) -
        k' ⬝ᵥ pointingX ρ k) / (k ⬝ᵥ pointingY ρ k) := rfl

/-- Body-frame pointing angular velocity vector
$\Omega(\rho, \rho', k, k') =
[\omega_{\perp}(\rho, \rho') \cdot \hat{x}(\rho, k),\;
\omega_{\perp}(\rho, \rho') \cdot \hat{y}(\rho, k),\;
\Omega_z(\rho, \rho', k, k')]^{\top}$. -/
@[expose] noncomputable def pointingBodyAngularVel (ρ ρ' k k' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![transverseAngularVel ρ ρ' ⬝ᵥ pointingX ρ k,
    transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k,
    pointingOmegaZ ρ ρ' k k']

/-- Definitional unfolding of `PaperLib.Dynamics.pointingBodyAngularVel`. -/
theorem pointingBodyAngularVel_def (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingBodyAngularVel ρ ρ' k k' =
      ![transverseAngularVel ρ ρ' ⬝ᵥ pointingX ρ k,
        transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k,
        pointingOmegaZ ρ ρ' k k'] := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingBodyAngularVel`. -/
@[simp, grind =] theorem pointingBodyAngularVel_apply (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingBodyAngularVel ρ ρ' k k' =
      ![transverseAngularVel ρ ρ' ⬝ᵥ pointingX ρ k,
        transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k,
        pointingOmegaZ ρ ρ' k k'] := rfl

/-- Spatial (inertial-frame) pointing angular velocity vector
$\omega(\rho, \rho', k, k') =
\omega_{\perp}(\rho, \rho') + \Omega_z(\rho, \rho', k, k')\,\hat{z}(\rho)$. -/
@[expose] noncomputable def pointingSpatialAngularVel (ρ ρ' k k' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  transverseAngularVel ρ ρ' + pointingOmegaZ ρ ρ' k k' • pointingZ ρ

/-- Definitional unfolding of `PaperLib.Dynamics.pointingSpatialAngularVel`. -/
theorem pointingSpatialAngularVel_def (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingSpatialAngularVel ρ ρ' k k' =
      transverseAngularVel ρ ρ' + pointingOmegaZ ρ ρ' k k' • pointingZ ρ := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingSpatialAngularVel`. -/
@[simp, grind =] theorem pointingSpatialAngularVel_apply (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingSpatialAngularVel ρ ρ' k k' =
      transverseAngularVel ρ ρ' + pointingOmegaZ ρ ρ' k k' • pointingZ ρ := rfl

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rw [← euclidNorm_sq]
  exact sq_pos_of_pos (euclidNorm_pos_iff.mpr hv)

private lemma pointingFrame_mulVec_cons {ρ k : Fin 3 → ℝ}
    (hk : pointingZ ρ ⨯₃ k ≠ 0) (a b c : ℝ) :
    pointingFrame ρ k *ᵥ ![a, b, c] =
      a • pointingX ρ k + b • pointingY ρ k + c • pointingZ ρ := by
  ext i
  have h0 := congrFun (pointingFrame_col_zero ρ k) i
  have h1 := congrFun (pointingFrame_col_one ρ k) i
  have h2 := congrFun (pointingFrame_col_two hk) i
  simp only [Matrix.col_apply] at h0 h1 h2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2]
  ring

private lemma pointingFrame_transpose_mulVec {ρ k : Fin 3 → ℝ}
    (hk : pointingZ ρ ⨯₃ k ≠ 0) (v : Fin 3 → ℝ) :
    (pointingFrame ρ k)ᵀ *ᵥ v =
      ![v ⬝ᵥ pointingX ρ k, v ⬝ᵥ pointingY ρ k, v ⬝ᵥ pointingZ ρ] := by
  have h0 : ∀ i, pointingFrame ρ k i 0 = pointingX ρ k i :=
    fun i ↦ congrFun (pointingFrame_col_zero ρ k) i
  have h1 : ∀ i, pointingFrame ρ k i 1 = pointingY ρ k i :=
    fun i ↦ congrFun (pointingFrame_col_one ρ k) i
  have h2 : ∀ i, pointingFrame ρ k i 2 = pointingZ ρ i :=
    fun i ↦ congrFun (pointingFrame_col_two hk) i
  have hi0 : ((pointingFrame ρ k)ᵀ *ᵥ v) 0 = v ⬝ᵥ pointingX ρ k := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three, h0, mul_comm]
  have hi1 : ((pointingFrame ρ k)ᵀ *ᵥ v) 1 = v ⬝ᵥ pointingY ρ k := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three, h1, mul_comm]
  have hi2 : ((pointingFrame ρ k)ᵀ *ᵥ v) 2 = v ⬝ᵥ pointingZ ρ := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three, h2, mul_comm]
  ext i
  fin_cases i
  · exact hi0
  · exact hi1
  · exact hi2

private lemma vec_eq_pointingFrame_expansion {ρ k : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) (v : Fin 3 → ℝ) :
    v = (v ⬝ᵥ pointingX ρ k) • pointingX ρ k +
      (v ⬝ᵥ pointingY ρ k) • pointingY ρ k +
      (v ⬝ᵥ pointingZ ρ) • pointingZ ρ := by
  have hRRt : pointingFrame ρ k * (pointingFrame ρ k)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (pointingFrame_mem_specialOrthogonalGroup hρ hk).1
  calc v = (pointingFrame ρ k * (pointingFrame ρ k)ᵀ) *ᵥ v := by rw [hRRt, Matrix.one_mulVec]
    _ = pointingFrame ρ k *ᵥ ((pointingFrame ρ k)ᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = _ := by rw [pointingFrame_transpose_mulVec hk, pointingFrame_mulVec_cons hk]

private lemma pointingFrame_mulVec_perp_add_z {ρ k v : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) (hv : v ⬝ᵥ pointingZ ρ = 0) (c : ℝ) :
    pointingFrame ρ k *ᵥ ![v ⬝ᵥ pointingX ρ k, v ⬝ᵥ pointingY ρ k, c] = v + c • pointingZ ρ := by
  rw [pointingFrame_mulVec_cons hk]
  have hexp := vec_eq_pointingFrame_expansion hρ hk v
  rw [hv, zero_smul, add_zero] at hexp
  rw [← hexp]

/-- Frame transformation from body-frame pointing angular velocity to spatial-frame pointing
angular velocity: $R(\rho, k)\,\Omega(\rho, \rho', k, k') = \omega(\rho, \rho', k, k')$ whenever
$\rho \neq 0$ and $\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingFrame_mulVec_bodyAngularVel {ρ ρ' k k' : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingFrame ρ k *ᵥ pointingBodyAngularVel ρ ρ' k k' =
      pointingSpatialAngularVel ρ ρ' k k' := by
  rw [pointingBodyAngularVel_apply, pointingSpatialAngularVel_apply]
  exact pointingFrame_mulVec_perp_add_z hρ hk
    (dotProduct_transverseAngularVel_pointingZ ρ ρ') (pointingOmegaZ ρ ρ' k k')

/-- Inverse frame transformation from spatial-frame pointing angular velocity to body-frame
pointing angular velocity:
$R(\rho, k)^{\top}\,\omega(\rho, \rho', k, k') = \Omega(\rho, \rho', k, k')$ whenever
$\rho \neq 0$ and $\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingBodyAngularVel_eq_transpose_mulVec {ρ ρ' k k' : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    (pointingFrame ρ k)ᵀ *ᵥ pointingSpatialAngularVel ρ ρ' k k' =
      pointingBodyAngularVel ρ ρ' k k' := by
  have hRtR : (pointingFrame ρ k)ᵀ * pointingFrame ρ k = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp (pointingFrame_mem_specialOrthogonalGroup hρ hk).1
  rw [← pointingFrame_mulVec_bodyAngularVel hρ hk, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]

/-- Projection of `pointingSpatialAngularVel` onto $\hat{x}(\rho, k)$ equals
$\omega_{\perp}(\rho, \rho') \cdot \hat{x}(\rho, k)$. -/
theorem pointingSpatialAngularVel_dot_pointingX (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingSpatialAngularVel ρ ρ' k k' ⬝ᵥ pointingX ρ k =
      transverseAngularVel ρ ρ' ⬝ᵥ pointingX ρ k := by
  rw [pointingSpatialAngularVel_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
    pointingZ_dot_pointingX, mul_zero, add_zero]

/-- Projection of `pointingSpatialAngularVel` onto $\hat{y}(\rho, k)$ equals
$\omega_{\perp}(\rho, \rho') \cdot \hat{y}(\rho, k)$. -/
theorem pointingSpatialAngularVel_dot_pointingY (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingSpatialAngularVel ρ ρ' k k' ⬝ᵥ pointingY ρ k =
      transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k := by
  rw [pointingSpatialAngularVel_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
    pointingZ_dot_pointingY, mul_zero, add_zero]

/-- Projection of `pointingSpatialAngularVel` onto $\hat{z}(\rho)$ equals
`pointingOmegaZ ρ ρ' k k'` whenever $\rho \neq 0$. -/
theorem pointingSpatialAngularVel_dot_pointingZ {ρ : Fin 3 → ℝ}
    (ρ' k k' : Fin 3 → ℝ) (hρ : ρ ≠ 0) :
    pointingSpatialAngularVel ρ ρ' k k' ⬝ᵥ pointingZ ρ =
      pointingOmegaZ ρ ρ' k k' := by
  rw [pointingSpatialAngularVel_apply, add_dotProduct,
    dotProduct_transverseAngularVel_pointingZ, zero_add, smul_dotProduct, smul_eq_mul,
    pointingZ_dot_self hρ, mul_one]

/-- Constant-reference rational specialization ($k' = 0$) of `pointingOmegaZ` for $\rho \neq 0$
and $\hat{z}(\rho) \times k \neq 0$:
$\Omega_z(\rho, \rho', k, 0) =
\frac{(\rho \cdot k)\bigl((\rho \times \rho') \cdot k\bigr)}
{\|\rho\|\,\|\rho \times k\|^2}$. -/
theorem pointingOmegaZ_const_ref {ρ ρ' k : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingOmegaZ ρ ρ' k 0 =
      ((ρ ⬝ᵥ k) * ((ρ ⨯₃ ρ') ⬝ᵥ k)) /
        (euclidNorm ρ * (euclidNorm (ρ ⨯₃ k)) ^ 2) := by
  have hnρ : euclidNorm ρ ≠ 0 := (euclidNorm_pos_iff.mpr hρ).ne'
  have hnk : euclidNorm (ρ ⨯₃ k) ≠ 0 :=
    (euclidNorm_pos_iff.mpr ((pointingZ_cross_ne_zero_iff hρ).mp hk)).ne'
  have hzk_norm : euclidNorm (pointingZ ρ ⨯₃ k) = (euclidNorm ρ)⁻¹ * euclidNorm (ρ ⨯₃ k) := by
    rw [pointingZ_apply, unitVec_apply, LinearMap.map_smul₂, euclidNorm_smul,
      abs_of_pos (inv_pos.mpr (euclidNorm_pos_iff.mpr hρ))]
  have hkz : k ⬝ᵥ pointingZ ρ = (euclidNorm ρ)⁻¹ * (ρ ⬝ᵥ k) := by
    rw [pointingZ_apply, unitVec_apply, dotProduct_smul, smul_eq_mul, dotProduct_comm k ρ]
  have hky : k ⬝ᵥ pointingY ρ k = -((euclidNorm ρ)⁻¹ * euclidNorm (ρ ⨯₃ k)) := by
    rw [dotProduct_pointingY_ref, hzk_norm]
  have hwy : transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k =
      -((euclidNorm (pointingZ ρ ⨯₃ k))⁻¹ * ((ρ ⬝ᵥ ρ)⁻¹ * ((ρ ⨯₃ ρ') ⬝ᵥ k))) := by
    rw [pointingY_eq_perp_ref, dotProduct_smul, smul_eq_mul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_transverseAngularVel_pointingZ,
      mul_zero, zero_sub, transverseAngularVel_apply, smul_dotProduct, smul_eq_mul, mul_neg]
  rw [pointingOmegaZ_apply, zero_dotProduct, sub_zero, hwy, hzk_norm, hkz, hky, ← euclidNorm_sq ρ]
  field_simp

end PointingAngularVelocity

/-! ### 2. Differentiability of the moving pointing frame (`HasDerivAt`) -/

section FrameDifferentiability

private lemma hasDerivAt_unitVec {v : ℝ → Fin 3 → ℝ} {v' : Fin 3 → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ unitVec (v s))
      ((euclidNorm (v t))⁻¹ • (v' - (unitVec (v t) ⬝ᵥ v') • unitVec (v t))) t := by
  have hpos : 0 < v t ⬝ᵥ v t := dotProduct_self_pos_of_ne_zero hv0
  have hdot : HasDerivAt (fun s ↦ v s ⬝ᵥ v s) (2 * (v t ⬝ᵥ v')) t := by
    refine (hasDerivAt_dotProduct hv hv).congr_deriv ?_
    rw [dotProduct_comm v' (v t), two_mul]
  have hn : euclidNorm (v t) ≠ 0 := (euclidNorm_pos_iff.mpr hv0).ne'
  have hnorm : HasDerivAt (fun s ↦ euclidNorm (v s)) ((v t ⬝ᵥ v') / euclidNorm (v t)) t := by
    refine (hdot.sqrt hpos.ne').congr_deriv ?_
    rw [← euclidNorm_apply]
    field_simp
  refine (((hnorm.inv hn).smul hv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (unitVec_apply (v s)).symm)).congr_deriv ?_
  rw [unitVec_apply, smul_dotProduct, smul_eq_mul, smul_sub, smul_smul, smul_smul, Pi.inv_apply]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Derivative of the boresight unit axis $\hat{z}(\rho(s))$ in explicit orthogonal-projection
form:
$\frac{\mathrm{d}}{\mathrm{d}s}\hat{z}(\rho(s))\big|_{s=t} =
\|\rho(t)\|^{-1}\bigl(\rho' - (\hat{z}(\rho(t)) \cdot \rho')\hat{z}(\rho(t))\bigr)$. -/
theorem hasDerivAt_pointingZ_eq {ρ : ℝ → Fin 3 → ℝ} {ρ' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hρ0 : ρ t ≠ 0) :
    HasDerivAt (fun s ↦ pointingZ (ρ s))
      ((euclidNorm (ρ t))⁻¹ • (ρ' - (pointingZ (ρ t) ⬝ᵥ ρ') • pointingZ (ρ t))) t := by
  simpa only [pointingZ_apply] using hasDerivAt_unitVec hρ hρ0

/-- Poisson kinematic equation for the boresight unit axis $\hat{z}(\rho(s))$:
$\frac{\mathrm{d}}{\mathrm{d}s}\hat{z}(\rho(s))\big|_{s=t} =
\omega_{\perp}(\rho(t), \rho') \times \hat{z}(\rho(t))$. -/
theorem hasDerivAt_pointingZ {ρ : ℝ → Fin 3 → ℝ} {ρ' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hρ0 : ρ t ≠ 0) :
    HasDerivAt (fun s ↦ pointingZ (ρ s))
      (transverseAngularVel (ρ t) ρ' ⨯₃ pointingZ (ρ t)) t := by
  rw [transverseAngularVel_cross_pointingZ]
  exact hasDerivAt_pointingZ_eq hρ hρ0

private lemma pointingSpatialAngularVel_cross_pointingZ (ρ ρ' k k' : Fin 3 → ℝ) :
    pointingSpatialAngularVel ρ ρ' k k' ⨯₃ pointingZ ρ =
      transverseAngularVel ρ ρ' ⨯₃ pointingZ ρ := by
  rw [pointingSpatialAngularVel_apply, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, cross_self, smul_zero, add_zero]

private lemma pointingX_deriv_eq {ρ ρ' k k' : Fin 3 → ℝ}
    (hρ0 : ρ ≠ 0) (hk0 : pointingZ ρ ⨯₃ k ≠ 0) :
    let w := pointingZ ρ ⨯₃ k
    let w' := (transverseAngularVel ρ ρ' ⨯₃ pointingZ ρ) ⨯₃ k + pointingZ ρ ⨯₃ k'
    (euclidNorm w)⁻¹ • (w' - (pointingX ρ k ⬝ᵥ w') • pointingX ρ k) =
      pointingSpatialAngularVel ρ ρ' k k' ⨯₃ pointingX ρ k := by
  intro w w'
  set z := pointingZ ρ; set x := pointingX ρ k; set y := pointingY ρ k
  set ω_perp := transverseAngularVel ρ ρ'; set ω := pointingSpatialAngularVel ρ ρ' k k'
  set lhs := (euclidNorm w)⁻¹ • (w' - (x ⬝ᵥ w') • x); set rhs := ω ⨯₃ x
  have hnw : euclidNorm w ≠ 0 := (euclidNorm_pos_iff.mpr hk0).ne'
  have hx_dot : lhs ⬝ᵥ x = rhs ⬝ᵥ x := by
    dsimp only [lhs, rhs]
    conv_rhs => rw [dotProduct_comm _ x, dot_cross_self]
    rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      pointingX_dot_self hk0, mul_one, dotProduct_comm w' x, sub_self, mul_zero]
  have hy_dot : lhs ⬝ᵥ y = rhs ⬝ᵥ y := by
    have hrhs : rhs ⬝ᵥ y = pointingOmegaZ ρ ρ' k k' := by
      dsimp only [rhs]
      rw [dotProduct_comm _ y, triple_product_permutation,
        pointingX_cross_pointingY hk0, pointingSpatialAngularVel_dot_pointingZ ρ' k k' hρ0]
    have hky_cross : k ⨯₃ y = -(k ⬝ᵥ z) • x := by
      conv_lhs => rw [ref_eq_pointingFrame_expansion (k := k) hρ0]
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, cross_self, smul_zero, zero_add, ← cross_anticomm y z,
        pointingY_cross_pointingZ hρ0, smul_neg, ← neg_smul]
    have h1 : ((ω_perp ⨯₃ z) ⨯₃ k) ⬝ᵥ y = -(k ⬝ᵥ z) * (ω_perp ⬝ᵥ y) := by
      rw [dotProduct_comm _ y, triple_product_permutation, hky_cross, neg_smul, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, dotProduct_comm _ x, triple_product_permutation,
        show z ⨯₃ x = y from rfl, neg_mul]
    have h2 : (z ⨯₃ k') ⬝ᵥ y = k' ⬝ᵥ x := by
      rw [dotProduct_comm _ y, triple_product_permutation, triple_product_permutation,
        pointingY_cross_pointingZ hρ0, dotProduct_comm]
    have hky_neg : euclidNorm w = -(k ⬝ᵥ y) := by rw [dotProduct_pointingY_ref, neg_neg]
    have hky0 : k ⬝ᵥ y ≠ 0 := dotProduct_pointingY_ref_ne_zero hk0
    rw [hrhs]
    dsimp only [lhs, w']
    rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      pointingX_dot_pointingY ρ k, mul_zero, sub_zero, add_dotProduct, h1, h2, hky_neg]
    dsimp only [ω_perp, z, x, y]
    rw [pointingOmegaZ_apply]
    field_simp
    ring
  have hz_dot : lhs ⬝ᵥ z = rhs ⬝ᵥ z := by
    have hrhs : rhs ⬝ᵥ z = -(ω_perp ⬝ᵥ y) := by
      dsimp only [rhs]
      rw [dotProduct_comm _ z, triple_product_permutation, ← cross_anticomm z x,
        show z ⨯₃ x = y from rfl, dotProduct_neg]
      dsimp only [ω, y]
      rw [pointingSpatialAngularVel_dot_pointingY]
    have h1 : ((ω_perp ⨯₃ z) ⨯₃ k) ⬝ᵥ z = -euclidNorm w * (ω_perp ⬝ᵥ y) := by
      have hw_exp : w = euclidNorm w • x := (euclidNorm_smul_unitVec w).symm
      rw [dotProduct_comm _ z, triple_product_permutation, ← cross_anticomm z k,
        show z ⨯₃ k = w from rfl, dotProduct_neg]
      conv_lhs => rw [hw_exp]
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm _ x, triple_product_permutation,
        show z ⨯₃ x = y from rfl, neg_mul]
    have h2 : (z ⨯₃ k') ⬝ᵥ z = 0 := dotProduct_comm _ z ▸ dot_self_cross z k'
    have hxz : x ⬝ᵥ z = 0 := by rw [dotProduct_comm, pointingZ_dot_pointingX]
    rw [hrhs]
    dsimp only [lhs, w']
    rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hxz, mul_zero, sub_zero, add_dotProduct, h1, h2, add_zero]
    field_simp
  rw [vec_eq_pointingFrame_expansion hρ0 hk0 lhs,
    vec_eq_pointingFrame_expansion hρ0 hk0 rhs, hx_dot, hy_dot, hz_dot]

/-- Poisson kinematic equation for the first transverse pointing axis $\hat{x}(\rho(s), k(s))$:
$\frac{\mathrm{d}}{\mathrm{d}s}\hat{x}(\rho(s), k(s))\big|_{s=t} =
\omega(\rho(t), \rho', k(t), k') \times \hat{x}(\rho(t), k(t))$. -/
theorem hasDerivAt_pointingX {ρ k : ℝ → Fin 3 → ℝ} {ρ' k' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hk : HasDerivAt k k' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) :
    HasDerivAt (fun s ↦ pointingX (ρ s) (k s))
      (pointingSpatialAngularVel (ρ t) ρ' (k t) k' ⨯₃ pointingX (ρ t) (k t)) t := by
  have hx := hasDerivAt_unitVec (hasDerivAt_cross (hasDerivAt_pointingZ hρ hρ0) hk) hk0
  refine (hx.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (pointingX_apply (ρ s) (k s)).symm)).congr_deriv ?_
  rw [← pointingX_apply]
  exact pointingX_deriv_eq hρ0 hk0

private lemma cross_deriv_cross {a b c : Fin 3 → ℝ} :
    (a ⨯₃ b) ⨯₃ c + b ⨯₃ (a ⨯₃ c) = a ⨯₃ (b ⨯₃ c) := by
  have h1 : (a ⨯₃ b) ⨯₃ c = -(c ⨯₃ (a ⨯₃ b)) := (cross_anticomm c (a ⨯₃ b)).symm
  have h2 : b ⨯₃ (a ⨯₃ c) = -(b ⨯₃ (c ⨯₃ a)) := by rw [← cross_anticomm c a, map_neg]
  have hj := jacobi_cross a b c
  rw [add_assoc] at hj
  rw [h1, h2, eq_neg_of_add_eq_zero_left hj]
  abel

/-- Poisson kinematic equation for the binormal pointing axis $\hat{y}(\rho(s), k(s))$:
$\frac{\mathrm{d}}{\mathrm{d}s}\hat{y}(\rho(s), k(s))\big|_{s=t} =
\omega(\rho(t), \rho', k(t), k') \times \hat{y}(\rho(t), k(t))$. -/
theorem hasDerivAt_pointingY {ρ k : ℝ → Fin 3 → ℝ} {ρ' k' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hk : HasDerivAt k k' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) :
    HasDerivAt (fun s ↦ pointingY (ρ s) (k s))
      (pointingSpatialAngularVel (ρ t) ρ' (k t) k' ⨯₃ pointingY (ρ t) (k t)) t := by
  have hz : HasDerivAt (fun s ↦ pointingZ (ρ s))
      (pointingSpatialAngularVel (ρ t) ρ' (k t) k' ⨯₃ pointingZ (ρ t)) t := by
    rw [pointingSpatialAngularVel_cross_pointingZ]; exact hasDerivAt_pointingZ hρ hρ0
  refine ((hasDerivAt_cross hz (hasDerivAt_pointingX hρ hk hρ0 hk0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (pointingY_apply (ρ s) (k s)).symm)).congr_deriv ?_
  rw [cross_deriv_cross, ← pointingY_apply]

/-- Entrywise derivative of the pointing attitude matrix $R(\rho(s), k(s))$ in spatial form:
$\dot{R}(t) = \widehat{\omega(\rho(t), \rho', k(t), k')}\,R(\rho(t), k(t))$. -/
theorem hasDerivAt_pointingFrame {ρ k : ℝ → Fin 3 → ℝ} {ρ' k' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hk : HasDerivAt k k' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun s ↦ pointingFrame (ρ s) (k s) i j)
      ((TauCeti.crossProductMatrix ℝ (pointingSpatialAngularVel (ρ t) ρ' (k t) k') *
        pointingFrame (ρ t) (k t)) i j) t := by
  set ω := pointingSpatialAngularVel (ρ t) ρ' (k t) k'
  have hx := hasDerivAt_pointingX hρ hk hρ0 hk0
  have hy := hasDerivAt_pointingY hρ hk hρ0 hk0
  have hcol0 : HasDerivAt (fun s ↦ (pointingFrame (ρ s) (k s)).col 0)
      (ω ⨯₃ (pointingFrame (ρ t) (k t)).col 0) t := by
    rw [pointingFrame_col_zero]
    exact hx.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ pointingFrame_col_zero (ρ s) (k s))
  have hcol1 : HasDerivAt (fun s ↦ (pointingFrame (ρ s) (k s)).col 1)
      (ω ⨯₃ (pointingFrame (ρ t) (k t)).col 1) t := by
    rw [pointingFrame_col_one]
    exact hy.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ pointingFrame_col_one (ρ s) (k s))
  have hcol2 : HasDerivAt (fun s ↦ (pointingFrame (ρ s) (k s)).col 2)
      (ω ⨯₃ (pointingFrame (ρ t) (k t)).col 2) t := by
    rw [pointingFrame_col_two hk0]
    have hfn : (fun s ↦ (pointingFrame (ρ s) (k s)).col 2) =
        fun s ↦ pointingX (ρ s) (k s) ⨯₃ pointingY (ρ s) (k s) := funext fun s ↦ by
      ext r; rw [Matrix.col_apply, pointingFrame_apply,
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]; rfl
    rw [hfn]
    refine (hasDerivAt_cross hx hy).congr_deriv ?_
    rw [cross_deriv_cross, pointingX_cross_pointingY hk0]
  have hcol : HasDerivAt (fun s ↦ (pointingFrame (ρ s) (k s)).col j)
      (ω ⨯₃ (pointingFrame (ρ t) (k t)).col j) t := by
    fin_cases j <;> [exact hcol0; exact hcol1; exact hcol2]
  have hentry : (TauCeti.crossProductMatrix ℝ ω * pointingFrame (ρ t) (k t)) i j =
      (ω ⨯₃ (pointingFrame (ρ t) (k t)).col j) i := by
    rw [Matrix.mul_apply, ← TauCeti.crossProductMatrix_mulVec]; rfl
  rw [hentry]
  exact (hasDerivAt_pi.mp hcol i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Entrywise derivative of the pointing attitude matrix $R(\rho(s), k(s))$ in body form:
$\dot{R}(t) = R(\rho(t), k(t))\,\widehat{\Omega(\rho(t), \rho', k(t), k')}$. -/
theorem hasDerivAt_pointingFrame_body {ρ k : ℝ → Fin 3 → ℝ} {ρ' k' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hk : HasDerivAt k k' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun s ↦ pointingFrame (ρ s) (k s) i j)
      ((pointingFrame (ρ t) (k t) *
        TauCeti.crossProductMatrix ℝ (pointingBodyAngularVel (ρ t) ρ' (k t) k')) i j) t := by
  have hSO := pointingFrame_mem_specialOrthogonalGroup hρ0 hk0
  have hconj := crossProductMatrix_conj_of_mem_specialOrthogonalGroup hSO
    (pointingBodyAngularVel (ρ t) ρ' (k t) k')
  rw [pointingFrame_mulVec_bodyAngularVel hρ0 hk0] at hconj
  have hRtR : (pointingFrame (ρ t) (k t))ᵀ * pointingFrame (ρ t) (k t) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hSO.1
  have hmat : pointingFrame (ρ t) (k t) *
      TauCeti.crossProductMatrix ℝ (pointingBodyAngularVel (ρ t) ρ' (k t) k') =
      TauCeti.crossProductMatrix ℝ (pointingSpatialAngularVel (ρ t) ρ' (k t) k') *
        pointingFrame (ρ t) (k t) := by
    calc pointingFrame (ρ t) (k t) *
          TauCeti.crossProductMatrix ℝ (pointingBodyAngularVel (ρ t) ρ' (k t) k')
        = (pointingFrame (ρ t) (k t) *
            TauCeti.crossProductMatrix ℝ (pointingBodyAngularVel (ρ t) ρ' (k t) k') *
            (pointingFrame (ρ t) (k t))ᵀ) * pointingFrame (ρ t) (k t) := by
          simp only [Matrix.mul_assoc, hRtR, Matrix.mul_one]
      _ = _ := by rw [hconj]
  rw [hmat]
  exact hasDerivAt_pointingFrame hρ hk hρ0 hk0 i j

/-- Identification of the spatial angular velocity `Dynamics.spatialAngularVel` of the moving
pointing frame $R(\rho(t), k(t))$ with `PaperLib.Dynamics.pointingSpatialAngularVel`. -/
theorem spatialAngularVel_pointingFrame {ρ k : ℝ → Fin 3 → ℝ} {ρ' k' : Fin 3 → ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hk : HasDerivAt k k' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0)
    (hR' : ∀ i j, HasDerivAt (fun s ↦ pointingFrame (ρ s) (k s) i j) (R' i j) t) :
    spatialAngularVel (pointingFrame (ρ t) (k t)) R' =
      pointingSpatialAngularVel (ρ t) ρ' (k t) k' := by
  have hR'_eq : R' = TauCeti.crossProductMatrix ℝ
      (pointingSpatialAngularVel (ρ t) ρ' (k t) k') * pointingFrame (ρ t) (k t) := by
    ext i j; exact (hR' i j).unique (hasDerivAt_pointingFrame hρ hk hρ0 hk0 i j)
  exact spatialAngularVel_of_eq_crossProductMatrix_mul
    (pointingFrame_mem_specialOrthogonalGroup hρ0 hk0).1 hR'_eq

/-- Identification of the body angular velocity `Dynamics.bodyAngularVel` of the moving pointing
frame $R(\rho(t), k(t))$ with `PaperLib.Dynamics.pointingBodyAngularVel`. -/
theorem bodyAngularVel_pointingFrame {ρ k : ℝ → Fin 3 → ℝ} {ρ' k' : Fin 3 → ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hk : HasDerivAt k k' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0)
    (hR' : ∀ i j, HasDerivAt (fun s ↦ pointingFrame (ρ s) (k s) i j) (R' i j) t) :
    bodyAngularVel (pointingFrame (ρ t) (k t)) R' =
      pointingBodyAngularVel (ρ t) ρ' (k t) k' := by
  have hR'_eq : R' = pointingFrame (ρ t) (k t) *
      TauCeti.crossProductMatrix ℝ (pointingBodyAngularVel (ρ t) ρ' (k t) k') := by
    ext i j; exact (hR' i j).unique (hasDerivAt_pointingFrame_body hρ hk hρ0 hk0 i j)
  exact bodyAngularVel_of_eq_mul_crossProductMatrix
    (pointingFrame_mem_specialOrthogonalGroup hρ0 hk0).1 hR'_eq

end FrameDifferentiability

/-! ### 3. General time-varying `k(t)` pointing angular acceleration -/

section PointingAngularAcceleration

/-- Transverse pointing angular acceleration vector
$\alpha_{\perp}(\rho, \rho', \rho'', k, k') =
\omega_{\perp}(\rho, \rho'') -
\frac{2(\rho \cdot \rho')}{\rho \cdot \rho}\,\omega_{\perp}(\rho, \rho') +
\omega_{\perp}(\rho, \rho') \times \bigl(\Omega_z(\rho, \rho', k, k')\,\hat{z}(\rho)\bigr)$. -/
@[expose] noncomputable def pointingTransverseAccel (ρ ρ' ρ'' k k' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  transverseAngularVel ρ ρ'' -
    (2 * (ρ ⬝ᵥ ρ') / (ρ ⬝ᵥ ρ)) • transverseAngularVel ρ ρ' +
    transverseAngularVel ρ ρ' ⨯₃ (pointingOmegaZ ρ ρ' k k' • pointingZ ρ)

/-- Definitional unfolding of `PaperLib.Dynamics.pointingTransverseAccel`. -/
theorem pointingTransverseAccel_def (ρ ρ' ρ'' k k' : Fin 3 → ℝ) :
    pointingTransverseAccel ρ ρ' ρ'' k k' =
      transverseAngularVel ρ ρ'' -
        (2 * (ρ ⬝ᵥ ρ') / (ρ ⬝ᵥ ρ)) • transverseAngularVel ρ ρ' +
        transverseAngularVel ρ ρ' ⨯₃ (pointingOmegaZ ρ ρ' k k' • pointingZ ρ) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingTransverseAccel`. -/
@[simp, grind =] theorem pointingTransverseAccel_apply (ρ ρ' ρ'' k k' : Fin 3 → ℝ) :
    pointingTransverseAccel ρ ρ' ρ'' k k' =
      transverseAngularVel ρ ρ'' -
        (2 * (ρ ⬝ᵥ ρ') / (ρ ⬝ᵥ ρ)) • transverseAngularVel ρ ρ' +
        transverseAngularVel ρ ρ' ⨯₃ (pointingOmegaZ ρ ρ' k k' • pointingZ ρ) := rfl

/-- Boresight angular acceleration $\dot{\Omega}_z(\rho, \rho', \rho'', k, k', k'')$ along
$\hat{z}(\rho)$ for general time-varying $\rho$ and $k$. -/
@[expose] noncomputable def pointingAlphaZ (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) : ℝ :=
  let ωp := transverseAngularVel ρ ρ'
  let Ωx := ωp ⬝ᵥ pointingX ρ k; let Ωy := ωp ⬝ᵥ pointingY ρ k; let Ωz := pointingOmegaZ ρ ρ' k k'
  let ky := k ⬝ᵥ pointingY ρ k; let kz := k ⬝ᵥ pointingZ ρ
  ((pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingY ρ k) * kz -
    Ωx * Ωz * kz - Ωx * Ωy * ky + 2 * Ωy * (k' ⬝ᵥ pointingZ ρ) -
    2 * Ωz * (k' ⬝ᵥ pointingY ρ k) - k'' ⬝ᵥ pointingX ρ k) / ky

/-- Definitional unfolding of `PaperLib.Dynamics.pointingAlphaZ`. -/
theorem pointingAlphaZ_def (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingAlphaZ ρ ρ' ρ'' k k' k'' =
      let ωp := transverseAngularVel ρ ρ'
      let Ωx := ωp ⬝ᵥ pointingX ρ k; let Ωy := ωp ⬝ᵥ pointingY ρ k
      let Ωz := pointingOmegaZ ρ ρ' k k'
      let ky := k ⬝ᵥ pointingY ρ k; let kz := k ⬝ᵥ pointingZ ρ
      ((pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingY ρ k) * kz -
        Ωx * Ωz * kz - Ωx * Ωy * ky + 2 * Ωy * (k' ⬝ᵥ pointingZ ρ) -
        2 * Ωz * (k' ⬝ᵥ pointingY ρ k) - k'' ⬝ᵥ pointingX ρ k) / ky := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingAlphaZ`. -/
@[simp, grind =] theorem pointingAlphaZ_apply (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingAlphaZ ρ ρ' ρ'' k k' k'' =
      let ωp := transverseAngularVel ρ ρ'
      let Ωx := ωp ⬝ᵥ pointingX ρ k; let Ωy := ωp ⬝ᵥ pointingY ρ k
      let Ωz := pointingOmegaZ ρ ρ' k k'
      let ky := k ⬝ᵥ pointingY ρ k; let kz := k ⬝ᵥ pointingZ ρ
      ((pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingY ρ k) * kz -
        Ωx * Ωz * kz - Ωx * Ωy * ky + 2 * Ωy * (k' ⬝ᵥ pointingZ ρ) -
        2 * Ωz * (k' ⬝ᵥ pointingY ρ k) - k'' ⬝ᵥ pointingX ρ k) / ky := rfl

/-- Body-frame pointing angular acceleration vector
$\dot{\Omega}(\rho, \rho', \rho'', k, k', k'') =
[\alpha_{\perp} \cdot \hat{x}(\rho, k),\;
\alpha_{\perp} \cdot \hat{y}(\rho, k),\;
\dot{\Omega}_z]^{\top}$. -/
@[expose] noncomputable def pointingBodyAngularAccel (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingX ρ k,
    pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingY ρ k,
    pointingAlphaZ ρ ρ' ρ'' k k' k'']

/-- Definitional unfolding of `PaperLib.Dynamics.pointingBodyAngularAccel`. -/
theorem pointingBodyAngularAccel_def (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingBodyAngularAccel ρ ρ' ρ'' k k' k'' =
      ![pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingX ρ k,
        pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingY ρ k,
        pointingAlphaZ ρ ρ' ρ'' k k' k''] := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingBodyAngularAccel`. -/
@[simp, grind =] theorem pointingBodyAngularAccel_apply (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingBodyAngularAccel ρ ρ' ρ'' k k' k'' =
      ![pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingX ρ k,
        pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingY ρ k,
        pointingAlphaZ ρ ρ' ρ'' k k' k''] := rfl

/-- Spatial (inertial-frame) pointing angular acceleration vector
$\alpha(\rho, \rho', \rho'', k, k', k'') =
\alpha_{\perp}(\rho, \rho', \rho'', k, k') +
\dot{\Omega}_z(\rho, \rho', \rho'', k, k', k'')\,\hat{z}(\rho)$. -/
@[expose] noncomputable def pointingSpatialAngularAccel (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  pointingTransverseAccel ρ ρ' ρ'' k k' + pointingAlphaZ ρ ρ' ρ'' k k' k'' • pointingZ ρ

/-- Definitional unfolding of `PaperLib.Dynamics.pointingSpatialAngularAccel`. -/
theorem pointingSpatialAngularAccel_def (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingSpatialAngularAccel ρ ρ' ρ'' k k' k'' =
      pointingTransverseAccel ρ ρ' ρ'' k k' +
        pointingAlphaZ ρ ρ' ρ'' k k' k'' • pointingZ ρ := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.pointingSpatialAngularAccel`. -/
@[simp, grind =] theorem pointingSpatialAngularAccel_apply (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingSpatialAngularAccel ρ ρ' ρ'' k k' k'' =
      pointingTransverseAccel ρ ρ' ρ'' k k' +
        pointingAlphaZ ρ ρ' ρ'' k k' k'' • pointingZ ρ := rfl

private lemma dotProduct_pointingTransverseAccel_pointingZ (ρ ρ' ρ'' k k' : Fin 3 → ℝ) :
    pointingTransverseAccel ρ ρ' ρ'' k k' ⬝ᵥ pointingZ ρ = 0 := by
  rw [pointingTransverseAccel_apply, add_dotProduct, sub_dotProduct,
    dotProduct_transverseAngularVel_pointingZ, smul_dotProduct, smul_eq_mul,
    dotProduct_transverseAngularVel_pointingZ, mul_zero, sub_self, zero_add,
    map_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm _ (pointingZ ρ), dot_cross_self,
    mul_zero]

/-- Frame transformation from body-frame pointing angular acceleration to spatial-frame
pointing angular acceleration:
$R(\rho, k)\,\dot{\Omega}(\rho, \rho', \rho'', k, k', k'') =
\alpha(\rho, \rho', \rho'', k, k', k'')$ whenever
$\rho \neq 0$ and $\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingFrame_mulVec_bodyAngularAccel {ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    pointingFrame ρ k *ᵥ pointingBodyAngularAccel ρ ρ' ρ'' k k' k'' =
      pointingSpatialAngularAccel ρ ρ' ρ'' k k' k'' := by
  rw [pointingBodyAngularAccel_apply, pointingSpatialAngularAccel_apply]
  exact pointingFrame_mulVec_perp_add_z hρ hk
    (dotProduct_pointingTransverseAccel_pointingZ ρ ρ' ρ'' k k')
    (pointingAlphaZ ρ ρ' ρ'' k k' k'')

/-- Inverse frame transformation from spatial-frame pointing angular acceleration to body-frame
pointing angular acceleration:
$R(\rho, k)^{\top}\,\alpha(\rho, \rho', \rho'', k, k', k'') =
\dot{\Omega}(\rho, \rho', \rho'', k, k', k'')$ whenever
$\rho \neq 0$ and $\hat{z}(\rho) \times k \neq 0$. -/
theorem pointingBodyAngularAccel_eq_transpose_mulVec {ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) (hk : pointingZ ρ ⨯₃ k ≠ 0) :
    (pointingFrame ρ k)ᵀ *ᵥ pointingSpatialAngularAccel ρ ρ' ρ'' k k' k'' =
      pointingBodyAngularAccel ρ ρ' ρ'' k k' k'' := by
  have hRtR : (pointingFrame ρ k)ᵀ * pointingFrame ρ k = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp (pointingFrame_mem_specialOrthogonalGroup hρ hk).1
  rw [← pointingFrame_mulVec_bodyAngularAccel hρ hk, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]

private lemma cross_omegaZ_pointingZ_dot_pointingX (ρ ρ' k k' : Fin 3 → ℝ) :
    (transverseAngularVel ρ ρ' ⨯₃ (pointingOmegaZ ρ ρ' k k' • pointingZ ρ)) ⬝ᵥ
        pointingX ρ k =
      (transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k) * pointingOmegaZ ρ ρ' k k' := by
  rw [map_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm _ (pointingX ρ k),
    triple_product_permutation, show pointingZ ρ ⨯₃ pointingX ρ k = pointingY ρ k from rfl,
    mul_comm]

private lemma cross_omegaZ_pointingZ_dot_pointingY (ρ ρ' k k' : Fin 3 → ℝ) :
    (transverseAngularVel ρ ρ' ⨯₃ (pointingOmegaZ ρ ρ' k k' • pointingZ ρ)) ⬝ᵥ
        pointingY ρ k =
      -((transverseAngularVel ρ ρ' ⬝ᵥ pointingX ρ k) * pointingOmegaZ ρ ρ' k k') := by
  rw [map_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm _ (pointingY ρ k),
    triple_product_permutation]
  have hzy : pointingZ ρ ⨯₃ pointingY ρ k = -pointingX ρ k := by
    by_cases hρ : ρ = 0
    · subst hρ; simp
    · rw [← cross_anticomm (pointingY ρ k), pointingY_cross_pointingZ hρ]
  rw [hzy, dotProduct_neg, mul_comm, neg_mul]

/-- Reformulation of `PaperLib.Dynamics.pointingAlphaZ` directly in terms of the derivative
$\dot{\omega}_{\perp} = \omega_{\perp}(\rho, \rho'') -
\frac{2(\rho \cdot \rho')}{\rho \cdot \rho}\omega_{\perp}(\rho, \rho')$ of the transverse
angular velocity, making explicit the $-2\Omega_x\Omega_z k_z$ Coriolis coupling term. -/
theorem pointingAlphaZ_eq_transverseVelDeriv (ρ ρ' ρ'' k k' k'' : Fin 3 → ℝ) :
    pointingAlphaZ ρ ρ' ρ'' k k' k'' =
      let ωp := transverseAngularVel ρ ρ'
      let ωp' := transverseAngularVel ρ ρ'' - (2 * (ρ ⬝ᵥ ρ') / (ρ ⬝ᵥ ρ)) • ωp
      let Ωx := ωp ⬝ᵥ pointingX ρ k; let Ωy := ωp ⬝ᵥ pointingY ρ k
      let Ωz := pointingOmegaZ ρ ρ' k k'
      let ky := k ⬝ᵥ pointingY ρ k; let kz := k ⬝ᵥ pointingZ ρ
      ((ωp' ⬝ᵥ pointingY ρ k) * kz - 2 * Ωx * Ωz * kz - Ωx * Ωy * ky +
        2 * Ωy * (k' ⬝ᵥ pointingZ ρ) - 2 * Ωz * (k' ⬝ᵥ pointingY ρ k) -
        k'' ⬝ᵥ pointingX ρ k) / ky := by
  rw [pointingAlphaZ_apply, pointingTransverseAccel_apply]
  dsimp only
  rw [add_dotProduct, cross_omegaZ_pointingZ_dot_pointingY]
  ring

/-- Derivative of the transverse angular velocity $\omega_{\perp}(\rho(s), \rho'(s))$ along a
twice-differentiable curve $\rho$ with $\rho(t) \neq 0$:
$\frac{\mathrm{d}}{\mathrm{d}s}\omega_{\perp}(\rho(s), \rho'(s))\big|_{s=t} =
\omega_{\perp}(\rho(t), \rho'') -
\frac{2(\rho(t) \cdot \rho'(t))}{\rho(t) \cdot \rho(t)}\,\omega_{\perp}(\rho(t), \rho'(t))$. -/
theorem hasDerivAt_transverseAngularVel {ρ ρ' : ℝ → Fin 3 → ℝ} {ρ'' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (ρ' t) t) (hρ' : HasDerivAt ρ' ρ'' t) (hρ0 : ρ t ≠ 0) :
    HasDerivAt (fun s ↦ transverseAngularVel (ρ s) (ρ' s))
      (transverseAngularVel (ρ t) ρ'' -
        (2 * (ρ t ⬝ᵥ ρ' t) / (ρ t ⬝ᵥ ρ t)) • transverseAngularVel (ρ t) (ρ' t)) t := by
  have hdot_pos : 0 < ρ t ⬝ᵥ ρ t := dotProduct_self_pos_of_ne_zero hρ0
  have hdot : HasDerivAt (fun s ↦ ρ s ⬝ᵥ ρ s) (2 * (ρ t ⬝ᵥ ρ' t)) t := by
    refine (hasDerivAt_dotProduct hρ hρ).congr_deriv ?_
    rw [dotProduct_comm (ρ' t) (ρ t), two_mul]
  have hcross : HasDerivAt (fun s ↦ ρ s ⨯₃ ρ' s) (ρ t ⨯₃ ρ'') t := by
    refine (hasDerivAt_cross hρ hρ').congr_deriv ?_
    rw [cross_self, zero_add]
  refine (((hdot.inv hdot_pos.ne').smul hcross).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦
      (transverseAngularVel_apply (ρ s) (ρ' s)).symm)).congr_deriv ?_
  rw [transverseAngularVel_apply, transverseAngularVel_apply, Pi.inv_apply]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hne : ρ t ⬝ᵥ ρ t ≠ 0 := hdot_pos.ne'
  field_simp
  ring

private lemma cross_pointingSpatialAngularVel_triad {ρ ρ' k k' : Fin 3 → ℝ}
    (hρ0 : ρ ≠ 0) (hk0 : pointingZ ρ ⨯₃ k ≠ 0) :
    let ω := pointingSpatialAngularVel ρ ρ' k k'
    let Ωx := transverseAngularVel ρ ρ' ⬝ᵥ pointingX ρ k
    let Ωy := transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k
    let Ωz := pointingOmegaZ ρ ρ' k k'
    ω ⨯₃ pointingX ρ k = Ωz • pointingY ρ k - Ωy • pointingZ ρ ∧
    ω ⨯₃ pointingY ρ k = Ωx • pointingZ ρ - Ωz • pointingX ρ k ∧
    ω ⨯₃ pointingZ ρ = Ωy • pointingX ρ k - Ωx • pointingY ρ k := by
  set z := pointingZ ρ; set x := pointingX ρ k; set y := pointingY ρ k
  set ω := pointingSpatialAngularVel ρ ρ' k k'
  set Ωx := transverseAngularVel ρ ρ' ⬝ᵥ x; set Ωy := transverseAngularVel ρ ρ' ⬝ᵥ y
  set Ωz := pointingOmegaZ ρ ρ' k k'
  have hω : ω = Ωx • x + Ωy • y + Ωz • z := by
    have hexp := vec_eq_pointingFrame_expansion hρ0 hk0 ω
    rwa [pointingSpatialAngularVel_dot_pointingX, pointingSpatialAngularVel_dot_pointingY,
      pointingSpatialAngularVel_dot_pointingZ ρ' k k' hρ0] at hexp
  have hxy : x ⨯₃ y = z := pointingX_cross_pointingY hk0
  have hyz : y ⨯₃ z = x := pointingY_cross_pointingZ hρ0
  have hzx : z ⨯₃ x = y := rfl
  have hyx : y ⨯₃ x = -z := by rw [← cross_anticomm x y, hxy]
  have hzy : z ⨯₃ y = -x := by rw [← cross_anticomm y z, hyz]
  have hxz : x ⨯₃ z = -y := by rw [← cross_anticomm z x, hzx]
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [hω]
  all_goals simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    smul_zero, zero_add, add_zero, hxy, hyz, hzx, hyx, hzy, hxz, smul_neg]
  all_goals abel

private theorem hasDerivAt_pointingOmegaZ
    {ρ ρ' k k' : ℝ → Fin 3 → ℝ} {ρ'' k'' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (ρ' t) t) (hρ' : HasDerivAt ρ' ρ'' t)
    (hk : HasDerivAt k (k' t) t) (hk' : HasDerivAt k' k'' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) :
    HasDerivAt (fun s ↦ pointingOmegaZ (ρ s) (ρ' s) (k s) (k' s))
      (pointingAlphaZ (ρ t) (ρ' t) ρ'' (k t) (k' t) k'') t := by
  set z := pointingZ (ρ t); set x := pointingX (ρ t) (k t); set y := pointingY (ρ t) (k t)
  set ω_perp := transverseAngularVel (ρ t) (ρ' t)
  set Ωx := ω_perp ⬝ᵥ x; set Ωy := ω_perp ⬝ᵥ y
  set Ωz := pointingOmegaZ (ρ t) (ρ' t) (k t) (k' t)
  set ω := pointingSpatialAngularVel (ρ t) (ρ' t) (k t) (k' t)
  set ky := k t ⬝ᵥ y; set kz := k t ⬝ᵥ z
  set α_perp := pointingTransverseAccel (ρ t) (ρ' t) ρ'' (k t) (k' t)
  obtain ⟨hωx, hωy, hωz⟩ := cross_pointingSpatialAngularVel_triad (ρ' := ρ' t) (k' := k' t) hρ0 hk0
  have hz_d : HasDerivAt (fun s ↦ pointingZ (ρ s)) (ω ⨯₃ z) t := by
    rw [pointingSpatialAngularVel_cross_pointingZ]; exact hasDerivAt_pointingZ hρ hρ0
  have hx_d := hasDerivAt_pointingX hρ hk hρ0 hk0
  have hy_d := hasDerivAt_pointingY hρ hk hρ0 hk0
  have hωp_d := hasDerivAt_transverseAngularVel hρ hρ' hρ0
  have h_ωy : HasDerivAt
      (fun s ↦ transverseAngularVel (ρ s) (ρ' s) ⬝ᵥ pointingY (ρ s) (k s))
      (α_perp ⬝ᵥ y) t := by
    refine (hasDerivAt_dotProduct hωp_d hy_d).congr_deriv ?_
    dsimp only [α_perp, y, ω_perp]
    rw [hωy, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
      dotProduct_transverseAngularVel_pointingZ, mul_zero, zero_sub,
      pointingTransverseAccel_apply, add_dotProduct, cross_omegaZ_pointingZ_dot_pointingY]
    ring
  have h_kz : HasDerivAt (fun s ↦ k s ⬝ᵥ pointingZ (ρ s)) (k' t ⬝ᵥ z - Ωx * ky) t := by
    refine (hasDerivAt_dotProduct hk hz_d).congr_deriv ?_
    dsimp only [z, Ωx, ky, ω_perp, x, y]
    rw [hωz, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
      dotProduct_pointingX_ref, mul_zero, zero_sub]
    ring
  have h_k'x : HasDerivAt (fun s ↦ k' s ⬝ᵥ pointingX (ρ s) (k s))
      (k'' ⬝ᵥ x + Ωz * (k' t ⬝ᵥ y) - Ωy * (k' t ⬝ᵥ z)) t := by
    refine (hasDerivAt_dotProduct hk' hx_d).congr_deriv ?_
    dsimp only [x, Ωz, Ωy, ω_perp, y, z]
    rw [hωx, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul]
    ring
  have h_ky : HasDerivAt (fun s ↦ k s ⬝ᵥ pointingY (ρ s) (k s)) (k' t ⬝ᵥ y + Ωx * kz) t := by
    refine (hasDerivAt_dotProduct hk hy_d).congr_deriv ?_
    dsimp only [y, Ωx, kz, ω_perp, x, z]
    rw [hωy, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
      dotProduct_pointingX_ref, mul_zero, sub_zero, mul_comm]
  have hky_ne : ky ≠ 0 := dotProduct_pointingY_ref_ne_zero hk0
  refine (((h_ωy.mul h_kz).sub h_k'x |>.div h_ky hky_ne).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦
      (pointingOmegaZ_apply (ρ s) (ρ' s) (k s) (k' s)).symm)).congr_deriv ?_
  rw [pointingAlphaZ_apply]
  change (((α_perp ⬝ᵥ y) * kz + Ωy * (k' t ⬝ᵥ z - Ωx * ky) -
      (k'' ⬝ᵥ x + Ωz * (k' t ⬝ᵥ y) - Ωy * (k' t ⬝ᵥ z))) * ky -
      (Ωy * kz - k' t ⬝ᵥ x) * (k' t ⬝ᵥ y + Ωx * kz)) / ky ^ 2 =
    ((α_perp ⬝ᵥ y) * kz - Ωx * Ωz * kz - Ωx * Ωy * ky +
      2 * Ωy * (k' t ⬝ᵥ z) - 2 * Ωz * (k' t ⬝ᵥ y) - k'' ⬝ᵥ x) / ky
  have hΩz_def : Ωz = (Ωy * kz - k' t ⬝ᵥ x) / ky := rfl
  rw [hΩz_def]
  field_simp
  ring

/-- Derivative of the spatial-frame pointing angular velocity
$\omega(\rho(s), \rho'(s), k(s), k'(s))$ along twice-differentiable curves $\rho$ and $k$ with
$\rho(t) \neq 0$ and $\hat{z}(\rho(t)) \times k(t) \neq 0$:
$\frac{\mathrm{d}}{\mathrm{d}s}\omega(\rho(s), \rho'(s), k(s), k'(s))\big|_{s=t} =
\alpha(\rho(t), \rho'(t), \rho'', k(t), k'(t), k'')$. -/
theorem hasDerivAt_pointingSpatialAngularVel
    {ρ ρ' k k' : ℝ → Fin 3 → ℝ} {ρ'' k'' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (ρ' t) t) (hρ' : HasDerivAt ρ' ρ'' t)
    (hk : HasDerivAt k (k' t) t) (hk' : HasDerivAt k' k'' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) :
    HasDerivAt (fun s ↦ pointingSpatialAngularVel (ρ s) (ρ' s) (k s) (k' s))
      (pointingSpatialAngularAccel (ρ t) (ρ' t) ρ'' (k t) (k' t) k'') t := by
  have hωp := hasDerivAt_transverseAngularVel hρ hρ' hρ0
  have hΩz := hasDerivAt_pointingOmegaZ hρ hρ' hk hk' hρ0 hk0
  have hz := hasDerivAt_pointingZ hρ hρ0
  refine ((hωp.fun_add (hΩz.smul hz)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦
      (pointingSpatialAngularVel_apply (ρ s) (ρ' s) (k s) (k' s)).symm)).congr_deriv ?_
  rw [pointingSpatialAngularAccel_apply, pointingTransverseAccel_apply, map_smul]
  abel

/-- Derivative of the body-frame pointing angular velocity
$\Omega(\rho(s), \rho'(s), k(s), k'(s))$ along twice-differentiable curves $\rho$ and $k$ with
$\rho(t) \neq 0$ and $\hat{z}(\rho(t)) \times k(t) \neq 0$:
$\frac{\mathrm{d}}{\mathrm{d}s}\Omega(\rho(s), \rho'(s), k(s), k'(s))\big|_{s=t} =
\dot{\Omega}(\rho(t), \rho'(t), \rho'', k(t), k'(t), k'')$. -/
theorem hasDerivAt_pointingBodyAngularVel
    {ρ ρ' k k' : ℝ → Fin 3 → ℝ} {ρ'' k'' : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (ρ' t) t) (hρ' : HasDerivAt ρ' ρ'' t)
    (hk : HasDerivAt k (k' t) t) (hk' : HasDerivAt k' k'' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k t ≠ 0) :
    HasDerivAt (fun s ↦ pointingBodyAngularVel (ρ s) (ρ' s) (k s) (k' s))
      (pointingBodyAngularAccel (ρ t) (ρ' t) ρ'' (k t) (k' t) k'') t := by
  have hωp := hasDerivAt_transverseAngularVel hρ hρ' hρ0
  have hx := hasDerivAt_pointingX hρ hk hρ0 hk0
  have hy := hasDerivAt_pointingY hρ hk hρ0 hk0
  have hΩz := hasDerivAt_pointingOmegaZ hρ hρ' hk hk' hρ0 hk0
  obtain ⟨hωx, hωy, _⟩ := cross_pointingSpatialAngularVel_triad (ρ' := ρ' t) (k' := k' t) hρ0 hk0
  have hi0 : HasDerivAt (fun s ↦ pointingBodyAngularVel (ρ s) (ρ' s) (k s) (k' s) 0)
      (pointingBodyAngularAccel (ρ t) (ρ' t) ρ'' (k t) (k' t) k'' 0) t := by
    refine (hasDerivAt_dotProduct hωp hx).congr_deriv ?_
    rw [hωx, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
      dotProduct_transverseAngularVel_pointingZ, mul_zero, sub_zero,
      pointingBodyAngularAccel_apply, Matrix.cons_val_zero, pointingTransverseAccel_apply,
      add_dotProduct, cross_omegaZ_pointingZ_dot_pointingX]
    ring
  have hi1 : HasDerivAt (fun s ↦ pointingBodyAngularVel (ρ s) (ρ' s) (k s) (k' s) 1)
      (pointingBodyAngularAccel (ρ t) (ρ' t) ρ'' (k t) (k' t) k'' 1) t := by
    refine (hasDerivAt_dotProduct hωp hy).congr_deriv ?_
    rw [hωy, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
      dotProduct_transverseAngularVel_pointingZ, mul_zero, zero_sub,
      pointingBodyAngularAccel_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      pointingTransverseAccel_apply, add_dotProduct, cross_omegaZ_pointingZ_dot_pointingY]
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hi0
  · exact hi1
  · exact hΩz

/-- Constant-reference specialization ($k' = 0$) of `PaperLib.Dynamics.pointingOmegaZ` in
frame-projection form:
$\Omega_z(\rho, \rho', k, 0) =
\frac{(\omega_{\perp}(\rho, \rho') \cdot \hat{y}(\rho, k))(k \cdot \hat{z}(\rho))}
{k \cdot \hat{y}(\rho, k)}$. -/
theorem pointingOmegaZ_const_ref_eq (ρ ρ' k : Fin 3 → ℝ) :
    pointingOmegaZ ρ ρ' k 0 =
      ((transverseAngularVel ρ ρ' ⬝ᵥ pointingY ρ k) * (k ⬝ᵥ pointingZ ρ)) /
        (k ⬝ᵥ pointingY ρ k) := by
  rw [pointingOmegaZ_apply, zero_dotProduct, sub_zero]

/-- Constant-reference specialization ($k(s) \equiv k$) of
`PaperLib.Dynamics.hasDerivAt_pointingFrame`. -/
theorem hasDerivAt_pointingFrame_const_ref {ρ : ℝ → Fin 3 → ℝ} {ρ' k : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k ≠ 0)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ pointingFrame (ρ s) k i j)
      ((TauCeti.crossProductMatrix ℝ (pointingSpatialAngularVel (ρ t) ρ' k 0) *
        pointingFrame (ρ t) k) i j) t :=
  hasDerivAt_pointingFrame hρ (hasDerivAt_const t k) hρ0 hk0 i j

/-- Constant-reference specialization ($k(s) \equiv k$) of
`PaperLib.Dynamics.hasDerivAt_pointingSpatialAngularVel`. -/
theorem hasDerivAt_pointingSpatialAngularVel_const_ref
    {ρ ρ' : ℝ → Fin 3 → ℝ} {ρ'' k : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (ρ' t) t) (hρ' : HasDerivAt ρ' ρ'' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k ≠ 0) :
    HasDerivAt (fun s ↦ pointingSpatialAngularVel (ρ s) (ρ' s) k 0)
      (pointingSpatialAngularAccel (ρ t) (ρ' t) ρ'' k 0 0) t :=
  hasDerivAt_pointingSpatialAngularVel hρ hρ' (hasDerivAt_const t k)
    (hasDerivAt_const t (0 : Fin 3 → ℝ)) hρ0 hk0

/-- Constant-reference specialization ($k(s) \equiv k$) of
`PaperLib.Dynamics.hasDerivAt_pointingBodyAngularVel`. -/
theorem hasDerivAt_pointingBodyAngularVel_const_ref
    {ρ ρ' : ℝ → Fin 3 → ℝ} {ρ'' k : Fin 3 → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (ρ' t) t) (hρ' : HasDerivAt ρ' ρ'' t)
    (hρ0 : ρ t ≠ 0) (hk0 : pointingZ (ρ t) ⨯₃ k ≠ 0) :
    HasDerivAt (fun s ↦ pointingBodyAngularVel (ρ s) (ρ' s) k 0)
      (pointingBodyAngularAccel (ρ t) (ρ' t) ρ'' k 0 0) t :=
  hasDerivAt_pointingBodyAngularVel hρ hρ' (hasDerivAt_const t k)
    (hasDerivAt_const t (0 : Fin 3 → ℝ)) hρ0 hk0

end PointingAngularAcceleration

/-! ### 4. Iterated exponential smooth maximum and continuous-time convergence -/

section IteratedExponentialSoftmax

/-- The $n$-fold iterated real exponential $E_n(x)$, defined recursively by $E_0(x) = x$ and
$E_{n+1}(x) = \exp(E_n(x))$. -/
@[expose] noncomputable def iteratedExp : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => Real.exp (iteratedExp n x)

/-- Definitional unfolding of `PaperLib.Dynamics.iteratedExp`. -/
theorem iteratedExp_def (n : ℕ) (x : ℝ) :
    iteratedExp n x = match n with
      | 0 => x
      | k + 1 => Real.exp (iteratedExp k x) := by
  cases n <;> rfl

/-- Base evaluation of `PaperLib.Dynamics.iteratedExp` at `0`. -/
@[simp, grind =] theorem iteratedExp_zero (x : ℝ) : iteratedExp 0 x = x := rfl

/-- Recursive evaluation of `PaperLib.Dynamics.iteratedExp` at `n + 1`. -/
@[simp, grind =] theorem iteratedExp_succ (n : ℕ) (x : ℝ) :
    iteratedExp (n + 1) x = Real.exp (iteratedExp n x) := rfl

/-- For every $n \in \mathbb{N}$, $x \mapsto E_n(x)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_iteratedExp (n : ℕ) : StrictMono (iteratedExp n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih => exact Real.exp_strictMono.comp ih

/-- Commutation of $E_n$ with binary maximum:
$E_n(\max(a, b)) = \max(E_n(a), E_n(b))$. -/
theorem iteratedExp_max (n : ℕ) (a b : ℝ) :
    iteratedExp n (max a b) = max (iteratedExp n a) (iteratedExp n b) :=
  (strictMono_iteratedExp n).monotone.map_max

/-- Commutation of $E_n$ with nonempty finite suprema:
$E_n(\sup_{i \in s} f(i)) = \sup_{i \in s} E_n(f(i))$. -/
theorem iteratedExp_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (n : ℕ) :
    iteratedExp n (s.sup' hs f) = s.sup' hs fun i ↦ iteratedExp n (f i) :=
  Finset.apply_sup'_eq_sup'_comp hs (iteratedExp n)
    fun _ _ ↦ (strictMono_iteratedExp n).monotone.map_max

/-- Strict step growth along the iterated exponential tower: $E_n(x) < E_{n+1}(x)$. -/
theorem iteratedExp_lt_succ (n : ℕ) (x : ℝ) : iteratedExp n x < iteratedExp (n + 1) x := by
  rw [iteratedExp_succ]
  linarith [Real.add_one_le_exp (iteratedExp n x)]

/-- Monotonicity in the iteration index: $m \le n \implies E_m(x) \le E_n(x)$. -/
theorem iteratedExp_le_of_le {m n : ℕ} (h : m ≤ n) (x : ℝ) :
    iteratedExp m x ≤ iteratedExp n x :=
  (strictMono_nat_of_lt_succ fun k ↦ iteratedExp_lt_succ k x).monotone h

/-- Tower attainment over $\{0, \dots, n\}$:
$\max_{0 \le k \le n} E_k(x) = E_n(x)$. -/
theorem sup'_iteratedExp_range (n : ℕ) (x : ℝ) :
    (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun k ↦ iteratedExp k x) =
      iteratedExp n x := by
  refine le_antisymm ?_ (Finset.le_sup' (fun k ↦ iteratedExp k x)
    (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  exact Finset.sup'_le _ _ fun k hk ↦
    iteratedExp_le_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x

private lemma le_sSup_Icc_of_continuous {t₀ t_f : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ t ∈ Set.Icc t₀ t_f, f t ≤ sSup (f '' Set.Icc t₀ t_f) :=
  fun _ ht_mem ↦ le_csSup (isCompact_Icc.image hf).bddAbove (Set.mem_image_of_mem f ht_mem)

private lemma exists_subinterval_gt_of_lt_sSup {t₀ t_f y : ℝ} (ht : t₀ < t_f)
    {f : ℝ → ℝ} (hf : Continuous f) (hy : y < sSup (f '' Set.Icc t₀ t_f)) :
    ∃ a b : ℝ, t₀ ≤ a ∧ a < b ∧ b ≤ t_f ∧ ∀ t ∈ Set.Icc a b, y < f t := by
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le) hf.continuousOn
  have hsup_eq : f t_max = sSup (f '' Set.Icc t₀ t_f) := le_antisymm
    (le_sSup_Icc_of_continuous hf t_max ht_max_mem)
    (csSup_le ((Set.nonempty_Icc.mpr ht.le).image f) fun _ ⟨t, ht_m, ht_e⟩ ↦ ht_e ▸ ht_max ht_m)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hf.continuousAt (f t_max - y) (sub_pos.mpr (hsup_eq ▸ hy))
  refine ⟨max t₀ (t_max - δ / 2), min t_f (t_max + δ / 2), le_max_left _ _,
    lt_min (max_lt ht (by linarith [ht_max_mem.2, hδ_pos]))
      (max_lt (by linarith [ht_max_mem.1, hδ_pos]) (by linarith)),
    min_le_left _ _, fun t ht_ab ↦ ?_⟩
  have ht1 : t_max - δ / 2 ≤ t := le_trans (le_max_right _ _) ht_ab.1
  have ht2 : t ≤ t_max + δ / 2 := le_trans ht_ab.2 (min_le_right _ _)
  have hfdist := hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith : dist t t_max < δ)
  rw [Real.dist_eq, abs_lt] at hfdist
  linarith

private lemma const_mul_le_integral_of_subinterval {t₀ t_f a b c : ℝ}
    (ha : t₀ ≤ a) (hab : a < b) (hb : b ≤ t_f) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) (hc : ∀ t ∈ Set.Icc a b, c ≤ g t) :
    (b - a) * c ≤ ∫ t in t₀..t_f, g t := by
  have hint : ∀ u v, IntervalIntegrable g MeasureTheory.volume u v :=
    fun u v ↦ hg.intervalIntegrable u v
  have hmono : ∫ t in a..b, c ≤ ∫ t in a..b, g t := intervalIntegral.integral_mono_on
    (μ := MeasureTheory.volume) hab.le (continuous_const.intervalIntegrable a b) (hint a b) hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint t₀ a) (hint a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint t₀ b) (hint b t_f)
  have h0a := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ha fun t _ ↦ hg_nonneg t
  have hbf := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hb fun t _ ↦ hg_nonneg t
  linarith

private lemma integral_le_const_mul_of_le {t₀ t_f C : ℝ} (ht : t₀ < t_f)
    {g : ℝ → ℝ} (hg : Continuous g) (hC : ∀ t ∈ Set.Icc t₀ t_f, g t ≤ C) :
    ∫ t in t₀..t_f, g t ≤ (t_f - t₀) * C := by
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.le
    (hg.intervalIntegrable t₀ t_f) (continuous_const.intervalIntegrable t₀ t_f) hC
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono

private lemma log_mul_exp_div_le {I A B N : ℝ} (hI : 0 < I) (hN : 0 < N)
    (h : I ≤ A * Real.exp (N * B)) : Real.log I / N ≤ B + Real.log A / N := by
  have hA : 0 < A := by
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos (N * B)).le]
  have hlog : Real.log I ≤ Real.log A + N * B :=
    (Real.log_le_log hI h).trans_eq (by rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp])
  calc Real.log I / N ≤ (Real.log A + N * B) / N := div_le_div_of_nonneg_right hlog hN.le
    _ = B + Real.log A / N := by rw [add_div, mul_div_cancel_left₀ B hN.ne', add_comm]

private lemma le_log_mul_exp_div {I A B N : ℝ} (hA : 0 < A) (hN : 0 < N)
    (h : A * Real.exp (N * B) ≤ I) : B + Real.log A / N ≤ Real.log I / N := by
  have hlog : Real.log A + N * B ≤ Real.log I :=
    (by rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] :
      Real.log A + N * B = Real.log (A * Real.exp (N * B))).trans_le
      (Real.log_le_log (mul_pos hA (Real.exp_pos _)) h)
  calc B + Real.log A / N = (Real.log A + N * B) / N := by
        rw [add_div, mul_div_cancel_left₀ B hN.ne', add_comm]
    _ ≤ Real.log I / N := div_le_div_of_nonneg_right hlog hN.le

private lemma eventually_div_atTop_le (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in Filter.atTop, c / N ≤ ε :=
  ((tendsto_const_nhds.div_atTop Filter.tendsto_id).eventually (ge_mem_nhds hε)).mono fun _ h ↦ h

private lemma eventually_neg_le_div_atTop (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in Filter.atTop, -ε ≤ c / N :=
  ((tendsto_const_nhds.div_atTop Filter.tendsto_id).eventually
    (le_mem_nhds (neg_lt_zero.mpr hε))).mono fun _ h ↦ h

private lemma integral_exp_mul_bounds {t₀ t_f a b y : ℝ} (ht : t₀ < t_f)
    (ha : t₀ ≤ a) (hab : a < b) (hb : b ≤ t_f) {f : ℝ → ℝ} (hf : Continuous f)
    (hsub : ∀ t ∈ Set.Icc a b, y ≤ f t) {N : ℝ} (hN : 0 < N) :
    (b - a) * Real.exp (N * y) ≤ ∫ t in t₀..t_f, Real.exp (N * f t) ∧
      ∫ t in t₀..t_f, Real.exp (N * f t) ≤
        (t_f - t₀) * Real.exp (N * sSup (f '' Set.Icc t₀ t_f)) := by
  have hcont : Continuous fun t ↦ Real.exp (N * f t) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  exact ⟨const_mul_le_integral_of_subinterval ha hab hb hcont (fun t ↦ (Real.exp_pos _).le)
      fun t ht_ab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsub t ht_ab) hN.le),
    integral_le_const_mul_of_le ht hcont fun t ht_tf ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sSup_Icc_of_continuous hf t ht_tf) hN.le)⟩

private lemma integral_exp_exp_mul_bounds {t₀ t_f a b y : ℝ} (ht : t₀ < t_f)
    (ha : t₀ ≤ a) (hab : a < b) (hb : b ≤ t_f) {f : ℝ → ℝ} (hf : Continuous f)
    (hsub : ∀ t ∈ Set.Icc a b, y ≤ f t) {N : ℝ} (hN : 0 < N) :
    (b - a) * Real.exp (Real.exp (N * y)) ≤
        ∫ t in t₀..t_f, Real.exp (Real.exp (N * f t)) ∧
      ∫ t in t₀..t_f, Real.exp (Real.exp (N * f t)) ≤
        (t_f - t₀) * Real.exp (Real.exp (N * sSup (f '' Set.Icc t₀ t_f))) := by
  have hcont : Continuous fun t ↦ Real.exp (Real.exp (N * f t)) :=
    Real.continuous_exp.comp (Real.continuous_exp.comp (continuous_const.mul hf))
  exact ⟨const_mul_le_integral_of_subinterval ha hab hb hcont (fun t ↦ (Real.exp_pos _).le)
      fun t ht_ab ↦ Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hsub t ht_ab) hN.le)),
    integral_le_const_mul_of_le ht hcont fun t ht_tf ↦
      Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_sSup_Icc_of_continuous hf t ht_tf) hN.le))⟩

/-- Continuous-time single-exponential softmax convergence on a compact interval $[t_0, t_f]$
($t_0 < t_f$) for any continuous function $f \colon \mathbb{R} \to \mathbb{R}$:
$\lim_{N \to \infty} \frac{1}{N} \ln \left(\int_{t_0}^{t_f} \exp(N f(t))\,\mathrm{d}t\right) =
\sup_{t \in [t_0, t_f]} f(t)$. -/
theorem tendsto_logIntegralExp_div {t₀ t_f : ℝ} (ht : t₀ < t_f)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun N : ℝ ↦ Real.log (∫ t in t₀..t_f, Real.exp (N * f t)) / N)
      Filter.atTop (nhds (sSup (f '' Set.Icc t₀ t_f))) := by
  set S := sSup (f '' Set.Icc t₀ t_f)
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨a, b, ha, hab, hb, hsub⟩ :=
    exists_subinterval_gt_of_lt_sSup ht hf (by linarith : S - ε / 4 < S)
  have hsub_le : ∀ t ∈ Set.Icc a b, S - ε / 4 ≤ f t := fun t ht_ab ↦ (hsub t ht_ab).le
  have h_upper : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log (∫ t in t₀..t_f, Real.exp (N * f t)) / N ≤ S + ε / 2 := by
    refine ((Filter.eventually_gt_atTop 0).and
      (eventually_div_atTop_le (Real.log (t_f - t₀)) (ε / 2) (by linarith))).mono
      fun N ⟨hN, hdiv⟩ ↦ ?_
    obtain ⟨hlow, hhigh⟩ := integral_exp_mul_bounds ht ha hab hb hf hsub_le hN
    have hpos : 0 < ∫ t in t₀..t_f, Real.exp (N * f t) :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (Real.exp_pos _)) hlow
    linarith [log_mul_exp_div_le hpos hN hhigh]
  have h_lower : ∀ᶠ N : ℝ in Filter.atTop,
      S - ε / 2 ≤ Real.log (∫ t in t₀..t_f, Real.exp (N * f t)) / N := by
    refine ((Filter.eventually_gt_atTop 0).and
      (eventually_neg_le_div_atTop (Real.log (b - a)) (ε / 4) (by linarith))).mono
      fun N ⟨hN, hdiv⟩ ↦ ?_
    obtain ⟨hlow, _⟩ := integral_exp_mul_bounds ht ha hab hb hf hsub_le hN
    linarith [le_log_mul_exp_div (sub_pos.mpr hab) hN hlow]
  refine (h_lower.and h_upper).mono fun N ⟨hl, hu⟩ ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma eventually_exp_mul_ge (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℝ in Filter.atTop, c ≤ Real.exp (N * r) :=
  (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_mul_const hr)).eventually
    (Filter.eventually_ge_atTop c)

/-- Continuous-time double-exponential softmax approximation convergence on a compact interval
$[t_0, t_f]$ ($t_0 < t_f$) for any continuous function $f \colon \mathbb{R} \to \mathbb{R}$ with
positive supremum $\sup_{t \in [t_0, t_f]} f(t) > 0$ and scaling constant $M > 0$:
$\lim_{N \to \infty} \frac{1}{N} \ln \ln \left(\frac{1}{M}
\int_{t_0}^{t_f} \exp\bigl(\exp(N f(t))\bigr)\,\mathrm{d}t\right) =
\sup_{t \in [t_0, t_f]} f(t)$. -/
theorem tendsto_iteratedExpApprox_max {t₀ t_f : ℝ} (ht : t₀ < t_f)
    {f : ℝ → ℝ} (hf : Continuous f) (hmax : 0 < sSup (f '' Set.Icc t₀ t_f))
    {M : ℝ} (hM : 0 < M) :
    Filter.Tendsto
      (fun N : ℝ ↦
        Real.log (Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M)) / N)
      Filter.atTop (nhds (sSup (f '' Set.Icc t₀ t_f))) := by
  set S := sSup (f '' Set.Icc t₀ t_f)
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  set δ := min (ε / 4) (S / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have hSδ_pos : 0 < S - δ := by linarith [min_le_right (ε / 4) (S / 2)]
  obtain ⟨a, b, ha, hab, hb, hsub⟩ :=
    exists_subinterval_gt_of_lt_sSup ht hf (by linarith : S - δ < S)
  have hsub_le : ∀ t ∈ Set.Icc a b, S - δ ≤ f t := fun t ht_ab ↦ (hsub t ht_ab).le
  set c := (b - a) / M; set C := (t_f - t₀) / M
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hab) hM
  have hC_pos : 0 < C := div_pos (sub_pos.mpr ht) hM
  have h_low_inner : ∀ᶠ N : ℝ in Filter.atTop,
      (1 / 2 : ℝ) * Real.exp (N * (S - δ)) ≤
        Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M) := by
    refine ((Filter.eventually_gt_atTop 0).and
      (eventually_exp_mul_ge (2 * |Real.log c|) hSδ_pos)).mono fun N ⟨hN, hbig⟩ ↦ ?_
    obtain ⟨hlow, _⟩ := integral_exp_exp_mul_bounds ht ha hab hb hf hsub_le hN
    have hint : c * Real.exp (Real.exp (N * (S - δ))) ≤
        (∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M :=
      (div_mul_eq_mul_div (b - a) M _).symm ▸ div_le_div_of_nonneg_right hlow hM.le
    have hlog : Real.exp (N * (S - δ)) + Real.log c ≤
        Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M) :=
      (by rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm] :
        Real.exp (N * (S - δ)) + Real.log c =
          Real.log (c * Real.exp (Real.exp (N * (S - δ))))).trans_le
        (Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hint)
    linarith [neg_le_abs (Real.log c)]
  have h_high_inner : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M) ≤
        2 * Real.exp (N * S) := by
    refine ((Filter.eventually_gt_atTop 0).and
      (eventually_exp_mul_ge (Real.log C) hmax)).mono fun N ⟨hN, hbig⟩ ↦ ?_
    obtain ⟨hlow, hhigh⟩ := integral_exp_exp_mul_bounds ht ha hab hb hf hsub_le hN
    have hint : (∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M ≤
        C * Real.exp (Real.exp (N * S)) :=
      (div_mul_eq_mul_div (t_f - t₀) M _).symm ▸ div_le_div_of_nonneg_right hhigh hM.le
    have hint_pos : 0 < (∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M :=
      div_pos (lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (Real.exp_pos _)) hlow) hM
    have hlog : Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M) ≤
        Real.exp (N * S) + Real.log C :=
      (Real.log_le_log hint_pos hint).trans_eq
        (by rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm])
    linarith
  have h_upper : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log (Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M)) / N ≤
        S + ε / 4 := by
    refine ((Filter.eventually_gt_atTop 0).and (h_low_inner.and (h_high_inner.and
      (eventually_div_atTop_le (Real.log 2) (ε / 4) (by linarith))))).mono
      fun N ⟨hN, hlow_in, hhigh_in, hdiv⟩ ↦ ?_
    have hinner_pos : 0 < Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hlow_in
    linarith [log_mul_exp_div_le hinner_pos hN hhigh_in]
  have h_lower : ∀ᶠ N : ℝ in Filter.atTop,
      S - ε / 2 ≤
        Real.log (Real.log ((∫ t in t₀..t_f, Real.exp (Real.exp (N * f t))) / M)) / N := by
    refine ((Filter.eventually_gt_atTop 0).and (h_low_inner.and
      (eventually_neg_le_div_atTop (Real.log (1 / 2)) (ε / 4) (by linarith)))).mono
      fun N ⟨hN, hlow_in, hdiv⟩ ↦ ?_
    linarith [le_log_mul_exp_div (by norm_num : (0 : ℝ) < 1 / 2) hN hlow_in]
  refine (h_lower.and h_upper).mono fun N ⟨hl, hu⟩ ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

end IteratedExponentialSoftmax

/-! ### 5. Non-degeneracy witness for time-varying pointing kinematics -/

section TimeVaryingWitness

private def sampleLos (t : ℝ) : Fin 3 → ℝ := ![1, t, t ^ 2]

private lemma sampleLos_apply (t : ℝ) : sampleLos t = ![1, t, t ^ 2] := rfl

private def sampleRef (t : ℝ) : Fin 3 → ℝ := ![-t, 1, t ^ 2]

private lemma sampleRef_apply (t : ℝ) : sampleRef t = ![-t, 1, t ^ 2] := rfl

private lemma sampleLos_ne_zero (t : ℝ) : sampleLos t ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [sampleLos_apply] at h0

private lemma pointingZ_sampleLos_cross_sampleRef_ne_zero (t : ℝ) :
    pointingZ (sampleLos t) ⨯₃ sampleRef t ≠ 0 := by
  rw [pointingZ_cross_ne_zero_iff (sampleLos_ne_zero t)]
  intro h; have h2 := congrFun h 2; simp [sampleLos_apply, sampleRef_apply] at h2; nlinarith

private lemma hasDerivAt_sampleLos (t : ℝ) : HasDerivAt sampleLos ![0, 1, 2 * t] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [sampleLos]
  · simpa using hasDerivAt_const t (1 : ℝ)
  · exact hasDerivAt_id t
  · simpa using (hasDerivAt_pow 2 t)

private lemma hasDerivAt_sampleLosDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![0, 1, 2 * s] : Fin 3 → ℝ)) ![0, 0, 2] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using ((hasDerivAt_id t).const_mul 2)

private lemma hasDerivAt_sampleRef (t : ℝ) : HasDerivAt sampleRef ![-1, 0, 2 * t] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [sampleRef]
  · exact (hasDerivAt_id t).fun_neg
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using (hasDerivAt_pow 2 t)

private lemma hasDerivAt_sampleRefDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![-1, 0, 2 * s] : Fin 3 → ℝ)) ![0, 0, 2] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
  · simpa using hasDerivAt_const t (-1 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using ((hasDerivAt_id t).const_mul 2)

private lemma pointingZ_sampleLos_one :
    pointingZ (sampleLos 1) = (Real.sqrt 3)⁻¹ • ![1, 1, 1] := by
  have hn : euclidNorm (sampleLos 1) = Real.sqrt 3 := by
    rw [euclidNorm_apply]; congr 1
    simp [sampleLos_apply, dotProduct, Fin.sum_univ_three]; norm_num
  rw [pointingZ_apply, unitVec_apply, hn]; ext i; fin_cases i <;> simp [sampleLos_apply]

private lemma pointingX_sample_one :
    pointingX (sampleLos 1) (sampleRef 1) = (Real.sqrt 8)⁻¹ • ![0, -2, 2] := by
  have hcross : pointingZ (sampleLos 1) ⨯₃ sampleRef 1 = (Real.sqrt 3)⁻¹ • ![0, -2, 2] := by
    rw [pointingZ_sampleLos_one, LinearMap.map_smul₂]
    congr 1; ext i; fin_cases i <;> norm_num [sampleRef_apply, cross_apply]
  have hn : euclidNorm (pointingZ (sampleLos 1) ⨯₃ sampleRef 1) =
      (Real.sqrt 3)⁻¹ * Real.sqrt 8 := by
    rw [hcross, euclidNorm_smul, abs_of_pos (inv_pos.mpr (by positivity)), euclidNorm_apply]
    congr 2; simp [dotProduct, Fin.sum_univ_three]; norm_num
  rw [pointingX_apply, unitVec_apply, hn, hcross, smul_smul, mul_inv, inv_inv,
    mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]

private lemma pointingY_sample_one :
    pointingY (sampleLos 1) (sampleRef 1) = (Real.sqrt 24)⁻¹ • ![4, -2, -2] := by
  rw [pointingY_apply, pointingZ_sampleLos_one, pointingX_sample_one, LinearMap.map_smul₂,
    map_smul, smul_smul, ← mul_inv, ← Real.sqrt_mul (by norm_num)]
  congr 1
  · norm_num
  · ext i; fin_cases i <;> norm_num [cross_apply]

private lemma sampleTransverseVel_one :
    transverseAngularVel (sampleLos 1) ![0, 1, 2] = (1 / 3 : ℝ) • ![1, -2, 1] := by
  rw [transverseAngularVel_apply]
  congr 1
  · simp [sampleLos_apply, dotProduct, Fin.sum_univ_three]; norm_num
  · ext i; fin_cases i <;> norm_num [sampleLos_apply, cross_apply]

private lemma sqrt24_eq : Real.sqrt 24 = Real.sqrt 3 * Real.sqrt 8 := by
  rw [← Real.sqrt_mul (by norm_num), show (3 : ℝ) * 8 = 24 by norm_num]

private lemma sampleOmegaZ_one_eq :
    pointingOmegaZ (sampleLos 1) ![0, 1, 2] (sampleRef 1) ![-1, 0, 2] = 5 * Real.sqrt 3 / 12 := by
  rw [pointingOmegaZ_apply, sampleTransverseVel_one, pointingZ_sampleLos_one,
    pointingX_sample_one, pointingY_sample_one]
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, sampleRef_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sqrt24_eq]; field_simp; ring_nf; norm_num

private lemma sampleAlphaZ_one_eq :
    pointingAlphaZ (sampleLos 1) ![0, 1, 2] ![0, 0, 2] (sampleRef 1) ![-1, 0, 2] ![0, 0, 2] =
      -(11 * Real.sqrt 3 / 24) := by
  rw [pointingAlphaZ_eq_transverseVelDeriv]
  dsimp only
  have hωp'' : transverseAngularVel (sampleLos 1) ![0, 0, 2] = (1 / 3 : ℝ) • ![2, -2, 0] := by
    rw [transverseAngularVel_apply]
    congr 1
    · simp [sampleLos_apply, dotProduct, Fin.sum_univ_three]; norm_num
    · ext i; fin_cases i <;> norm_num [sampleLos_apply, cross_apply]
  rw [sampleOmegaZ_one_eq, sampleTransverseVel_one, hωp'', pointingZ_sampleLos_one,
    pointingX_sample_one, pointingY_sample_one]
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    sampleLos_apply, sampleRef_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sqrt24_eq]; field_simp; ring_nf; norm_num

/-- Non-degeneracy witness for time-varying pointing kinematics: the polynomial trajectory
$\rho(t) = (1, t, t^2)$ with time-varying reference vector $k(t) = (-t, 1, t^2)$ generates a
valid $\mathrm{SO}(3)$ pointing frame for all $t \in \mathbb{R}$, satisfies the frame, spatial,
and body angular velocity and angular acceleration differential equations everywhere, and exhibits
strictly nonzero boresight spin rate and boresight angular acceleration at $t = 1$. -/
private theorem pointingKinematics_timeVarying_witness :
    (∀ t : ℝ,
      pointingFrame (sampleLos t) (sampleRef t) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i j, HasDerivAt (fun s ↦ pointingFrame (sampleLos s) (sampleRef s) i j)
        ((TauCeti.crossProductMatrix ℝ
          (pointingSpatialAngularVel (sampleLos t) ![0, 1, 2 * t]
            (sampleRef t) ![-1, 0, 2 * t]) *
          pointingFrame (sampleLos t) (sampleRef t)) i j) t) ∧
      HasDerivAt
        (fun s ↦ pointingSpatialAngularVel (sampleLos s) ![0, 1, 2 * s]
          (sampleRef s) ![-1, 0, 2 * s])
        (pointingSpatialAngularAccel (sampleLos t) ![0, 1, 2 * t] ![0, 0, 2]
          (sampleRef t) ![-1, 0, 2 * t] ![0, 0, 2]) t ∧
      HasDerivAt
        (fun s ↦ pointingBodyAngularVel (sampleLos s) ![0, 1, 2 * s]
          (sampleRef s) ![-1, 0, 2 * s])
        (pointingBodyAngularAccel (sampleLos t) ![0, 1, 2 * t] ![0, 0, 2]
          (sampleRef t) ![-1, 0, 2 * t] ![0, 0, 2]) t) ∧
    pointingOmegaZ (sampleLos 1) ![0, 1, 2] (sampleRef 1) ![-1, 0, 2] ≠ 0 ∧
    pointingAlphaZ (sampleLos 1) ![0, 1, 2] ![0, 0, 2] (sampleRef 1) ![-1, 0, 2] ![0, 0, 2] ≠
      0 := by
  refine ⟨fun t ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact pointingFrame_mem_specialOrthogonalGroup (sampleLos_ne_zero t)
      (pointingZ_sampleLos_cross_sampleRef_ne_zero t)
  · exact hasDerivAt_pointingFrame (hasDerivAt_sampleLos t) (hasDerivAt_sampleRef t)
      (sampleLos_ne_zero t) (pointingZ_sampleLos_cross_sampleRef_ne_zero t)
  · exact hasDerivAt_pointingSpatialAngularVel (hasDerivAt_sampleLos t)
      (hasDerivAt_sampleLosDeriv t) (hasDerivAt_sampleRef t) (hasDerivAt_sampleRefDeriv t)
      (sampleLos_ne_zero t) (pointingZ_sampleLos_cross_sampleRef_ne_zero t)
  · exact hasDerivAt_pointingBodyAngularVel (hasDerivAt_sampleLos t)
      (hasDerivAt_sampleLosDeriv t) (hasDerivAt_sampleRef t) (hasDerivAt_sampleRefDeriv t)
      (sampleLos_ne_zero t) (pointingZ_sampleLos_cross_sampleRef_ne_zero t)
  · rw [sampleOmegaZ_one_eq]; positivity
  · rw [sampleAlphaZ_one_eq]; exact neg_ne_zero.mpr (by positivity)

end TimeVaryingWitness

end PaperLib.Dynamics
