module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order HJB Expansion and Backward Value Equations for DDP

This module develops the continuous-time differential dynamic programming (DDP) backward sweep
with terminal equality constraints and Lagrange multipliers $\nu \in \mathbb{R}^d$ under
standard Lean axioms:

1. **Second-order Hamilton--Jacobi--Bellman (HJB) state-action expansion (`Q`-matrices)**:
   `PaperLib.Optimization.ddpQx`, `PaperLib.Optimization.ddpQu`,
   `PaperLib.Optimization.ddpQxx`, `PaperLib.Optimization.ddpQxu`,
   `PaperLib.Optimization.ddpQvx`, `PaperLib.Optimization.ddpQuu`, and
   `PaperLib.Optimization.ddpQvu`, together with pointwise `*_apply` evaluation lemmas, symmetry
   preservation `PaperLib.Optimization.isSymm_ddpQxx`, and the one-dimensional specialization
   `PaperLib.Optimization.ddpQxx_fin1`.
2. **Feedback, feedforward, and multiplier gains**:
   `PaperLib.Optimization.ddpBetaU`, `PaperLib.Optimization.ddpBetaX`, and
   `PaperLib.Optimization.ddpBetaV`, together with `*_apply` evaluation lemmas,
   left-multiplication cancellation identities under `Quu.PosDef`
   (`PaperLib.Optimization.mulVec_ddpBetaU`, `PaperLib.Optimization.mul_ddpBetaX`,
   `PaperLib.Optimization.mul_ddpBetaV`), and transpose identities.
3. **Quadratic HJB model and exact backward Riccati/value equations**:
   `PaperLib.Optimization.ddpQuadModel` and the six backward ODE right-hand sides
   `PaperLib.Optimization.ddpNegDotV`, `PaperLib.Optimization.ddpNegDotVx`,
   `PaperLib.Optimization.ddpNegDotVv`, `PaperLib.Optimization.ddpNegDotVxx`,
   `PaperLib.Optimization.ddpNegDotVxv`, and `PaperLib.Optimization.ddpNegDotVvv`, the exact
   affine-feedback substitution identity `PaperLib.Optimization.ddpQuadModel_subst_eq` for
   arbitrary gains `(bu, bx, bv)`, global minimization
   `PaperLib.Optimization.ddpQuadModel_optimal_le` (and strict optimality
   `PaperLib.Optimization.ddpQuadModel_optimal_lt`) under `Quu.PosDef`, and the simplified
   Riccati Schur-complement forms `PaperLib.Optimization.ddpNegDotV_optimal`,
   `PaperLib.Optimization.ddpNegDotVx_optimal`, `PaperLib.Optimization.ddpNegDotVv_optimal`,
   `PaperLib.Optimization.ddpNegDotVxx_optimal`, `PaperLib.Optimization.ddpNegDotVxv_optimal`,
   and `PaperLib.Optimization.ddpNegDotVvv_optimal`.
4. **Newton multiplier step and 1D LQ exactness / counterexample**:
   `PaperLib.Optimization.ddpQuadNu`, `PaperLib.Optimization.ddpDeltaNu`,
   `PaperLib.Optimization.isMax_quadNu_ddpDeltaNu`, exact backward-sweep verification
   `PaperLib.Optimization.ddp_lq1D_backwardSweep_exact`, one-step convergence
   `PaperLib.Optimization.ddp_lq1D_oneStep_convergence` for 1D linear-quadratic
   terminal-constrained optimal control, and the counterexample
   `PaperLib.Optimization.exists_counterexample_ddpNegDotVxv_feedforward` showing that
   replacing `bxᵀ * Qvuᵀ + bxᵀ * Quu * bv` by `buᵀ * Quu * bv` fails on a genuine 1D LQ
   terminal-constrained problem.

## Main definitions

- `PaperLib.Optimization.ddpQx`, `PaperLib.Optimization.ddpQu`,
  `PaperLib.Optimization.ddpQxx`, `PaperLib.Optimization.ddpQxu`,
  `PaperLib.Optimization.ddpQvx`, `PaperLib.Optimization.ddpQuu`,
  `PaperLib.Optimization.ddpQvu`.
- `PaperLib.Optimization.ddpBetaU`, `PaperLib.Optimization.ddpBetaX`,
  `PaperLib.Optimization.ddpBetaV`.
- `PaperLib.Optimization.ddpQuadModel`, `PaperLib.Optimization.ddpNegDotV`,
  `PaperLib.Optimization.ddpNegDotVx`, `PaperLib.Optimization.ddpNegDotVv`,
  `PaperLib.Optimization.ddpNegDotVxx`, `PaperLib.Optimization.ddpNegDotVxv`,
  `PaperLib.Optimization.ddpNegDotVvv`.
- `PaperLib.Optimization.ddpQuadNu`, `PaperLib.Optimization.ddpDeltaNu`,
  `PaperLib.Optimization.lq1DVec`, `PaperLib.Optimization.lq1DMat`,
  `PaperLib.Optimization.lq1DBackwardV`, `PaperLib.Optimization.lq1DBackwardVx`,
  `PaperLib.Optimization.lq1DBackwardVv`, `PaperLib.Optimization.lq1DBackwardVxx`,
  `PaperLib.Optimization.lq1DBackwardVxv`, `PaperLib.Optimization.lq1DBackwardVvv`.

## Main results

- `PaperLib.Optimization.ddpQx_apply`, `PaperLib.Optimization.ddpQu_apply`,
  `PaperLib.Optimization.ddpQxx_apply`, `PaperLib.Optimization.ddpQxu_apply`,
  `PaperLib.Optimization.ddpQvx_apply`, `PaperLib.Optimization.ddpQuu_apply`,
  `PaperLib.Optimization.ddpQvu_apply`, `PaperLib.Optimization.ddpQxx_fin1`,
  `PaperLib.Optimization.isSymm_ddpQxx`.
- `PaperLib.Optimization.ddpBetaU_apply`, `PaperLib.Optimization.ddpBetaX_apply`,
  `PaperLib.Optimization.ddpBetaV_apply`, `PaperLib.Optimization.mulVec_ddpBetaU`,
  `PaperLib.Optimization.mul_ddpBetaX`, `PaperLib.Optimization.mul_ddpBetaV`,
  `PaperLib.Optimization.transpose_ddpBetaX_mul`,
  `PaperLib.Optimization.transpose_ddpBetaV_mul`.
- `PaperLib.Optimization.ddpNegDotVx_apply`, `PaperLib.Optimization.ddpNegDotVv_apply`,
  `PaperLib.Optimization.ddpNegDotVxx_apply`, `PaperLib.Optimization.ddpNegDotVxv_apply`,
  `PaperLib.Optimization.ddpNegDotVvv_apply`, `PaperLib.Optimization.isSymm_ddpNegDotVxx`,
  `PaperLib.Optimization.isSymm_ddpNegDotVvv`, `PaperLib.Optimization.ddpQuadModel_subst_eq`,
  `PaperLib.Optimization.ddpQuadModel_eq_optimal_add`,
  `PaperLib.Optimization.ddpQuadModel_optimal_le`,
  `PaperLib.Optimization.ddpQuadModel_optimal_lt`, `PaperLib.Optimization.ddpNegDotV_optimal`,
  `PaperLib.Optimization.ddpNegDotVx_optimal`, `PaperLib.Optimization.ddpNegDotVv_optimal`,
  `PaperLib.Optimization.ddpNegDotVxx_optimal`, `PaperLib.Optimization.ddpNegDotVxv_optimal`,
  `PaperLib.Optimization.ddpNegDotVvv_optimal`,
  `PaperLib.Optimization.ddpNegDotV_optimal_schur`,
  `PaperLib.Optimization.ddpNegDotVx_optimal_schur`,
  `PaperLib.Optimization.ddpNegDotVv_optimal_schur`,
  `PaperLib.Optimization.ddpNegDotVxx_optimal_schur`,
  `PaperLib.Optimization.ddpNegDotVxv_optimal_schur`,
  `PaperLib.Optimization.ddpNegDotVvv_optimal_schur`,
  `PaperLib.Optimization.ddpQuadModel_optimal_eq`.
- `PaperLib.Optimization.ddpDeltaNu_apply`, `PaperLib.Optimization.mulVec_ddpDeltaNu`,
  `PaperLib.Optimization.ddpQuadNu_eq_max_sub`,
  `PaperLib.Optimization.isMax_quadNu_ddpDeltaNu`,
  `PaperLib.Optimization.ddpQuadNu_lt_ddpDeltaNu`, `PaperLib.Optimization.lq1DVec_apply`,
  `PaperLib.Optimization.lq1DMat_apply`, `PaperLib.Optimization.posDef_lq1DMat_iff`,
  `PaperLib.Optimization.lq1DBackwardVx_apply`, `PaperLib.Optimization.lq1DBackwardVv_apply`,
  `PaperLib.Optimization.lq1DBackwardVxx_apply`,
  `PaperLib.Optimization.lq1DBackwardVxv_apply`,
  `PaperLib.Optimization.lq1DBackwardVvv_apply`,
  `PaperLib.Optimization.ddp_lq1D_backwardSweep_exact`,
  `PaperLib.Optimization.ddp_lq1D_oneStep_convergence`,
  `PaperLib.Optimization.exists_counterexample_ddpNegDotVxv_feedforward`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, doi:10.1007/978-0-8176-4755-1.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- D. M. Murray and S. J. Yakowitz, *Constrained differential dynamic programming and its
  application to multireservoir control*, Water Resources Research, 1979,
  doi:10.1029/wr015i005p01017.
- R. Glowinski and P. Le Tallec, *Augmented Lagrangian and Operator-Splitting Methods in
  Nonlinear Mechanics*, SIAM, 1989, doi:10.1137/1.9781611970838.
-/
public section

open Matrix

namespace PaperLib.Optimization

/-! ### 1. Second-order HJB state-action expansion (`Q`-matrices) -/

section QExpansion

/-- First-order state derivative $Q_x = L_x + f_x^\top V_x$ of the continuous-time DDP
state-action expansion. -/
def ddpQx {n : Type*} [Fintype n] (Lx : n → ℝ) (fx : Matrix n n ℝ) (Vx : n → ℝ) : n → ℝ :=
  Lx + fxᵀ *ᵥ Vx

/-- Coordinatewise evaluation of `PaperLib.Optimization.ddpQx`. -/
lemma ddpQx_apply {n : Type*} [Fintype n] (Lx : n → ℝ) (fx : Matrix n n ℝ) (Vx : n → ℝ)
    (i : n) : ddpQx Lx fx Vx i = Lx i + (fxᵀ *ᵥ Vx) i := by
  unfold ddpQx; rfl

/-- First-order control derivative $Q_u = L_u + f_u^\top V_x$ of the continuous-time DDP
state-action expansion. -/
def ddpQu {n m : Type*} [Fintype n] (Lu : m → ℝ) (fu : Matrix n m ℝ) (Vx : n → ℝ) : m → ℝ :=
  Lu + fuᵀ *ᵥ Vx

/-- Coordinatewise evaluation of `PaperLib.Optimization.ddpQu`. -/
lemma ddpQu_apply {n m : Type*} [Fintype n] (Lu : m → ℝ) (fu : Matrix n m ℝ) (Vx : n → ℝ)
    (j : m) : ddpQu Lu fu Vx j = Lu j + (fuᵀ *ᵥ Vx) j := by
  unfold ddpQu; rfl

/-- Second-order state Hessian $Q_{xx} = L_{xx} + V_{xx} f_x + f_x^\top V_{xx}$ of the
continuous-time DDP state-action expansion along linearized dynamics. -/
def ddpQxx {n : Type*} [Fintype n] (Lxx Vxx fx : Matrix n n ℝ) : Matrix n n ℝ :=
  Lxx + Vxx * fx + fxᵀ * Vxx

/-- Entrywise evaluation of `PaperLib.Optimization.ddpQxx`. -/
lemma ddpQxx_apply {n : Type*} [Fintype n] (Lxx Vxx fx : Matrix n n ℝ) (i j : n) :
    ddpQxx Lxx Vxx fx i j = Lxx i j + (Vxx * fx) i j + (fxᵀ * Vxx) i j := by
  unfold ddpQxx; rfl

/-- Mixed state-control Hessian $Q_{xu} = L_{xu} + V_{xx} f_u$ of the continuous-time DDP
state-action expansion along linearized dynamics. -/
def ddpQxu {n m : Type*} [Fintype n] (Lxu : Matrix n m ℝ) (Vxx : Matrix n n ℝ)
    (fu : Matrix n m ℝ) : Matrix n m ℝ :=
  Lxu + Vxx * fu

/-- Entrywise evaluation of `PaperLib.Optimization.ddpQxu`. -/
lemma ddpQxu_apply {n m : Type*} [Fintype n] (Lxu : Matrix n m ℝ) (Vxx : Matrix n n ℝ)
    (fu : Matrix n m ℝ) (i : n) (j : m) :
    ddpQxu Lxu Vxx fu i j = Lxu i j + (Vxx * fu) i j := by
  unfold ddpQxu; rfl

/-- Mixed multiplier-state sensitivity $Q_{\nu x} = V_{x\nu}^\top f_x$ of the continuous-time
DDP state-action expansion. -/
def ddpQvx {n d : Type*} [Fintype n] (Vxv : Matrix n d ℝ) (fx : Matrix n n ℝ) :
    Matrix d n ℝ :=
  Vxvᵀ * fx

/-- Entrywise evaluation of `PaperLib.Optimization.ddpQvx`. -/
lemma ddpQvx_apply {n d : Type*} [Fintype n] (Vxv : Matrix n d ℝ) (fx : Matrix n n ℝ)
    (k : d) (j : n) : ddpQvx Vxv fx k j = (Vxvᵀ * fx) k j := by
  unfold ddpQvx; rfl

/-- Control Hessian $Q_{uu} = L_{uu}$ of the continuous-time DDP state-action expansion along
linearized dynamics. -/
def ddpQuu {m : Type*} (Luu : Matrix m m ℝ) : Matrix m m ℝ := Luu

/-- Entrywise evaluation of `PaperLib.Optimization.ddpQuu`. -/
lemma ddpQuu_apply {m : Type*} (Luu : Matrix m m ℝ) (i j : m) :
    ddpQuu Luu i j = Luu i j := by
  unfold ddpQuu; rfl

/-- Mixed multiplier-control sensitivity $Q_{\nu u} = V_{x\nu}^\top f_u$ of the continuous-time
DDP state-action expansion. -/
def ddpQvu {n m d : Type*} [Fintype n] (Vxv : Matrix n d ℝ) (fu : Matrix n m ℝ) :
    Matrix d m ℝ :=
  Vxvᵀ * fu

/-- Entrywise evaluation of `PaperLib.Optimization.ddpQvu`. -/
lemma ddpQvu_apply {n m d : Type*} [Fintype n] (Vxv : Matrix n d ℝ) (fu : Matrix n m ℝ)
    (k : d) (j : m) : ddpQvu Vxv fu k j = (Vxvᵀ * fu) k j := by
  unfold ddpQvu; rfl

/-- In one state dimension (`Fin 1`), $V_{xx} f_x + f_x^\top V_{xx} = 2 V_{xx} f_x$, so
`PaperLib.Optimization.ddpQxx Lxx Vxx fx` reduces to $L_{xx} + 2 V_{xx} f_x$. -/
theorem ddpQxx_fin1 (Lxx Vxx fx : Matrix (Fin 1) (Fin 1) ℝ) :
    Vxx * fx + fxᵀ * Vxx = (2 : ℝ) • (Vxx * fx) ∧
      ddpQxx Lxx Vxx fx = Lxx + (2 : ℝ) • (Vxx * fx) := by
  have hmul : Vxx * fx + fxᵀ * Vxx = (2 : ℝ) • (Vxx * fx) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
  exact ⟨hmul, by unfold ddpQxx; rw [add_assoc, hmul]⟩

/-- Symmetry of `PaperLib.Optimization.ddpQxx Lxx Vxx fx` whenever $L_{xx}$ and $V_{xx}$ are
symmetric. -/
theorem isSymm_ddpQxx {n : Type*} [Fintype n] {Lxx Vxx fx : Matrix n n ℝ}
    (hLxx : Lxx.IsSymm) (hVxx : Vxx.IsSymm) : (ddpQxx Lxx Vxx fx).IsSymm := by
  rw [Matrix.IsSymm]
  unfold ddpQxx
  rw [transpose_add, transpose_add, hLxx.eq,
    transpose_mul, hVxx.eq, transpose_mul, transpose_transpose, hVxx.eq, add_assoc,
    add_comm (fxᵀ * Vxx), ← add_assoc]

end QExpansion

/-! ### 2. Feedback, feedforward, and multiplier gains -/

section Gains

/-- Feedforward control gain $\beta_u = -Q_{uu}^{-1} Q_u$ in continuous-time DDP. -/
noncomputable def ddpBetaU {m : Type*} [Fintype m] [DecidableEq m]
    (Quu : Matrix m m ℝ) (Qu : m → ℝ) : m → ℝ := -(Quu⁻¹ *ᵥ Qu)

/-- Coordinatewise evaluation of `PaperLib.Optimization.ddpBetaU`. -/
lemma ddpBetaU_apply {m : Type*} [Fintype m] [DecidableEq m]
    (Quu : Matrix m m ℝ) (Qu : m → ℝ) (i : m) :
    ddpBetaU Quu Qu i = -(Quu⁻¹ *ᵥ Qu) i := by
  unfold ddpBetaU; rfl

/-- State feedback gain $\beta_x = -Q_{uu}^{-1} Q_{xu}^\top$ in continuous-time DDP. -/
noncomputable def ddpBetaX {n m : Type*} [Fintype m] [DecidableEq m]
    (Quu : Matrix m m ℝ) (Qxu : Matrix n m ℝ) : Matrix m n ℝ := -(Quu⁻¹ * Qxuᵀ)

/-- Entrywise evaluation of `PaperLib.Optimization.ddpBetaX`. -/
lemma ddpBetaX_apply {n m : Type*} [Fintype m] [DecidableEq m]
    (Quu : Matrix m m ℝ) (Qxu : Matrix n m ℝ) (i : m) (j : n) :
    ddpBetaX Quu Qxu i j = -(Quu⁻¹ * Qxuᵀ) i j := by
  unfold ddpBetaX; rfl

/-- Multiplier sensitivity gain $\beta_\nu = -Q_{uu}^{-1} Q_{\nu u}^\top$ in continuous-time
DDP. -/
noncomputable def ddpBetaV {m d : Type*} [Fintype m] [DecidableEq m]
    (Quu : Matrix m m ℝ) (Qvu : Matrix d m ℝ) : Matrix m d ℝ := -(Quu⁻¹ * Qvuᵀ)

/-- Entrywise evaluation of `PaperLib.Optimization.ddpBetaV`. -/
lemma ddpBetaV_apply {m d : Type*} [Fintype m] [DecidableEq m]
    (Quu : Matrix m m ℝ) (Qvu : Matrix d m ℝ) (i : m) (k : d) :
    ddpBetaV Quu Qvu i k = -(Quu⁻¹ * Qvuᵀ) i k := by
  unfold ddpBetaV; rfl

/-- Left multiplication of `PaperLib.Optimization.ddpBetaU Quu Qu` by positive definite
$Q_{uu}$ yields $-Q_u$. -/
@[simp]
theorem mulVec_ddpBetaU {m : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qu : m → ℝ) :
    Quu *ᵥ ddpBetaU Quu Qu = -Qu := by
  have hdet : IsUnit Quu.det := Quu.isUnit_iff_isUnit_det.mp hQuu.isUnit
  unfold ddpBetaU
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv Quu hdet, one_mulVec]

/-- Left multiplication of `PaperLib.Optimization.ddpBetaX Quu Qxu` by positive definite
$Q_{uu}$ yields $-Q_{xu}^\top$. -/
@[simp]
theorem mul_ddpBetaX {n m : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qxu : Matrix n m ℝ) :
    Quu * ddpBetaX Quu Qxu = -Qxuᵀ := by
  have hdet : IsUnit Quu.det := Quu.isUnit_iff_isUnit_det.mp hQuu.isUnit
  unfold ddpBetaX
  rw [Matrix.mul_neg, mul_nonsing_inv_cancel_left Quu Qxuᵀ hdet]

/-- Left multiplication of `PaperLib.Optimization.ddpBetaV Quu Qvu` by positive definite
$Q_{uu}$ yields $-Q_{\nu u}^\top$. -/
@[simp]
theorem mul_ddpBetaV {m d : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qvu : Matrix d m ℝ) :
    Quu * ddpBetaV Quu Qvu = -Qvuᵀ := by
  have hdet : IsUnit Quu.det := Quu.isUnit_iff_isUnit_det.mp hQuu.isUnit
  unfold ddpBetaV
  rw [Matrix.mul_neg, mul_nonsing_inv_cancel_left Quu Qvuᵀ hdet]

/-- Right multiplication of `(PaperLib.Optimization.ddpBetaX Quu Qxu)ᵀ` by positive definite
$Q_{uu}$ yields $-Q_{xu}$. -/
@[simp]
theorem transpose_ddpBetaX_mul {n m : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qxu : Matrix n m ℝ) :
    (ddpBetaX Quu Qxu)ᵀ * Quu = -Qxu := by
  have hsymm : Quuᵀ = Quu := isHermitian_iff_isSymm.mp hQuu.isHermitian
  calc
    (ddpBetaX Quu Qxu)ᵀ * Quu = (Quuᵀ * ddpBetaX Quu Qxu)ᵀ := by
      rw [transpose_mul, transpose_transpose]
    _ = (Quu * ddpBetaX Quu Qxu)ᵀ := by rw [hsymm]
    _ = -Qxu := by rw [mul_ddpBetaX hQuu Qxu, transpose_neg, transpose_transpose]

/-- Right multiplication of `(PaperLib.Optimization.ddpBetaV Quu Qvu)ᵀ` by positive definite
$Q_{uu}$ yields $-Q_{\nu u}$. -/
@[simp]
theorem transpose_ddpBetaV_mul {m d : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qvu : Matrix d m ℝ) :
    (ddpBetaV Quu Qvu)ᵀ * Quu = -Qvu := by
  have hsymm : Quuᵀ = Quu := isHermitian_iff_isSymm.mp hQuu.isHermitian
  calc
    (ddpBetaV Quu Qvu)ᵀ * Quu = (Quuᵀ * ddpBetaV Quu Qvu)ᵀ := by
      rw [transpose_mul, transpose_transpose]
    _ = (Quu * ddpBetaV Quu Qvu)ᵀ := by rw [hsymm]
    _ = -Qvu := by rw [mul_ddpBetaV hQuu Qvu, transpose_neg, transpose_transpose]

end Gains

/-! ### 3. Quadratic HJB model and exact backward Riccati/value equations -/

section BackwardValueEquations

private lemma dotProduct_mulVec_comm_transpose {p q : Type*} [Fintype p] [Fintype q]
    (x : p → ℝ) (M : Matrix p q ℝ) (y : q → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose M x]

private lemma dotProduct_mulVec_symm {p : Type*} [Fintype p]
    {S : Matrix p p ℝ} (hS : S.IsSymm) (u v : p → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_mulVec_comm_transpose u S v, hS.eq, dotProduct_comm]

private lemma dotProduct_mulVec_eq_half_symm {p : Type*} [Fintype p]
    (M : Matrix p p ℝ) (x : p → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = (1 / 2 : ℝ) * (x ⬝ᵥ ((M + Mᵀ) *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, dotProduct_mulVec_comm_transpose x Mᵀ x,
    transpose_transpose, dotProduct_comm (M *ᵥ x) x]
  ring

/-- Second-order Taylor expansion of the HJB state-action Hamiltonian in variations
$(\delta x, \delta u, \delta\nu)$ around a nominal trajectory. -/
@[expose]
noncomputable def ddpQuadModel {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    (Lbar : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (Qvx : Matrix d n ℝ)
    (Qvu : Matrix d m ℝ) (dx : n → ℝ) (du : m → ℝ) (dv : d → ℝ) : ℝ :=
  Lbar + Qx ⬝ᵥ dx + Qu ⬝ᵥ du + (1 / 2 : ℝ) * (dx ⬝ᵥ (Qxx *ᵥ dx)) +
    dx ⬝ᵥ (Qxu *ᵥ du) + (1 / 2 : ℝ) * (du ⬝ᵥ (Quu *ᵥ du)) +
    dv ⬝ᵥ (Qvx *ᵥ dx) + dv ⬝ᵥ (Qvu *ᵥ du)

/-- Backward ODE right-hand side $-\dot{\bar V}$ for the nominal value function under affine
control policy $\delta u = b_u + b_x \delta x + b_\nu \delta\nu$. -/
@[expose]
noncomputable def ddpNegDotV {m : Type*} [Fintype m]
    (Lbar : ℝ) (Qu : m → ℝ) (Quu : Matrix m m ℝ) (bu : m → ℝ) : ℝ :=
  Lbar + Qu ⬝ᵥ bu + (1 / 2 : ℝ) * (bu ⬝ᵥ (Quu *ᵥ bu))

/-- Backward ODE right-hand side $-\dot{\bar V}_x$ for the value-function state gradient under
affine control policy $\delta u = b_u + b_x \delta x + b_\nu \delta\nu$. -/
def ddpNegDotVx {n m : Type*} [Fintype m]
    (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (bu : m → ℝ) (bx : Matrix m n ℝ) : n → ℝ :=
  Qx + bxᵀ *ᵥ Qu + Qxu *ᵥ bu + bxᵀ *ᵥ (Quu *ᵥ bu)

/-- Coordinatewise evaluation of `PaperLib.Optimization.ddpNegDotVx`. -/
lemma ddpNegDotVx_apply {n m : Type*} [Fintype m]
    (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (bu : m → ℝ) (bx : Matrix m n ℝ) (i : n) :
    ddpNegDotVx Qx Qu Qxu Quu bu bx i =
      Qx i + (bxᵀ *ᵥ Qu) i + (Qxu *ᵥ bu) i + (bxᵀ *ᵥ (Quu *ᵥ bu)) i := by
  unfold ddpNegDotVx; rfl

/-- Backward ODE right-hand side $-\dot{\bar V}_\nu$ for the value-function multiplier gradient
under affine control policy $\delta u = b_u + b_x \delta x + b_\nu \delta\nu$. -/
def ddpNegDotVv {m d : Type*} [Fintype m]
    (Qu : m → ℝ) (Quu : Matrix m m ℝ) (Qvu : Matrix d m ℝ)
    (bu : m → ℝ) (bv : Matrix m d ℝ) : d → ℝ :=
  bvᵀ *ᵥ Qu + bvᵀ *ᵥ (Quu *ᵥ bu) + Qvu *ᵥ bu

/-- Coordinatewise evaluation of `PaperLib.Optimization.ddpNegDotVv`. -/
lemma ddpNegDotVv_apply {m d : Type*} [Fintype m]
    (Qu : m → ℝ) (Quu : Matrix m m ℝ) (Qvu : Matrix d m ℝ)
    (bu : m → ℝ) (bv : Matrix m d ℝ) (k : d) :
    ddpNegDotVv Qu Quu Qvu bu bv k =
      (bvᵀ *ᵥ Qu) k + (bvᵀ *ᵥ (Quu *ᵥ bu)) k + (Qvu *ᵥ bu) k := by
  unfold ddpNegDotVv; rfl

/-- Backward Riccati ODE right-hand side $-\dot{\bar V}_{xx}$ for the state Hessian under
affine control policy $\delta u = b_u + b_x \delta x + b_\nu \delta\nu$. -/
def ddpNegDotVxx {n m : Type*} [Fintype m]
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (bx : Matrix m n ℝ) : Matrix n n ℝ :=
  Qxx + Qxu * bx + bxᵀ * Qxuᵀ + bxᵀ * Quu * bx

/-- Entrywise evaluation of `PaperLib.Optimization.ddpNegDotVxx`. -/
lemma ddpNegDotVxx_apply {n m : Type*} [Fintype m]
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (bx : Matrix m n ℝ) (i j : n) :
    ddpNegDotVxx Qxx Qxu Quu bx i j =
      Qxx i j + (Qxu * bx) i j + (bxᵀ * Qxuᵀ) i j + (bxᵀ * Quu * bx) i j := by
  unfold ddpNegDotVxx; rfl

/-- Backward ODE right-hand side $-\dot{\bar V}_{x\nu}$ for the mixed state-multiplier Hessian
under affine control policy $\delta u = b_u + b_x \delta x + b_\nu \delta\nu$. -/
def ddpNegDotVxv {n m d : Type*} [Fintype m]
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (Qvx : Matrix d n ℝ)
    (Qvu : Matrix d m ℝ) (bx : Matrix m n ℝ) (bv : Matrix m d ℝ) : Matrix n d ℝ :=
  Qvxᵀ + Qxu * bv + bxᵀ * Qvuᵀ + bxᵀ * Quu * bv

/-- Entrywise evaluation of `PaperLib.Optimization.ddpNegDotVxv`. -/
lemma ddpNegDotVxv_apply {n m d : Type*} [Fintype m]
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (Qvx : Matrix d n ℝ)
    (Qvu : Matrix d m ℝ) (bx : Matrix m n ℝ) (bv : Matrix m d ℝ) (i : n) (k : d) :
    ddpNegDotVxv Qxu Quu Qvx Qvu bx bv i k =
      Qvxᵀ i k + (Qxu * bv) i k + (bxᵀ * Qvuᵀ) i k + (bxᵀ * Quu * bv) i k := by
  unfold ddpNegDotVxv; rfl

/-- Backward ODE right-hand side $-\dot{\bar V}_{\nu\nu}$ for the multiplier Hessian under
affine control policy $\delta u = b_u + b_x \delta x + b_\nu \delta\nu$. -/
def ddpNegDotVvv {m d : Type*} [Fintype m]
    (Quu : Matrix m m ℝ) (Qvu : Matrix d m ℝ) (bv : Matrix m d ℝ) : Matrix d d ℝ :=
  Qvu * bv + bvᵀ * Qvuᵀ + bvᵀ * Quu * bv

/-- Entrywise evaluation of `PaperLib.Optimization.ddpNegDotVvv`. -/
lemma ddpNegDotVvv_apply {m d : Type*} [Fintype m]
    (Quu : Matrix m m ℝ) (Qvu : Matrix d m ℝ) (bv : Matrix m d ℝ) (k l : d) :
    ddpNegDotVvv Quu Qvu bv k l =
      (Qvu * bv) k l + (bvᵀ * Qvuᵀ) k l + (bvᵀ * Quu * bv) k l := by
  unfold ddpNegDotVvv; rfl

/-- Symmetry of `PaperLib.Optimization.ddpNegDotVxx Qxx Qxu Quu bx` whenever $Q_{xx}$ and
$Q_{uu}$ are symmetric. -/
theorem isSymm_ddpNegDotVxx {n m : Type*} [Fintype m]
    {Qxx : Matrix n n ℝ} (hQxx : Qxx.IsSymm)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.IsSymm) (bx : Matrix m n ℝ) :
    (ddpNegDotVxx Qxx Qxu Quu bx).IsSymm := by
  rw [Matrix.IsSymm]
  unfold ddpNegDotVxx
  simp only [transpose_add, transpose_mul, transpose_transpose, hQxx.eq, hQuu.eq,
    Matrix.mul_assoc]
  abel

/-- Symmetry of `PaperLib.Optimization.ddpNegDotVvv Quu Qvu bv` whenever $Q_{uu}$ is
symmetric. -/
theorem isSymm_ddpNegDotVvv {m d : Type*} [Fintype m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.IsSymm) (Qvu : Matrix d m ℝ) (bv : Matrix m d ℝ) :
    (ddpNegDotVvv Quu Qvu bv).IsSymm := by
  rw [Matrix.IsSymm]
  unfold ddpNegDotVvv
  simp only [transpose_add, transpose_mul, transpose_transpose, hQuu.eq, Matrix.mul_assoc]
  abel

/-- Exact quadratic expansion identity obtained by substituting an arbitrary affine control law
$\delta u = b_u + b_x \delta x + b_\nu \delta\nu$ into `PaperLib.Optimization.ddpQuadModel`. -/
theorem ddpQuadModel_subst_eq {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    (Lbar : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.IsSymm)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ)
    (bu : m → ℝ) (bx : Matrix m n ℝ) (bv : Matrix m d ℝ)
    (dx : n → ℝ) (dv : d → ℝ) :
    ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx
        (bu + bx *ᵥ dx + bv *ᵥ dv) dv =
      ddpNegDotV Lbar Qu Quu bu +
      ddpNegDotVx Qx Qu Qxu Quu bu bx ⬝ᵥ dx +
      ddpNegDotVv Qu Quu Qvu bu bv ⬝ᵥ dv +
      (1 / 2 : ℝ) * (dx ⬝ᵥ (ddpNegDotVxx Qxx Qxu Quu bx *ᵥ dx)) +
      dx ⬝ᵥ (ddpNegDotVxv Qxu Quu Qvx Qvu bx bv *ᵥ dv) +
      (1 / 2 : ℝ) * (dv ⬝ᵥ (ddpNegDotVvv Quu Qvu bv *ᵥ dv)) := by
  unfold ddpQuadModel ddpNegDotV ddpNegDotVx ddpNegDotVv ddpNegDotVxx ddpNegDotVxv ddpNegDotVvv
  have hQu_lin :
      Qu ⬝ᵥ (bu + bx *ᵥ dx + bv *ᵥ dv) =
        Qu ⬝ᵥ bu + (bxᵀ *ᵥ Qu) ⬝ᵥ dx + (bvᵀ *ᵥ Qu) ⬝ᵥ dv := by
    rw [dotProduct_add, dotProduct_add, dotProduct_mulVec_comm_transpose Qu bx dx,
      dotProduct_mulVec_comm_transpose Qu bv dv]
  have hQxu_lin :
      dx ⬝ᵥ (Qxu *ᵥ (bu + bx *ᵥ dx + bv *ᵥ dv)) =
        (Qxu *ᵥ bu) ⬝ᵥ dx +
          (1 / 2 : ℝ) * (dx ⬝ᵥ ((Qxu * bx + bxᵀ * Qxuᵀ) *ᵥ dx)) +
          dx ⬝ᵥ ((Qxu * bv) *ᵥ dv) := by
    rw [mulVec_add, mulVec_add, dotProduct_add, dotProduct_add,
      dotProduct_comm dx (Qxu *ᵥ bu), mulVec_mulVec, mulVec_mulVec,
      dotProduct_mulVec_eq_half_symm (Qxu * bx) dx, transpose_mul]
  have hQuu_quad :
      (bu + bx *ᵥ dx + bv *ᵥ dv) ⬝ᵥ (Quu *ᵥ (bu + bx *ᵥ dx + bv *ᵥ dv)) =
        bu ⬝ᵥ (Quu *ᵥ bu) +
          (2 : ℝ) * ((bxᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dx) +
          (2 : ℝ) * ((bvᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dv) +
          dx ⬝ᵥ ((bxᵀ * Quu * bx) *ᵥ dx) +
          (2 : ℝ) * (dx ⬝ᵥ ((bxᵀ * Quu * bv) *ᵥ dv)) +
          dv ⬝ᵥ ((bvᵀ * Quu * bv) *ᵥ dv) := by
    have h12 : (bx *ᵥ dx) ⬝ᵥ (Quu *ᵥ bu) = (bxᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dx := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_transpose (Quu *ᵥ bu) bx dx]
    have h13 : (bv *ᵥ dv) ⬝ᵥ (Quu *ᵥ bu) = (bvᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dv := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_transpose (Quu *ᵥ bu) bv dv]
    have h21 : bu ⬝ᵥ (Quu *ᵥ (bx *ᵥ dx)) = (bxᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dx := by
      rw [dotProduct_mulVec_symm hQuu bu (bx *ᵥ dx), h12]
    have h31 : bu ⬝ᵥ (Quu *ᵥ (bv *ᵥ dv)) = (bvᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dv := by
      rw [dotProduct_mulVec_symm hQuu bu (bv *ᵥ dv), h13]
    have h22 : (bx *ᵥ dx) ⬝ᵥ (Quu *ᵥ (bx *ᵥ dx)) = dx ⬝ᵥ ((bxᵀ * Quu * bx) *ᵥ dx) := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_transpose (Quu *ᵥ (bx *ᵥ dx)) bx dx,
        dotProduct_comm, mulVec_mulVec, mulVec_mulVec]
    have h23 : (bx *ᵥ dx) ⬝ᵥ (Quu *ᵥ (bv *ᵥ dv)) = dx ⬝ᵥ ((bxᵀ * Quu * bv) *ᵥ dv) := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_transpose (Quu *ᵥ (bv *ᵥ dv)) bx dx,
        dotProduct_comm, mulVec_mulVec, mulVec_mulVec]
    have h32 : (bv *ᵥ dv) ⬝ᵥ (Quu *ᵥ (bx *ᵥ dx)) = dx ⬝ᵥ ((bxᵀ * Quu * bv) *ᵥ dv) := by
      rw [dotProduct_mulVec_symm hQuu (bv *ᵥ dv) (bx *ᵥ dx), h23]
    have h33 : (bv *ᵥ dv) ⬝ᵥ (Quu *ᵥ (bv *ᵥ dv)) = dv ⬝ᵥ ((bvᵀ * Quu * bv) *ᵥ dv) := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_transpose (Quu *ᵥ (bv *ᵥ dv)) bv dv,
        dotProduct_comm, mulVec_mulVec, mulVec_mulVec]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [h12, h13, h21, h31, h22, h23, h32, h33]
    ring
  have hQvx_lin : dv ⬝ᵥ (Qvx *ᵥ dx) = dx ⬝ᵥ (Qvxᵀ *ᵥ dv) := by
    rw [dotProduct_mulVec_comm_transpose dv Qvx dx, dotProduct_comm]
  have hQvu_lin :
      dv ⬝ᵥ (Qvu *ᵥ (bu + bx *ᵥ dx + bv *ᵥ dv)) =
        (Qvu *ᵥ bu) ⬝ᵥ dv +
          dx ⬝ᵥ ((bxᵀ * Qvuᵀ) *ᵥ dv) +
          (1 / 2 : ℝ) * (dv ⬝ᵥ ((Qvu * bv + bvᵀ * Qvuᵀ) *ᵥ dv)) := by
    rw [mulVec_add, mulVec_add, dotProduct_add, dotProduct_add,
      dotProduct_comm dv (Qvu *ᵥ bu), mulVec_mulVec, mulVec_mulVec,
      dotProduct_mulVec_comm_transpose dv (Qvu * bx) dx, transpose_mul,
      dotProduct_comm _ dx, dotProduct_mulVec_eq_half_symm (Qvu * bv) dv, transpose_mul]
  have hVx_dot :
      (Qx + bxᵀ *ᵥ Qu + Qxu *ᵥ bu + bxᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dx =
        Qx ⬝ᵥ dx + (bxᵀ *ᵥ Qu) ⬝ᵥ dx + (Qxu *ᵥ bu) ⬝ᵥ dx + (bxᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dx := by
    simp only [add_dotProduct]
  have hVv_dot :
      (bvᵀ *ᵥ Qu + bvᵀ *ᵥ (Quu *ᵥ bu) + Qvu *ᵥ bu) ⬝ᵥ dv =
        (bvᵀ *ᵥ Qu) ⬝ᵥ dv + (bvᵀ *ᵥ (Quu *ᵥ bu)) ⬝ᵥ dv + (Qvu *ᵥ bu) ⬝ᵥ dv := by
    simp only [add_dotProduct]
  have hVxx_dot :
      dx ⬝ᵥ ((Qxx + Qxu * bx + bxᵀ * Qxuᵀ + bxᵀ * Quu * bx) *ᵥ dx) =
        dx ⬝ᵥ (Qxx *ᵥ dx) + dx ⬝ᵥ ((Qxu * bx + bxᵀ * Qxuᵀ) *ᵥ dx) +
          dx ⬝ᵥ ((bxᵀ * Quu * bx) *ᵥ dx) := by
    simp only [add_mulVec, dotProduct_add]
    ring
  have hVxv_dot :
      dx ⬝ᵥ ((Qvxᵀ + Qxu * bv + bxᵀ * Qvuᵀ + bxᵀ * Quu * bv) *ᵥ dv) =
        dx ⬝ᵥ (Qvxᵀ *ᵥ dv) + dx ⬝ᵥ ((Qxu * bv) *ᵥ dv) +
          dx ⬝ᵥ ((bxᵀ * Qvuᵀ) *ᵥ dv) + dx ⬝ᵥ ((bxᵀ * Quu * bv) *ᵥ dv) := by
    simp only [add_mulVec, dotProduct_add]
  have hVvv_dot :
      dv ⬝ᵥ ((Qvu * bv + bvᵀ * Qvuᵀ + bvᵀ * Quu * bv) *ᵥ dv) =
        dv ⬝ᵥ ((Qvu * bv + bvᵀ * Qvuᵀ) *ᵥ dv) + dv ⬝ᵥ ((bvᵀ * Quu * bv) *ᵥ dv) := by
    simp only [add_mulVec, dotProduct_add]
  rw [hQu_lin, hQxu_lin, hQuu_quad, hQvx_lin, hQvu_lin,
    hVx_dot, hVv_dot, hVxx_dot, hVxv_dot, hVvv_dot]
  ring

/-- Completion-of-squares identity for `PaperLib.Optimization.ddpQuadModel` around the optimal
control variation $\delta u^* = \beta_u + \beta_x \delta x + \beta_\nu \delta\nu$ when
$Q_{uu} \succ 0$. -/
theorem ddpQuadModel_eq_optimal_add {n m d : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype d]
    (Lbar : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ)
    (dx : n → ℝ) (du : m → ℝ) (dv : d → ℝ) :
    let duStar := ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv
    ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx du dv =
      ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx duStar dv +
      (1 / 2 : ℝ) * ((du - duStar) ⬝ᵥ (Quu *ᵥ (du - duStar))) := by
  intro duStar
  set e := du - duStar with he_def
  have hdu : du = duStar + e := by
    ext i
    simp [he_def]
  have hQuu_symm : Quu.IsSymm := isHermitian_iff_isSymm.mp hQuu.isHermitian
  have hstat : Qu + Qxuᵀ *ᵥ dx + Qvuᵀ *ᵥ dv + Quu *ᵥ duStar = 0 := by
    have hmul :
        Quu *ᵥ duStar = -Qu + (-(Qxuᵀ *ᵥ dx)) + (-(Qvuᵀ *ᵥ dv)) := by
      rw [mulVec_add, mulVec_add, mulVec_ddpBetaU hQuu Qu, mulVec_mulVec,
        mul_ddpBetaX hQuu Qxu, mulVec_mulVec, mul_ddpBetaV hQuu Qvu, neg_mulVec, neg_mulVec]
    rw [hmul]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    ring
  rw [hdu]
  unfold ddpQuadModel
  have hQu_e : Qu ⬝ᵥ (duStar + e) = Qu ⬝ᵥ duStar + Qu ⬝ᵥ e := dotProduct_add _ _ _
  have hQxu_e :
      dx ⬝ᵥ (Qxu *ᵥ (duStar + e)) =
        dx ⬝ᵥ (Qxu *ᵥ duStar) + (Qxuᵀ *ᵥ dx) ⬝ᵥ e := by
    rw [mulVec_add, dotProduct_add, dotProduct_mulVec_comm_transpose dx Qxu e]
  have hQvu_e :
      dv ⬝ᵥ (Qvu *ᵥ (duStar + e)) =
        dv ⬝ᵥ (Qvu *ᵥ duStar) + (Qvuᵀ *ᵥ dv) ⬝ᵥ e := by
    rw [mulVec_add, dotProduct_add, dotProduct_mulVec_comm_transpose dv Qvu e]
  have hQuu_e :
      (duStar + e) ⬝ᵥ (Quu *ᵥ (duStar + e)) =
        duStar ⬝ᵥ (Quu *ᵥ duStar) + (2 : ℝ) * ((Quu *ᵥ duStar) ⬝ᵥ e) +
          e ⬝ᵥ (Quu *ᵥ e) := by
    rw [mulVec_add, add_dotProduct duStar e, dotProduct_add duStar, dotProduct_add e,
      dotProduct_mulVec_symm hQuu_symm duStar e, dotProduct_comm e (Quu *ᵥ duStar)]
    ring
  have hlin_zero :
      Qu ⬝ᵥ e + (Qxuᵀ *ᵥ dx) ⬝ᵥ e + (Qvuᵀ *ᵥ dv) ⬝ᵥ e + (Quu *ᵥ duStar) ⬝ᵥ e = 0 := by
    rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, hstat, zero_dotProduct]
  rw [hQu_e, hQxu_e, hQvu_e, hQuu_e]
  linarith [hlin_zero]

/-- Global optimality of $\delta u^* = \beta_u + \beta_x \delta x + \beta_\nu \delta\nu$ for
minimizing `PaperLib.Optimization.ddpQuadModel` over $\delta u \in \mathbb{R}^m$ when
$Q_{uu} \succ 0$. -/
theorem ddpQuadModel_optimal_le {n m d : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype d]
    (Lbar : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ)
    (dx : n → ℝ) (du : m → ℝ) (dv : d → ℝ) :
    ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx
        (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv) dv ≤
      ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx du dv := by
  rw [ddpQuadModel_eq_optimal_add Lbar Qx Qu Qxx Qxu hQuu Qvx Qvu dx du dv]
  have hnonneg :
      0 ≤ (du - (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv)) ⬝ᵥ
        (Quu *ᵥ (du -
          (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv))) := by
    simpa using (hQuu.posSemidef.dotProduct_mulVec_nonneg
      (du - (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv)))
  linarith

/-- Strict global optimality of $\delta u^* = \beta_u + \beta_x \delta x + \beta_\nu \delta\nu$
for `PaperLib.Optimization.ddpQuadModel` whenever $\delta u \ne \delta u^*$ and
$Q_{uu} \succ 0$. -/
theorem ddpQuadModel_optimal_lt {n m d : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype d]
    (Lbar : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ)
    (dx : n → ℝ) {du : m → ℝ} (dv : d → ℝ)
    (hne : du ≠ ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv) :
    ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx
        (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv) dv <
      ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx du dv := by
  rw [ddpQuadModel_eq_optimal_add Lbar Qx Qu Qxx Qxu hQuu Qvx Qvu dx du dv]
  have hpos :
      0 < (du - (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv)) ⬝ᵥ
        (Quu *ᵥ (du -
          (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv))) :=
    by simpa using hQuu.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Simplification of `PaperLib.Optimization.ddpNegDotV` at the optimal gain $\beta_u$ when
$Q_{uu} \succ 0$. -/
theorem ddpNegDotV_optimal {m : Type*} [Fintype m] [DecidableEq m]
    (Lbar : ℝ) (Qu : m → ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpNegDotV Lbar Qu Quu (ddpBetaU Quu Qu) =
      Lbar + (1 / 2 : ℝ) * (Qu ⬝ᵥ ddpBetaU Quu Qu) := by
  unfold ddpNegDotV
  rw [mulVec_ddpBetaU hQuu Qu, dotProduct_neg, dotProduct_comm (ddpBetaU Quu Qu) Qu]
  ring

/-- Schur-complement form of `PaperLib.Optimization.ddpNegDotV` at the optimal gain $\beta_u$
when $Q_{uu} \succ 0$. -/
theorem ddpNegDotV_optimal_schur {m : Type*} [Fintype m] [DecidableEq m]
    (Lbar : ℝ) (Qu : m → ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpNegDotV Lbar Qu Quu (ddpBetaU Quu Qu) =
      Lbar - (1 / 2 : ℝ) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu)) := by
  rw [ddpNegDotV_optimal Lbar Qu hQuu]
  unfold ddpBetaU
  rw [dotProduct_neg]
  ring

/-- Simplification of `PaperLib.Optimization.ddpNegDotVx` at the optimal gains
$(\beta_u, \beta_x)$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVx_optimal {n m : Type*} [Fintype m] [DecidableEq m]
    (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ)
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpNegDotVx Qx Qu Qxu Quu (ddpBetaU Quu Qu) (ddpBetaX Quu Qxu) =
      Qx + Qxu *ᵥ ddpBetaU Quu Qu := by
  unfold ddpNegDotVx
  rw [mulVec_ddpBetaU hQuu Qu, mulVec_neg]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

/-- Schur-complement form of `PaperLib.Optimization.ddpNegDotVx` at the optimal gains
$(\beta_u, \beta_x)$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVx_optimal_schur {n m : Type*} [Fintype m] [DecidableEq m]
    (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ)
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpNegDotVx Qx Qu Qxu Quu (ddpBetaU Quu Qu) (ddpBetaX Quu Qxu) =
      Qx - Qxu *ᵥ (Quu⁻¹ *ᵥ Qu) := by
  rw [ddpNegDotVx_optimal Qx Qu Qxu hQuu]
  unfold ddpBetaU
  rw [mulVec_neg, sub_eq_add_neg]

/-- Simplification of `PaperLib.Optimization.ddpNegDotVv` at the optimal gains
$(\beta_u, \beta_\nu)$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVv_optimal {m d : Type*} [Fintype m] [DecidableEq m]
    (Qu : m → ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qvu : Matrix d m ℝ) :
    ddpNegDotVv Qu Quu Qvu (ddpBetaU Quu Qu) (ddpBetaV Quu Qvu) =
      Qvu *ᵥ ddpBetaU Quu Qu := by
  unfold ddpNegDotVv
  rw [mulVec_ddpBetaU hQuu Qu, mulVec_neg, add_neg_cancel, zero_add]

/-- Schur-complement form of `PaperLib.Optimization.ddpNegDotVv` at the optimal gains
$(\beta_u, \beta_\nu)$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVv_optimal_schur {m d : Type*} [Fintype m] [DecidableEq m]
    (Qu : m → ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qvu : Matrix d m ℝ) :
    ddpNegDotVv Qu Quu Qvu (ddpBetaU Quu Qu) (ddpBetaV Quu Qvu) =
      -(Qvu *ᵥ (Quu⁻¹ *ᵥ Qu)) := by
  rw [ddpNegDotVv_optimal Qu hQuu Qvu]
  unfold ddpBetaU
  rw [mulVec_neg]

/-- Simplification of `PaperLib.Optimization.ddpNegDotVxx` at the optimal gain $\beta_x$ when
$Q_{uu} \succ 0$. -/
theorem ddpNegDotVxx_optimal {n m : Type*} [Fintype m] [DecidableEq m]
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpNegDotVxx Qxx Qxu Quu (ddpBetaX Quu Qxu) =
      Qxx + Qxu * ddpBetaX Quu Qxu := by
  unfold ddpNegDotVxx
  rw [Matrix.mul_assoc, mul_ddpBetaX hQuu Qxu, Matrix.mul_neg,
    add_assoc (Qxx + Qxu * ddpBetaX Quu Qxu), add_neg_cancel, add_zero]

/-- Schur-complement form of `PaperLib.Optimization.ddpNegDotVxx` at the optimal gain $\beta_x$
when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVxx_optimal_schur {n m : Type*} [Fintype m] [DecidableEq m]
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpNegDotVxx Qxx Qxu Quu (ddpBetaX Quu Qxu) =
      Qxx - Qxu * Quu⁻¹ * Qxuᵀ := by
  rw [ddpNegDotVxx_optimal Qxx Qxu hQuu]
  unfold ddpBetaX
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]

/-- Simplification of `PaperLib.Optimization.ddpNegDotVxv` at the optimal gains
$(\beta_x, \beta_\nu)$ to $Q_{\nu x}^\top + Q_{xu} \beta_\nu$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVxv_optimal {n m d : Type*} [Fintype m] [DecidableEq m]
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ) :
    ddpNegDotVxv Qxu Quu Qvx Qvu (ddpBetaX Quu Qxu) (ddpBetaV Quu Qvu) =
      Qvxᵀ + Qxu * ddpBetaV Quu Qvu := by
  unfold ddpNegDotVxv
  rw [Matrix.mul_assoc, mul_ddpBetaV hQuu Qvu, Matrix.mul_neg,
    add_assoc (Qvxᵀ + Qxu * ddpBetaV Quu Qvu), add_neg_cancel, add_zero]

/-- Schur-complement form of `PaperLib.Optimization.ddpNegDotVxv` at the optimal gains
$(\beta_x, \beta_\nu)$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVxv_optimal_schur {n m d : Type*} [Fintype m] [DecidableEq m]
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ) :
    ddpNegDotVxv Qxu Quu Qvx Qvu (ddpBetaX Quu Qxu) (ddpBetaV Quu Qvu) =
      Qvxᵀ - Qxu * Quu⁻¹ * Qvuᵀ := by
  rw [ddpNegDotVxv_optimal Qxu hQuu Qvx Qvu]
  unfold ddpBetaV
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]

/-- Simplification of `PaperLib.Optimization.ddpNegDotVvv` at the optimal gain $\beta_\nu$ when
$Q_{uu} \succ 0$. -/
theorem ddpNegDotVvv_optimal {m d : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qvu : Matrix d m ℝ) :
    ddpNegDotVvv Quu Qvu (ddpBetaV Quu Qvu) =
      Qvu * ddpBetaV Quu Qvu := by
  unfold ddpNegDotVvv
  rw [Matrix.mul_assoc, mul_ddpBetaV hQuu Qvu, Matrix.mul_neg,
    add_assoc (Qvu * ddpBetaV Quu Qvu), add_neg_cancel, add_zero]

/-- Schur-complement form of `PaperLib.Optimization.ddpNegDotVvv` at the optimal gain
$\beta_\nu$ when $Q_{uu} \succ 0$. -/
theorem ddpNegDotVvv_optimal_schur {m d : Type*} [Fintype m] [DecidableEq m]
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (Qvu : Matrix d m ℝ) :
    ddpNegDotVvv Quu Qvu (ddpBetaV Quu Qvu) =
      -(Qvu * Quu⁻¹ * Qvuᵀ) := by
  rw [ddpNegDotVvv_optimal hQuu Qvu]
  unfold ddpBetaV
  rw [Matrix.mul_neg, ← Matrix.mul_assoc]

/-- Exact quadratic expansion of `PaperLib.Optimization.ddpQuadModel` evaluated at the optimal
control law $\delta u^* = \beta_u + \beta_x \delta x + \beta_\nu \delta\nu$ in Schur-complement
form. -/
theorem ddpQuadModel_optimal_eq {n m d : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype d]
    (Lbar : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (Qvx : Matrix d n ℝ) (Qvu : Matrix d m ℝ) (dx : n → ℝ) (dv : d → ℝ) :
    ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx
        (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dv) dv =
      (Lbar - (1 / 2 : ℝ) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu))) +
      (Qx - Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)) ⬝ᵥ dx +
      (-(Qvu *ᵥ (Quu⁻¹ *ᵥ Qu))) ⬝ᵥ dv +
      (1 / 2 : ℝ) * (dx ⬝ᵥ ((Qxx - Qxu * Quu⁻¹ * Qxuᵀ) *ᵥ dx)) +
      dx ⬝ᵥ ((Qvxᵀ - Qxu * Quu⁻¹ * Qvuᵀ) *ᵥ dv) +
      (1 / 2 : ℝ) * (dv ⬝ᵥ ((-(Qvu * Quu⁻¹ * Qvuᵀ)) *ᵥ dv)) := by
  have hQuu_symm : Quu.IsSymm := isHermitian_iff_isSymm.mp hQuu.isHermitian
  rw [ddpQuadModel_subst_eq Lbar Qx Qu Qxx Qxu hQuu_symm Qvx Qvu
    (ddpBetaU Quu Qu) (ddpBetaX Quu Qxu) (ddpBetaV Quu Qvu) dx dv,
    ddpNegDotV_optimal_schur Lbar Qu hQuu, ddpNegDotVx_optimal_schur Qx Qu Qxu hQuu,
    ddpNegDotVv_optimal_schur Qu hQuu Qvu, ddpNegDotVxx_optimal_schur Qxx Qxu hQuu,
    ddpNegDotVxv_optimal_schur Qxu hQuu Qvx Qvu, ddpNegDotVvv_optimal_schur hQuu Qvu]

end BackwardValueEquations

/-! ### 4. Newton multiplier step and 1D LQ exactness / counterexample -/

section MultiplierStepAnd1DLQ

/-- Second-order dual value approximation $q_\nu(\delta\nu) = V_0 + V_{\nu,0} \cdot \delta\nu +
\frac{1}{2} \delta\nu^\top V_{\nu\nu,0} \delta\nu$ at the initial time $t_0$. -/
@[expose]
noncomputable def ddpQuadNu {d : Type*} [Fintype d]
    (V0 : ℝ) (Vv0 : d → ℝ) (Vvv0 : Matrix d d ℝ) (dv : d → ℝ) : ℝ :=
  V0 + Vv0 ⬝ᵥ dv + (1 / 2 : ℝ) * (dv ⬝ᵥ (Vvv0 *ᵥ dv))

/-- Newton multiplier correction $\delta\nu^* = -V_{\nu\nu}(t_0)^{-1} V_\nu(t_0)$ in
terminal-constrained DDP. -/
noncomputable def ddpDeltaNu {d : Type*} [Fintype d] [DecidableEq d]
    (Vvv0 : Matrix d d ℝ) (Vv0 : d → ℝ) : d → ℝ := -(Vvv0⁻¹ *ᵥ Vv0)

/-- Coordinatewise evaluation of `PaperLib.Optimization.ddpDeltaNu`. -/
lemma ddpDeltaNu_apply {d : Type*} [Fintype d] [DecidableEq d]
    (Vvv0 : Matrix d d ℝ) (Vv0 : d → ℝ) (k : d) :
    ddpDeltaNu Vvv0 Vv0 k = -(Vvv0⁻¹ *ᵥ Vv0) k := by
  unfold ddpDeltaNu; rfl

/-- Left multiplication of `PaperLib.Optimization.ddpDeltaNu Vvv0 Vv0` by $V_{\nu\nu}(t_0)$
yields $-V_\nu(t_0)$ when $-V_{\nu\nu}(t_0) \succ 0$. -/
@[simp]
theorem mulVec_ddpDeltaNu {d : Type*} [Fintype d] [DecidableEq d]
    {Vvv0 : Matrix d d ℝ} (hVvv0 : (-Vvv0).PosDef) (Vv0 : d → ℝ) :
    Vvv0 *ᵥ ddpDeltaNu Vvv0 Vv0 = -Vv0 := by
  have hunit : IsUnit Vvv0 := by simpa using hVvv0.isUnit.neg
  have hdet : IsUnit Vvv0.det := Vvv0.isUnit_iff_isUnit_det.mp hunit
  unfold ddpDeltaNu
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv Vvv0 hdet, one_mulVec]

/-- Completion-of-squares identity for `PaperLib.Optimization.ddpQuadNu` around
`PaperLib.Optimization.ddpDeltaNu Vvv0 Vv0` when $-V_{\nu\nu}(t_0) \succ 0$. -/
theorem ddpQuadNu_eq_max_sub {d : Type*} [Fintype d] [DecidableEq d]
    (V0 : ℝ) (Vv0 : d → ℝ) {Vvv0 : Matrix d d ℝ} (hVvv0 : (-Vvv0).PosDef) (dv : d → ℝ) :
    ddpQuadNu V0 Vv0 Vvv0 dv =
      ddpQuadNu V0 Vv0 Vvv0 (ddpDeltaNu Vvv0 Vv0) -
        (1 / 2 : ℝ) * ((dv - ddpDeltaNu Vvv0 Vv0) ⬝ᵥ
          ((-Vvv0) *ᵥ (dv - ddpDeltaNu Vvv0 Vv0))) := by
  set dvStar := ddpDeltaNu Vvv0 Vv0
  set e := dv - dvStar with he_def
  have hdv : dv = dvStar + e := by ext k; simp [he_def]
  have hNegSymm : (-Vvv0).IsSymm := isHermitian_iff_isSymm.mp hVvv0.isHermitian
  have hSymm : Vvv0.IsSymm := by
    rw [Matrix.IsSymm]
    have h := hNegSymm.eq
    rw [transpose_neg, neg_inj] at h
    exact h
  have hstat : Vv0 + Vvv0 *ᵥ dvStar = 0 := by
    rw [mulVec_ddpDeltaNu hVvv0 Vv0, add_neg_cancel]
  rw [hdv]
  unfold ddpQuadNu
  have hVv_e : Vv0 ⬝ᵥ (dvStar + e) = Vv0 ⬝ᵥ dvStar + Vv0 ⬝ᵥ e := dotProduct_add _ _ _
  have hVvv_e :
      (dvStar + e) ⬝ᵥ (Vvv0 *ᵥ (dvStar + e)) =
        dvStar ⬝ᵥ (Vvv0 *ᵥ dvStar) + (2 : ℝ) * ((Vvv0 *ᵥ dvStar) ⬝ᵥ e) +
          e ⬝ᵥ (Vvv0 *ᵥ e) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_mulVec_symm hSymm dvStar e, dotProduct_comm e (Vvv0 *ᵥ dvStar)]
    ring
  have hlin : Vv0 ⬝ᵥ e + (Vvv0 *ᵥ dvStar) ⬝ᵥ e = 0 := by
    rw [← add_dotProduct, hstat, zero_dotProduct]
  have hneg : e ⬝ᵥ ((-Vvv0) *ᵥ e) = -(e ⬝ᵥ (Vvv0 *ᵥ e)) := by
    rw [neg_mulVec, dotProduct_neg]
  rw [hVv_e, hVvv_e, hneg]
  linarith [hlin]

/-- Global concavity maximization of `PaperLib.Optimization.ddpQuadNu V0 Vv0 Vvv0` at
`PaperLib.Optimization.ddpDeltaNu Vvv0 Vv0` when $-V_{\nu\nu}(t_0) \succ 0$. -/
theorem isMax_quadNu_ddpDeltaNu {d : Type*} [Fintype d] [DecidableEq d]
    (V0 : ℝ) (Vv0 : d → ℝ) {Vvv0 : Matrix d d ℝ} (hVvv0 : (-Vvv0).PosDef) (dv : d → ℝ) :
    ddpQuadNu V0 Vv0 Vvv0 dv ≤ ddpQuadNu V0 Vv0 Vvv0 (ddpDeltaNu Vvv0 Vv0) := by
  rw [ddpQuadNu_eq_max_sub V0 Vv0 hVvv0 dv]
  have hnonneg :
      0 ≤ (dv - ddpDeltaNu Vvv0 Vv0) ⬝ᵥ ((-Vvv0) *ᵥ (dv - ddpDeltaNu Vvv0 Vv0)) := by
    simpa using hVvv0.posSemidef.dotProduct_mulVec_nonneg (dv - ddpDeltaNu Vvv0 Vv0)
  linarith

/-- Strict maximization of `PaperLib.Optimization.ddpQuadNu V0 Vv0 Vvv0` at
`PaperLib.Optimization.ddpDeltaNu Vvv0 Vv0` for $\delta\nu \ne \delta\nu^*$ when
$-V_{\nu\nu}(t_0) \succ 0$. -/
theorem ddpQuadNu_lt_ddpDeltaNu {d : Type*} [Fintype d] [DecidableEq d]
    (V0 : ℝ) (Vv0 : d → ℝ) {Vvv0 : Matrix d d ℝ} (hVvv0 : (-Vvv0).PosDef)
    {dv : d → ℝ} (hne : dv ≠ ddpDeltaNu Vvv0 Vv0) :
    ddpQuadNu V0 Vv0 Vvv0 dv < ddpQuadNu V0 Vv0 Vvv0 (ddpDeltaNu Vvv0 Vv0) := by
  rw [ddpQuadNu_eq_max_sub V0 Vv0 hVvv0 dv]
  have hpos :
      0 < (dv - ddpDeltaNu Vvv0 Vv0) ⬝ᵥ ((-Vvv0) *ᵥ (dv - ddpDeltaNu Vvv0 Vv0)) := by
    simpa using hVvv0.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Constant vector in `Fin 1 → ℝ`. -/
def lq1DVec (c : ℝ) : Fin 1 → ℝ := fun _ => c

/-- Coordinatewise evaluation of `PaperLib.Optimization.lq1DVec`. -/
lemma lq1DVec_apply (c : ℝ) (i : Fin 1) : lq1DVec c i = c := by
  unfold lq1DVec; rfl

/-- Scalar `1 × 1` matrix in `Matrix (Fin 1) (Fin 1) ℝ`. -/
def lq1DMat (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => c

/-- Entrywise evaluation of `PaperLib.Optimization.lq1DMat`. -/
lemma lq1DMat_apply (c : ℝ) (i j : Fin 1) : lq1DMat c i j = c := by
  unfold lq1DMat; rfl

/-- Positive definiteness of a `1 × 1` matrix `PaperLib.Optimization.lq1DMat c` is equivalent
to `0 < c`. -/
@[simp]
theorem posDef_lq1DMat_iff {c : ℝ} : (lq1DMat c).PosDef ↔ 0 < c := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩
    have hv : (lq1DVec 1 : Fin 1 → ℝ) ≠ 0 := by
      intro h
      have h0 := congr_fun h 0
      simp [lq1DVec_apply] at h0
    simpa [dotProduct, mulVec, lq1DMat, lq1DVec] using hpos hv
  · intro hc
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [lq1DMat]
    · have hx0 : x 0 ≠ 0 := by
        intro h; apply hx; ext i; fin_cases i; exact h
      have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
      have hmul : 0 < x 0 * (c * x 0) := by
        have h1 : x 0 * (c * x 0) = c * (x 0 * x 0) := by ring
        rw [h1]
        exact mul_pos hc hsq
      simpa [dotProduct, mulVec, lq1DMat] using hmul

/-- Nominal backward value function $\bar V(t)$ for the 1D linear-quadratic
terminal-constrained optimal control problem $\dot x = b u$, $L(x, u) = \frac{1}{2} r u^2$,
$x(t_0) = x_0$, $\psi(x(t_f)) = x(t_f) - x_f$. -/
@[expose]
noncomputable def lq1DBackwardV (x0 xf t0 tf b r uBar nuBar t : ℝ) : ℝ :=
  nuBar * (x0 + (tf - t0) * b * uBar - xf) -
    (tf - t) * (b * uBar * nuBar + (b ^ 2 / (2 * r)) * nuBar ^ 2)

/-- Nominal backward state gradient $\bar V_x(t)$ for the 1D LQ terminal-constrained
problem. -/
def lq1DBackwardVx (nuBar : ℝ) : Fin 1 → ℝ := lq1DVec nuBar

/-- Coordinatewise evaluation of `PaperLib.Optimization.lq1DBackwardVx`. -/
lemma lq1DBackwardVx_apply (nuBar : ℝ) (i : Fin 1) :
    lq1DBackwardVx nuBar i = nuBar := by
  unfold lq1DBackwardVx lq1DVec; rfl

/-- Nominal backward multiplier gradient $\bar V_\nu(t)$ for the 1D LQ terminal-constrained
problem. -/
noncomputable def lq1DBackwardVv (x0 xf t0 tf b r uBar nuBar t : ℝ) : Fin 1 → ℝ :=
  lq1DVec ((x0 + (tf - t0) * b * uBar - xf) - (tf - t) * (b * uBar + (b ^ 2 / r) * nuBar))

/-- Coordinatewise evaluation of `PaperLib.Optimization.lq1DBackwardVv`. -/
lemma lq1DBackwardVv_apply (x0 xf t0 tf b r uBar nuBar t : ℝ) (k : Fin 1) :
    lq1DBackwardVv x0 xf t0 tf b r uBar nuBar t k =
      (x0 + (tf - t0) * b * uBar - xf) -
        (tf - t) * (b * uBar + (b ^ 2 / r) * nuBar) := by
  unfold lq1DBackwardVv lq1DVec; rfl

/-- Nominal backward state Hessian $\bar V_{xx}(t)$ for the 1D LQ terminal-constrained
problem. -/
def lq1DBackwardVxx : Matrix (Fin 1) (Fin 1) ℝ := lq1DMat 0

/-- Entrywise evaluation of `PaperLib.Optimization.lq1DBackwardVxx`. -/
lemma lq1DBackwardVxx_apply (i j : Fin 1) : lq1DBackwardVxx i j = 0 := by
  unfold lq1DBackwardVxx lq1DMat; rfl

/-- Nominal backward mixed Hessian $\bar V_{x\nu}(t)$ for the 1D LQ terminal-constrained
problem. -/
def lq1DBackwardVxv : Matrix (Fin 1) (Fin 1) ℝ := lq1DMat 1

/-- Entrywise evaluation of `PaperLib.Optimization.lq1DBackwardVxv`. -/
lemma lq1DBackwardVxv_apply (i j : Fin 1) : lq1DBackwardVxv i j = 1 := by
  unfold lq1DBackwardVxv lq1DMat; rfl

/-- Nominal backward multiplier Hessian $\bar V_{\nu\nu}(t)$ for the 1D LQ terminal-constrained
problem. -/
noncomputable def lq1DBackwardVvv (tf b r t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  lq1DMat (-(b ^ 2 / r) * (tf - t))

/-- Entrywise evaluation of `PaperLib.Optimization.lq1DBackwardVvv`. -/
lemma lq1DBackwardVvv_apply (tf b r t : ℝ) (k l : Fin 1) :
    lq1DBackwardVvv tf b r t k l = -(b ^ 2 / r) * (tf - t) := by
  unfold lq1DBackwardVvv lq1DMat; rfl

private lemma fin1_fun_ext {α : Type*} {f g : Fin 1 → α} (h : f 0 = g 0) : f = g :=
  funext fun ⟨i, hi⟩ => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact h

private lemma fin1_mat_ext {α : Type*} {A B : Matrix (Fin 1) (Fin 1) α} (h : A 0 0 = B 0 0) :
    A = B :=
  Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hi0; subst hj0
    exact h

private lemma dotProduct_fin1 (a b : Fin 1 → ℝ) : a ⬝ᵥ b = a 0 * b 0 := by
  rw [dotProduct, Fin.sum_univ_one]

private lemma mulVec_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
    (M *ᵥ v) 0 = M 0 0 * v 0 := by
  rw [mulVec, dotProduct, Fin.sum_univ_one]

private lemma mul_fin1 (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_one]

private lemma lq1DMat_inv_eq (c : ℝ) (hc : c ≠ 0) : (lq1DMat c)⁻¹ = lq1DMat c⁻¹ := by
  apply Matrix.inv_eq_right_inv
  apply fin1_mat_ext
  rw [mul_fin1, lq1DMat_apply, lq1DMat_apply, mul_inv_cancel₀ hc, Matrix.one_apply_eq]

/-- Exact backward-sweep verification for the 1D linear-quadratic terminal-constrained problem
($\dot x = b u$, $L(x, u) = \frac{1}{2} r u^2$, $x(t_0) = x_0$, $\psi(x(t_f)) = x(t_f) - x_f$)
starting from any nominal control $\bar u \in \mathbb{R}$ and multiplier
$\bar\nu \in \mathbb{R}$: all six terminal conditions at $t_f$, all six backward ODEs along
$[t_0, t_f]$, and strict concavity $-V_{\nu\nu}(t_0) \succ 0$ hold identically. -/
theorem ddp_lq1D_backwardSweep_exact (x0 xf t0 tf b r uBar nuBar : ℝ)
    (ht : t0 < tf) (hb : b ≠ 0) (hr : 0 < r) :
    let xBarf := x0 + (tf - t0) * b * uBar
    let Lbar := (1 / 2 : ℝ) * r * uBar ^ 2
    let Qx := ddpQx (lq1DVec 0) (lq1DMat 0) (lq1DBackwardVx nuBar)
    let Qu := ddpQu (lq1DVec (r * uBar)) (lq1DMat b) (lq1DBackwardVx nuBar)
    let Qxx := ddpQxx (lq1DMat 0) lq1DBackwardVxx (lq1DMat 0)
    let Qxu := ddpQxu (lq1DMat 0) lq1DBackwardVxx (lq1DMat b)
    let Qvx := ddpQvx lq1DBackwardVxv (lq1DMat 0)
    let Quu := ddpQuu (lq1DMat r)
    let Qvu := ddpQvu lq1DBackwardVxv (lq1DMat b)
    let bu := ddpBetaU Quu Qu
    let bx := ddpBetaX Quu Qxu
    let bv := ddpBetaV Quu Qvu
    (lq1DBackwardV x0 xf t0 tf b r uBar nuBar tf = nuBar * (xBarf - xf) ∧
      lq1DBackwardVx nuBar = lq1DVec nuBar ∧
      lq1DBackwardVv x0 xf t0 tf b r uBar nuBar tf = lq1DVec (xBarf - xf) ∧
      lq1DBackwardVxx = lq1DMat 0 ∧
      lq1DBackwardVxv = lq1DMat 1 ∧
      lq1DBackwardVvv tf b r tf = lq1DMat 0) ∧
    (∀ t s : ℝ,
      lq1DBackwardV x0 xf t0 tf b r uBar nuBar s -
          lq1DBackwardV x0 xf t0 tf b r uBar nuBar t =
        -(s - t) * ddpNegDotV Lbar Qu Quu bu ∧
      lq1DBackwardVx nuBar - lq1DBackwardVx nuBar =
        -(s - t) • ddpNegDotVx Qx Qu Qxu Quu bu bx ∧
      lq1DBackwardVv x0 xf t0 tf b r uBar nuBar s -
          lq1DBackwardVv x0 xf t0 tf b r uBar nuBar t =
        -(s - t) • ddpNegDotVv Qu Quu Qvu bu bv ∧
      lq1DBackwardVxx - lq1DBackwardVxx =
        -(s - t) • ddpNegDotVxx Qxx Qxu Quu bx ∧
      lq1DBackwardVxv - lq1DBackwardVxv =
        -(s - t) • ddpNegDotVxv Qxu Quu Qvx Qvu bx bv ∧
      lq1DBackwardVvv tf b r s - lq1DBackwardVvv tf b r t =
        -(s - t) • ddpNegDotVvv Quu Qvu bv) ∧
    (-(lq1DBackwardVvv tf b r t0)).PosDef := by
  intro xBarf Lbar Qx Qu Qxx Qxu Qvx Quu Qvu bu bx bv
  have hr_ne : r ≠ 0 := hr.ne'
  have hQuu_inv : Quu⁻¹ = lq1DMat r⁻¹ := by
    dsimp [Quu]
    unfold ddpQuu
    exact lq1DMat_inv_eq r hr_ne
  have hQu_0 : Qu 0 = r * uBar + b * nuBar := by
    simp [Qu, ddpQu_apply, lq1DVec_apply, lq1DMat_apply, lq1DBackwardVx_apply, mulVec_fin1]
  have hQxu_0 : Qxu 0 0 = 0 := by
    simp [Qxu, ddpQxu_apply, lq1DMat_apply, lq1DBackwardVxx_apply, mul_fin1]
  have hQvu_0 : Qvu 0 0 = b := by
    simp [Qvu, ddpQvu_apply, lq1DBackwardVxv_apply, lq1DMat_apply, mul_fin1]
  have hbu : bu = lq1DVec (-uBar - (b / r) * nuBar) := by
    apply fin1_fun_ext
    simp [bu, ddpBetaU_apply, mulVec_fin1, hQuu_inv, lq1DMat_apply, lq1DVec_apply, hQu_0]
    field_simp; ring
  have hbx : bx = lq1DMat 0 := by
    apply fin1_mat_ext
    simp [bx, ddpBetaX_apply, mul_fin1, hQuu_inv, lq1DMat_apply, hQxu_0]
  have hbv : bv = lq1DMat (-b / r) := by
    apply fin1_mat_ext
    simp [bv, ddpBetaV_apply, mul_fin1, hQuu_inv, lq1DMat_apply, hQvu_0]
    ring
  have hnegV :
      ddpNegDotV Lbar Qu Quu bu = -(b * uBar * nuBar + (b ^ 2 / (2 * r)) * nuBar ^ 2) := by
    unfold ddpNegDotV
    rw [dotProduct_fin1, dotProduct_fin1, mulVec_fin1, hbu]
    simp only [Lbar, Quu, ddpQuu_apply, lq1DMat_apply, lq1DVec_apply, hQu_0]
    field_simp; ring
  have hnegVx : ddpNegDotVx Qx Qu Qxu Quu bu bx = lq1DVec 0 := by
    apply fin1_fun_ext
    simp [ddpNegDotVx_apply, Qx, ddpQx_apply, lq1DVec_apply, lq1DMat_apply,
      mulVec_fin1, hbx, hQxu_0]
  have hnegVv :
      ddpNegDotVv Qu Quu Qvu bu bv = lq1DVec (-(b * uBar + (b ^ 2 / r) * nuBar)) := by
    apply fin1_fun_ext
    simp [ddpNegDotVv_apply, Qvu, Quu, ddpQvu_apply, ddpQuu_apply, lq1DBackwardVxv_apply,
      lq1DMat_apply, lq1DVec_apply, mulVec_fin1, mul_fin1, hbv, hbu, hQu_0]
    field_simp; ring
  have hnegVxx : ddpNegDotVxx Qxx Qxu Quu bx = lq1DMat 0 := by
    apply fin1_mat_ext
    simp [ddpNegDotVxx_apply, Qxx, Quu, ddpQxx_apply, ddpQuu_apply, lq1DBackwardVxx_apply,
      lq1DMat_apply, mul_fin1, hbx, hQxu_0]
  have hnegVxv : ddpNegDotVxv Qxu Quu Qvx Qvu bx bv = lq1DMat 0 := by
    apply fin1_mat_ext
    simp [ddpNegDotVxv_apply, Qvx, Qvu, Quu, ddpQvx_apply, ddpQvu_apply, ddpQuu_apply,
      lq1DBackwardVxv_apply, lq1DMat_apply, mul_fin1, hbx, hbv, hQxu_0]
  have hnegVvv : ddpNegDotVvv Quu Qvu bv = lq1DMat (-(b ^ 2 / r)) := by
    apply fin1_mat_ext
    simp [ddpNegDotVvv_apply, Quu, ddpQuu_apply, lq1DMat_apply, mul_fin1, hbv, hQvu_0]
    field_simp; ring
  refine ⟨⟨?_, rfl, ?_, rfl, rfl, ?_⟩, fun t s => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [lq1DBackwardV, xBarf]
  · apply fin1_fun_ext
    simp [lq1DBackwardVv, lq1DVec, xBarf]
  · apply fin1_mat_ext
    simp [lq1DBackwardVvv, lq1DMat]
  · rw [hnegV]
    unfold lq1DBackwardV
    ring
  · rw [hnegVx]
    apply fin1_fun_ext
    simp [lq1DBackwardVx_apply, lq1DVec_apply]
  · rw [hnegVv]
    apply fin1_fun_ext
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lq1DBackwardVv_apply, lq1DVec_apply]
    ring
  · rw [hnegVxx]
    apply fin1_mat_ext
    simp [lq1DBackwardVxx_apply, lq1DMat_apply]
  · rw [hnegVxv]
    apply fin1_mat_ext
    simp [lq1DBackwardVxv_apply, lq1DMat_apply]
  · rw [hnegVvv]
    apply fin1_mat_ext
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, lq1DBackwardVvv_apply,
      lq1DMat_apply]
    ring
  · have hneg : -(lq1DBackwardVvv tf b r t0) = lq1DMat ((b ^ 2 / r) * (tf - t0)) := by
      apply fin1_mat_ext
      simp [lq1DBackwardVvv, lq1DMat]
    rw [hneg, posDef_lq1DMat_iff]
    exact mul_pos (div_pos (sq_pos_of_ne_zero hb) hr) (sub_pos.mpr ht)

/-- Exact one-step convergence of continuous-time constrained DDP on the 1D linear-quadratic
terminal-constrained problem ($\dot x = b u$, $L(x, u) = \frac{1}{2} r u^2$, $x(t_0) = x_0$,
$\psi(x(t_f)) = x(t_f) - x_f$): starting from any nominal $(\bar u, \bar\nu)$, one Newton
multiplier update `PaperLib.Optimization.ddpDeltaNu` and control update produces
$(u^+, \nu^+)$ that is independent of $(\bar u, \bar\nu)$, satisfies the terminal constraint
$x^+(t_f) = x_f$ in one step, minimizes the quadratic cost across all $N$-step uniform-grid
trajectories reaching $x_f$, and is an exact fixed point of a second DDP sweep. -/
theorem ddp_lq1D_oneStep_convergence (x0 xf t0 tf b r uBar nuBar : ℝ)
    (ht : t0 < tf) (hb : b ≠ 0) (hr : 0 < r) (dx : Fin 1 → ℝ) :
    let Qu := ddpQu (lq1DVec (r * uBar)) (lq1DMat b) (lq1DBackwardVx nuBar)
    let Qxu := ddpQxu (lq1DMat 0) lq1DBackwardVxx (lq1DMat b)
    let Quu := ddpQuu (lq1DMat r)
    let Qvu := ddpQvu lq1DBackwardVxv (lq1DMat b)
    let V0 := lq1DBackwardV x0 xf t0 tf b r uBar nuBar t0
    let Vv0 := lq1DBackwardVv x0 xf t0 tf b r uBar nuBar t0
    let Vvv0 := lq1DBackwardVvv tf b r t0
    let dvStar := ddpDeltaNu Vvv0 Vv0
    let nuNext := nuBar + dvStar 0
    let uNext := uBar +
      (ddpBetaU Quu Qu + ddpBetaX Quu Qxu *ᵥ dx + ddpBetaV Quu Qvu *ᵥ dvStar) 0
    let xNext := fun t : ℝ => x0 + (t - t0) * b * uNext
    (∀ dv : Fin 1 → ℝ, ddpQuadNu V0 Vv0 Vvv0 dv ≤ ddpQuadNu V0 Vv0 Vvv0 dvStar) ∧
    (nuNext = r * (x0 - xf) / (b ^ 2 * (tf - t0)) ∧
      uNext = (xf - x0) / (b * (tf - t0))) ∧
    xNext tf = xf ∧
    (∀ (N : ℕ), 0 < N → ∀ (uSeq : Fin N → ℝ),
      let h := (tf - t0) / (N : ℝ)
      x0 + h * b * (∑ k : Fin N, uSeq k) = xf →
      (tf - t0) * ((1 / 2 : ℝ) * r * uNext ^ 2) ≤
        h * (∑ k : Fin N, (1 / 2 : ℝ) * r * (uSeq k) ^ 2)) ∧
    (lq1DBackwardVv x0 xf t0 tf b r uNext nuNext t0 = 0 ∧
      ddpDeltaNu (lq1DBackwardVvv tf b r t0)
        (lq1DBackwardVv x0 xf t0 tf b r uNext nuNext t0) = 0) := by
  intro Qu Qxu Quu Qvu V0 Vv0 Vvv0 dvStar nuNext uNext xNext
  have hT_pos : 0 < tf - t0 := sub_pos.mpr ht
  have hT_ne : tf - t0 ≠ 0 := hT_pos.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hVvv0_neg_posDef : (-Vvv0).PosDef :=
    (ddp_lq1D_backwardSweep_exact x0 xf t0 tf b r uBar nuBar ht hb hr).2.2
  have hVvv0_inv : Vvv0⁻¹ = lq1DMat (-r / (b ^ 2 * (tf - t0))) := by
    have hc_ne : -(b ^ 2 / r) * (tf - t0) ≠ 0 := by
      rw [neg_mul]
      exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hb) hr_ne) hT_ne)
    have h1 : Vvv0 = lq1DMat (-(b ^ 2 / r) * (tf - t0)) := rfl
    rw [h1, lq1DMat_inv_eq _ hc_ne]
    congr 1
    field_simp
  have hdvStar : dvStar 0 = r * (x0 - xf) / (b ^ 2 * (tf - t0)) - nuBar := by
    simp [dvStar, Vv0, ddpDeltaNu_apply, lq1DBackwardVv_apply, lq1DMat_apply,
      mulVec_fin1, hVvv0_inv]
    field_simp; ring
  have hnuNext : nuNext = r * (x0 - xf) / (b ^ 2 * (tf - t0)) := by
    dsimp [nuNext]; rw [hdvStar]; ring
  have hQuu_inv : Quu⁻¹ = lq1DMat r⁻¹ := by
    dsimp [Quu]; unfold ddpQuu; exact lq1DMat_inv_eq r hr_ne
  have hQu_0 : Qu 0 = r * uBar + b * nuBar := by
    simp [Qu, ddpQu_apply, lq1DVec_apply, lq1DMat_apply, lq1DBackwardVx_apply, mulVec_fin1]
  have hQxu_0 : Qxu 0 0 = 0 := by
    simp [Qxu, ddpQxu_apply, lq1DMat_apply, lq1DBackwardVxx_apply, mul_fin1]
  have hQvu_0 : Qvu 0 0 = b := by
    simp [Qvu, ddpQvu_apply, lq1DBackwardVxv_apply, lq1DMat_apply, mul_fin1]
  have huNext : uNext = (xf - x0) / (b * (tf - t0)) := by
    have hbu0 : ddpBetaU Quu Qu 0 = -uBar - (b / r) * nuBar := by
      rw [ddpBetaU_apply, mulVec_fin1, hQuu_inv, lq1DMat_apply, hQu_0]
      field_simp; ring
    have hbx0 : (ddpBetaX Quu Qxu *ᵥ dx) 0 = 0 := by
      rw [mulVec_fin1, ddpBetaX_apply, mul_fin1, hQuu_inv, lq1DMat_apply,
        transpose_apply, hQxu_0, mul_zero, neg_zero, zero_mul]
    have hbv0 : (ddpBetaV Quu Qvu *ᵥ dvStar) 0 = -(b / r) * dvStar 0 := by
      rw [mulVec_fin1, ddpBetaV_apply, mul_fin1, hQuu_inv, lq1DMat_apply,
        transpose_apply, hQvu_0]
      ring
    dsimp [uNext]
    change uBar + ((ddpBetaU Quu Qu 0 + (ddpBetaX Quu Qxu *ᵥ dx) 0) +
      (ddpBetaV Quu Qvu *ᵥ dvStar) 0) = (xf - x0) / (b * (tf - t0))
    rw [hbu0, hbx0, hbv0, hdvStar]
    field_simp; ring
  have hxNext_tf : xNext tf = xf := by
    dsimp [xNext]; rw [huNext]; field_simp; ring
  have hVvNext : lq1DBackwardVv x0 xf t0 tf b r uNext nuNext t0 = 0 := by
    apply fin1_fun_ext
    simp only [lq1DBackwardVv_apply, Pi.zero_apply]
    rw [huNext, hnuNext]; field_simp; ring
  refine ⟨fun dv => isMax_quadNu_ddpDeltaNu V0 Vv0 hVvv0_neg_posDef dv,
    ⟨hnuNext, huNext⟩, hxNext_tf, ?_, ⟨hVvNext, ?_⟩⟩
  · intro N hN uSeq h hfeas
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hh_pos : 0 < h := div_pos hT_pos hN_pos
    have hsum_eq : ∑ k : Fin N, uSeq k = (N : ℝ) * uNext := by
      have h1 : h * b * (∑ k : Fin N, uSeq k) = xf - x0 := by linarith
      have h2 : (N : ℝ) * uNext = (xf - x0) / (h * b) := by
        dsimp [h]; rw [huNext]; field_simp
      rw [h2, ← h1]
      field_simp [hh_pos.ne', hb]
    have hvar_nonneg : (0 : ℝ) ≤ ∑ k : Fin N, (uSeq k - uNext) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvar_expand :
        ∑ k : Fin N, (uSeq k - uNext) ^ 2 =
          (∑ k : Fin N, (uSeq k) ^ 2) - (N : ℝ) * uNext ^ 2 := by
      have hterm :
          ∀ k : Fin N, (uSeq k - uNext) ^ 2 = (uSeq k) ^ 2 - 2 * uNext * uSeq k + uNext ^ 2 :=
        fun k => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_eq]; ring
    have hsq_le : (N : ℝ) * uNext ^ 2 ≤ ∑ k : Fin N, (uSeq k) ^ 2 := by linarith
    have hcost_le :
        ((1 / 2 : ℝ) * r) * ((N : ℝ) * uNext ^ 2) ≤
          ((1 / 2 : ℝ) * r) * ∑ k : Fin N, (uSeq k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have hlhs :
        (tf - t0) * ((1 / 2 : ℝ) * r * uNext ^ 2) =
          h * (((1 / 2 : ℝ) * r) * ((N : ℝ) * uNext ^ 2)) := by
      dsimp [h]; field_simp
    have hrhs :
        h * (∑ k : Fin N, (1 / 2 : ℝ) * r * (uSeq k) ^ 2) =
          h * (((1 / 2 : ℝ) * r) * ∑ k : Fin N, (uSeq k) ^ 2) := by
      rw [← Finset.mul_sum]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hcost_le hh_pos.le
  · rw [hVvNext]
    apply fin1_fun_ext
    simp [ddpDeltaNu_apply]

/-- Explicit 1D linear-quadratic terminal-constrained counterexample showing that replacing
`bxᵀ * Qvuᵀ + bxᵀ * Quu * bv` by `buᵀ * Quu * bv` in `PaperLib.Optimization.ddpNegDotVxv`
fails: on a genuine 1D LQ problem (`Fin 1`, `Quu.PosDef`, symmetric `Qxx` and `Quu`), using the
optimal gains `(bu, bx, bv) = (ddpBetaU Quu Qu, ddpBetaX Quu Qxu, ddpBetaV Quu Qvu)`, the
modified matrix `Qvxᵀ + Qxu * bv + (Matrix.replicateCol (Fin 1) bu)ᵀ * Quu * bv` differs from
`PaperLib.Optimization.ddpNegDotVxv Qxu Quu Qvx Qvu bx bv` and falsifies
`PaperLib.Optimization.ddpQuadModel_subst_eq`. -/
theorem exists_counterexample_ddpNegDotVxv_feedforward :
    ∃ (Lbar : ℝ) (Qx : Fin 1 → ℝ) (Qu : Fin 1 → ℝ)
      (Qxx Qxu Quu Qvx Qvu : Matrix (Fin 1) (Fin 1) ℝ),
      Qxx.IsSymm ∧ Quu.PosDef ∧
      let bu := ddpBetaU Quu Qu
      let bx := ddpBetaX Quu Qxu
      let bv := ddpBetaV Quu Qvu
      let badNegDotVxv := Qvxᵀ + Qxu * bv + (Matrix.replicateCol (Fin 1) bu)ᵀ * Quu * bv
      ddpNegDotVxv Qxu Quu Qvx Qvu bx bv ≠ badNegDotVxv ∧
      ∃ (dx dv : Fin 1 → ℝ),
        ddpQuadModel Lbar Qx Qu Qxx Qxu Quu Qvx Qvu dx
            (bu + bx *ᵥ dx + bv *ᵥ dv) dv ≠
          ddpNegDotV Lbar Qu Quu bu +
          ddpNegDotVx Qx Qu Qxu Quu bu bx ⬝ᵥ dx +
          ddpNegDotVv Qu Quu Qvu bu bv ⬝ᵥ dv +
          (1 / 2 : ℝ) * (dx ⬝ᵥ (ddpNegDotVxx Qxx Qxu Quu bx *ᵥ dx)) +
          dx ⬝ᵥ (badNegDotVxv *ᵥ dv) +
          (1 / 2 : ℝ) * (dv ⬝ᵥ (ddpNegDotVvv Quu Qvu bv *ᵥ dv)) := by
  refine ⟨(1 / 2 : ℝ), ddpQx (lq1DVec 0) (lq1DMat 1) (lq1DVec 0),
    ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0),
    ddpQxx (lq1DMat 0) (lq1DMat 1) (lq1DMat 1),
    ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1),
    ddpQuu (lq1DMat 1),
    ddpQvx (lq1DMat 1) (lq1DMat 1),
    ddpQvu (lq1DMat 1) (lq1DMat 1), ?_, ?_, ?_⟩
  · apply fin1_mat_ext; rfl
  · unfold ddpQuu; rw [posDef_lq1DMat_iff]; norm_num
  · dsimp only
    have hQuu : (ddpQuu (lq1DMat 1)).PosDef := by
      unfold ddpQuu; rw [posDef_lq1DMat_iff]; norm_num
    have hQuu_inv : (ddpQuu (lq1DMat 1))⁻¹ = lq1DMat 1 := by
      unfold ddpQuu; simpa using lq1DMat_inv_eq 1 one_ne_zero
    have hQu_0 : ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0) 0 = 1 := by
      simp [ddpQu_apply, lq1DVec_apply, lq1DMat_apply, mulVec_fin1]
    have hQxu_0 : ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1) 0 0 = 1 := by
      simp [ddpQxu_apply, lq1DMat_apply, mul_fin1]
    have hQvu_0 : ddpQvu (lq1DMat 1) (lq1DMat 1) 0 0 = 1 := by
      simp [ddpQvu_apply, lq1DMat_apply, mul_fin1]
    have hbu :
        ddpBetaU (ddpQuu (lq1DMat 1)) (ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0)) =
          lq1DVec (-1) := by
      apply fin1_fun_ext
      rw [ddpBetaU_apply, mulVec_fin1, hQuu_inv, lq1DMat_apply, hQu_0, mul_one,
        lq1DVec_apply]
    have hbx :
        ddpBetaX (ddpQuu (lq1DMat 1)) (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1)) =
          lq1DMat (-1) := by
      apply fin1_mat_ext
      rw [ddpBetaX_apply, mul_fin1, hQuu_inv, lq1DMat_apply, transpose_apply,
        hQxu_0, mul_one, lq1DMat_apply]
    have hbv :
        ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1)) = lq1DMat (-1) := by
      apply fin1_mat_ext
      rw [ddpBetaV_apply, mul_fin1, hQuu_inv, lq1DMat_apply, transpose_apply,
        hQvu_0, mul_one, lq1DMat_apply]
    have htrue_entry :
        ddpNegDotVxv (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1)) (ddpQuu (lq1DMat 1))
          (ddpQvx (lq1DMat 1) (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1))
          (ddpBetaX (ddpQuu (lq1DMat 1)) (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1)))
          (ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1))) 0 0 = 0 := by
      simp [ddpNegDotVxv_apply, ddpQvx_apply, ddpQxu_apply, ddpQvu_apply, ddpQuu_apply,
        lq1DMat_apply, mul_fin1, hbx, hbv]
    have hbad_entry :
        ((ddpQvx (lq1DMat 1) (lq1DMat 1))ᵀ +
          ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1) *
            ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1)) +
          (Matrix.replicateCol (Fin 1)
            (ddpBetaU (ddpQuu (lq1DMat 1)) (ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0))))ᵀ *
            ddpQuu (lq1DMat 1) *
            ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1))) 0 0 = 1 := by
      simp [ddpQvx_apply, ddpQxu_apply, ddpQuu_apply, lq1DMat_apply, lq1DVec_apply,
        mul_fin1, hbu, hbv]
    refine ⟨fun h => ?_, lq1DVec 1, lq1DVec 1, fun heq => ?_⟩
    · have h0 := congr_fun (congr_fun h 0) 0
      linarith [htrue_entry, hbad_entry]
    · have hQuu_symm : (ddpQuu (lq1DMat 1)).IsSymm :=
        isHermitian_iff_isSymm.mp hQuu.isHermitian
      have hsubst := ddpQuadModel_subst_eq (1 / 2 : ℝ)
        (ddpQx (lq1DVec 0) (lq1DMat 1) (lq1DVec 0))
        (ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0))
        (ddpQxx (lq1DMat 0) (lq1DMat 1) (lq1DMat 1))
        (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1))
        hQuu_symm
        (ddpQvx (lq1DMat 1) (lq1DMat 1))
        (ddpQvu (lq1DMat 1) (lq1DMat 1))
        (ddpBetaU (ddpQuu (lq1DMat 1)) (ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0)))
        (ddpBetaX (ddpQuu (lq1DMat 1)) (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1)))
        (ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1)))
        (lq1DVec 1) (lq1DVec 1)
      have hdot_true :
          lq1DVec 1 ⬝ᵥ (ddpNegDotVxv (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1))
            (ddpQuu (lq1DMat 1)) (ddpQvx (lq1DMat 1) (lq1DMat 1))
            (ddpQvu (lq1DMat 1) (lq1DMat 1))
            (ddpBetaX (ddpQuu (lq1DMat 1)) (ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1)))
            (ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1))) *ᵥ
            lq1DVec 1) = 0 := by
        rw [dotProduct_fin1, mulVec_fin1, htrue_entry, lq1DVec_apply, zero_mul, mul_zero]
      have hdot_bad :
          lq1DVec 1 ⬝ᵥ (((ddpQvx (lq1DMat 1) (lq1DMat 1))ᵀ +
            ddpQxu (lq1DMat 0) (lq1DMat 1) (lq1DMat 1) *
              ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1)) +
            (Matrix.replicateCol (Fin 1)
              (ddpBetaU (ddpQuu (lq1DMat 1)) (ddpQu (lq1DVec 1) (lq1DMat 1) (lq1DVec 0))))ᵀ *
              ddpQuu (lq1DMat 1) *
              ddpBetaV (ddpQuu (lq1DMat 1)) (ddpQvu (lq1DMat 1) (lq1DMat 1))) *ᵥ
            lq1DVec 1) = 1 := by
        rw [dotProduct_fin1, mulVec_fin1, hbad_entry, lq1DVec_apply, mul_one, mul_one]
      linarith [hsubst, heq, hdot_true, hdot_bad]

end MultiplierStepAnd1DLQ

end PaperLib.Optimization
