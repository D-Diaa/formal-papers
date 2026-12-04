module

public import PaperLib.Optimization.FirstOrder.SmoothedDualityGap
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Accelerated Primal-Dual Hybrid Gradient Epoch and Ergodic Gap Decay

Single-epoch accelerated primal-dual hybrid gradient (APDHG) iteration, bilinear momentum
telescoping, iterate containment, and `O(1 / K)` proximal-smoothed duality gap decay for convex
equality-constrained quadratic programs over finite index types `ι` and `κ`:
$$\min_{x \in \mathbb{R}^\iota} \; \tfrac{1}{2} \langle x, Q x \rangle + \langle c, x \rangle
\qquad \text{subject to} \qquad A x = b.$$

1. **Accelerated PDHG state, schedules, and epoch operator**:
   `Optimization.APDHGState`, reciprocal averaging schedule `Optimization.apdhgBeta`, momentum
   schedule `Optimization.apdhgTheta`, step-size schedules `Optimization.apdhgEta` and
   `Optimization.apdhgTau` following Chen, Lan, and Ouyang, inner step `Optimization.apdhgInnerStep`
   and trajectory `Optimization.apdhgInnerIter`, and single `K`-step epoch operator
   `Optimization.apdhgEpoch`.
2. **Ergodic Lagrangian telescoping, iterate boundedness, and smoothed-gap decay**:
   exact Lyapunov telescoping bound `Optimization.apdhg_ergodic_gap_le`, uniform distance bounds
   `Optimization.norm_apdhgInnerIter_sub_le`, `Optimization.norm_apdhgEpoch_sub_le`, and
   `Optimization.norm_apdhgEpoch_sub_init_le` around any saddle point, and the `O(1 / K)`
   proximal-smoothed duality gap bound `Optimization.qpSmoothedGap_apdhgEpoch_le`.
3. **Concrete `Fin 2` witnesses**:
   non-vacuous epoch witness `Optimization.exists_apdhgEpoch_witness_fin2` and averaging-weight
   sharpness witness `Optimization.exists_nonconvex_beta_step_norm_gt` showing `(apdhgBeta 1)⁻¹`
   preserves convex sets whereas `apdhgBeta 1` leaves the unit ball and `[0, 1]²`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Optimization.APDHGState`, `Optimization.apdhgBeta`, `Optimization.apdhgTheta`,
  `Optimization.apdhgEta`, `Optimization.apdhgTau`, `Optimization.apdhgInnerStep`,
  `Optimization.apdhgInnerIter`, `Optimization.apdhgEpoch`.
- `Optimization.apdhg_ergodic_gap_le`, `Optimization.norm_apdhgInnerIter_sub_le`,
  `Optimization.norm_apdhgEpoch_sub_le`, `Optimization.norm_apdhgEpoch_sub_init_le`,
  `Optimization.qpSmoothedGap_apdhgEpoch_le`.
- `Optimization.exists_apdhgEpoch_witness_fin2`,
  `Optimization.exists_nonconvex_beta_step_norm_gt`.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace Optimization

/-! ### Accelerated PDHG State, Schedules, and Single Epoch Operator -/

/-- Inner-loop state of accelerated PDHG carrying primal iterate `x`, previous primal iterate
`xPrev`, ergodic primal average `xBar`, dual iterate `y`, and ergodic dual average `yBar`. -/
@[ext]
structure APDHGState (ι κ : Type*) where
  /-- Current primal iterate $x_k$. -/
  x : EuclideanSpace ℝ ι
  /-- Previous primal iterate $x_{k - 1}$ (initialized to $x_0$ at $k = 0$). -/
  xPrev : EuclideanSpace ℝ ι
  /-- Ergodic primal average $\bar{x}_k$. -/
  xBar : EuclideanSpace ℝ ι
  /-- Current dual iterate $y_k$. -/
  y : EuclideanSpace ℝ κ
  /-- Ergodic dual average $\bar{y}_k$. -/
  yBar : EuclideanSpace ℝ κ

/-- Reciprocal averaging parameter $\beta_k = (k + 2) / 2$ of accelerated PDHG; the convex
averaging weight at inner step $k$ is $\beta_k^{-1} = 2 / (k + 2)$. -/
def apdhgBeta (k : ℕ) : ℝ := ((k : ℝ) + 2) / 2

/-- Defining formula for `Optimization.apdhgBeta`. -/
theorem apdhgBeta_def (k : ℕ) : apdhgBeta k = ((k : ℝ) + 2) / 2 := by rfl

/-- Strict positivity of `Optimization.apdhgBeta`. -/
theorem apdhgBeta_pos (k : ℕ) : 0 < apdhgBeta k := by
  rw [apdhgBeta_def]; positivity

/-- Inverse identity `(apdhgBeta k)⁻¹ = 2 / ((k : ℝ) + 2)` giving the convex combination weight. -/
theorem inv_apdhgBeta (k : ℕ) : (apdhgBeta k)⁻¹ = 2 / ((k : ℝ) + 2) := by
  rw [apdhgBeta_def, inv_div]

/-- Extrapolation momentum coefficient $\theta_k = k / (k + 1)$ of accelerated PDHG. -/
def apdhgTheta (k : ℕ) : ℝ := (k : ℝ) / ((k : ℝ) + 1)

/-- Defining formula for `Optimization.apdhgTheta`. -/
theorem apdhgTheta_def (k : ℕ) : apdhgTheta k = (k : ℝ) / ((k : ℝ) + 1) := by rfl

@[simp, grind =]
theorem apdhgTheta_zero : apdhgTheta 0 = 0 := by
  simp [apdhgTheta_def]

section InnerProductHelpers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma dotProduct_mulVec_nonneg_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  simpa using hQ.dotProduct_mulVec_nonneg v

private lemma dotProduct_mulVec_transpose_eq (A : Matrix κ ι ℝ) (y : κ → ℝ) (x : ι → ℝ) :
    y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

private lemma euclidean_inner_eq_dotProduct {α : Type*} [Fintype α]
    (u v : EuclideanSpace ℝ α) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  exact dotProduct_comm v.ofLp u.ofLp

private lemma inner_sub_three_point {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v w : E) :
    ⟪u - v, v - w⟫_ℝ = (1 / 2 : ℝ) * (‖u - w‖ ^ 2 - ‖v - w‖ ^ 2 - ‖v - u‖ ^ 2) := by
  have h : u - w = (u - v) + (v - w) := by abel
  have hns := @norm_add_sq_real E _ _ (u - v) (v - w)
  rw [← h, norm_sub_rev u v] at hns
  linarith

private lemma inner_symm_adjoint (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    ⟪(EuclideanSpace.equiv ι ℝ).symm (Aᵀ *ᵥ y.ofLp), x⟫_ℝ =
      ⟪y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ x.ofLp)⟫_ℝ := by
  rw [euclidean_inner_eq_dotProduct, euclidean_inner_eq_dotProduct]
  exact (dotProduct_mulVec_transpose_eq A y.ofLp x.ofLp).symm

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E]
    (u v w : E) : ‖u - v‖ ^ 2 ≤ 2 * ‖u - w‖ ^ 2 + 2 * ‖v - w‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖u - w‖ + ‖v - w‖ := by
    have : u - v = (u - w) - (v - w) := by abel
    rw [this]; exact norm_sub_le _ _
  have hsq1 : ‖u - v‖ ^ 2 ≤ (‖u - w‖ + ‖v - w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : 0 ≤ (‖u - w‖ - ‖v - w‖) ^ 2 := sq_nonneg _
  linarith

end InnerProductHelpers

section APDHGAlgorithm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Primal step size $\eta_k = (k + 1) / (2 (\|Q\|_2 + K \|A\|_2))$ at inner step `k` of an epoch
of length `K`. -/
def apdhgEta (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (K k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / (2 * (‖Q‖ + (K : ℝ) * ‖A‖))

/-- Defining formula for `Optimization.apdhgEta`. -/
theorem apdhgEta_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (K k : ℕ) :
    apdhgEta Q A K k = ((k : ℝ) + 1) / (2 * (‖Q‖ + (K : ℝ) * ‖A‖)) := by rfl

/-- Dual step size $\tau_k = (k + 1) / (2 K \|A\|_2)$ at inner step `k` of an epoch of length
`K`. -/
def apdhgTau (A : Matrix κ ι ℝ) (K k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / (2 * (K : ℝ) * ‖A‖)

/-- Defining formula for `Optimization.apdhgTau`. -/
theorem apdhgTau_def (A : Matrix κ ι ℝ) (K k : ℕ) :
    apdhgTau A K k = ((k : ℝ) + 1) / (2 * (K : ℝ) * ‖A‖) := by rfl

/-- Single inner iteration of accelerated PDHG on an equality-constrained QP at step `k` of an
epoch of length `K`. -/
def apdhgInnerStep (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K k : ℕ) (s : APDHGState ι κ) : APDHGState ι κ :=
  let w : ℝ := 2 / ((k : ℝ) + 2)
  let xExtrap := s.x + apdhgTheta k • (s.x - s.xPrev)
  let yNext := s.y + apdhgTau A K k • (b - (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp))
  let xMd := (1 - w) • s.xBar + w • s.x
  let gradX := (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ xMd.ofLp + c.ofLp - Aᵀ *ᵥ yNext.ofLp)
  let xNext := s.x - apdhgEta Q A K k • gradX
  let xBarNext := (1 - w) • s.xBar + w • xNext
  let yBarNext := (1 - w) • s.yBar + w • yNext
  { x := xNext, xPrev := s.x, xBar := xBarNext, y := yNext, yBar := yBarNext }

/-- Defining formula for `Optimization.apdhgInnerStep`. -/
theorem apdhgInnerStep_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K k : ℕ) (s : APDHGState ι κ) :
    apdhgInnerStep Q c A b K k s =
      let w : ℝ := 2 / ((k : ℝ) + 2)
      let xExtrap := s.x + apdhgTheta k • (s.x - s.xPrev)
      let yNext :=
        s.y + apdhgTau A K k • (b - (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp))
      let xMd := (1 - w) • s.xBar + w • s.x
      let gradX := (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ xMd.ofLp + c.ofLp - Aᵀ *ᵥ yNext.ofLp)
      let xNext := s.x - apdhgEta Q A K k • gradX
      let xBarNext := (1 - w) • s.xBar + w • xNext
      let yBarNext := (1 - w) • s.yBar + w • yNext
      { x := xNext, xPrev := s.x, xBar := xBarNext, y := yNext, yBar := yBarNext } := by
  rfl

@[simp, grind =]
theorem apdhgInnerStep_xPrev (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K k : ℕ) (s : APDHGState ι κ) :
    (apdhgInnerStep Q c A b K k s).xPrev = s.x := by
  rfl

/-- Inner trajectory of accelerated PDHG initialized at primal-dual pair `z₀`. -/
def apdhgInnerIter (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) : ℕ → APDHGState ι κ
  | 0 => { x := z₀.fst, xPrev := z₀.fst, xBar := z₀.fst, y := z₀.snd, yBar := z₀.snd }
  | k + 1 => apdhgInnerStep Q c A b K k (apdhgInnerIter Q c A b K z₀ k)

@[simp, grind =]
theorem apdhgInnerIter_zero (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    apdhgInnerIter Q c A b K z₀ 0 =
      { x := z₀.fst, xPrev := z₀.fst, xBar := z₀.fst, y := z₀.snd, yBar := z₀.snd } := by
  rfl

@[simp, grind =]
theorem apdhgInnerIter_succ (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K k : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    apdhgInnerIter Q c A b K z₀ (k + 1) =
      apdhgInnerStep Q c A b K k (apdhgInnerIter Q c A b K z₀ k) := by
  rfl

/-- Single `K`-step epoch of accelerated PDHG returning the ergodic primal-dual average
`(xBar_K, yBar_K)` in `WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
def apdhgEpoch (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  WithLp.toLp 2 ((apdhgInnerIter Q c A b K z₀ K).xBar, (apdhgInnerIter Q c A b K z₀ K).yBar)

/-- Defining formula for `Optimization.apdhgEpoch`. -/
theorem apdhgEpoch_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    apdhgEpoch Q c A b K z₀ =
      WithLp.toLp 2
        ((apdhgInnerIter Q c A b K z₀ K).xBar, (apdhgInnerIter Q c A b K z₀ K).yBar) := by
  rfl

@[simp, grind =]
theorem apdhgEpoch_zero (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    apdhgEpoch Q c A b 0 z₀ = z₀ := by
  rfl

/-! ### Private Telescoping and Lyapunov Helpers -/

private lemma abs_inner_mulVec_le (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ)
    (v : EuclideanSpace ℝ ι) :
    |⟪u, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ v.ofLp)⟫_ℝ| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  calc |⟪u, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ v.ofLp)⟫_ℝ|
      ≤ ‖u‖ * ‖(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ v.ofLp)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec A v) (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

private lemma abs_inner_mulVec_le_sq (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ)
    (v : EuclideanSpace ℝ ι) {m : ℝ} (hm : 0 ≤ m) :
    m * |⟪u, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ v.ofLp)⟫_ℝ| ≤
      (m * ‖A‖ / 2) * ‖u‖ ^ 2 + (m * ‖A‖ / 2) * ‖v‖ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (abs_inner_mulVec_le A u v) hm
  have hA : 0 ≤ ‖A‖ := norm_nonneg A
  have hsq : 0 ≤ m * ‖A‖ * (‖u‖ - ‖v‖) ^ 2 := by positivity
  nlinarith

private lemma qpObj_smooth_convex_step {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c xBar x xNext xHat : EuclideanSpace ℝ ι) (k : ℕ) :
    let w : ℝ := 2 / ((k : ℝ) + 2)
    let xMd : EuclideanSpace ℝ ι := (1 - w) • xBar + w • x
    let xBarNext : EuclideanSpace ℝ ι := (1 - w) • xBar + w • xNext
    let gradF : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ xMd.ofLp + c.ofLp)
    (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
        (qpObj Q c.ofLp xBarNext.ofLp - qpObj Q c.ofLp xHat.ofLp) -
      ((k : ℝ) * ((k : ℝ) + 1) / 2) *
        (qpObj Q c.ofLp xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) ≤
      ((k : ℝ) + 1) * ⟪gradF, xNext - xHat⟫_ℝ + ‖Q‖ * ‖xNext - x‖ ^ 2 := by
  have hSymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  intro w xMd xBarNext gradF
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hw_pos : 0 ≤ w := by dsimp [w]; positivity
  have h1w_nonneg : 0 ≤ 1 - w := by
    have : 1 - w = (k : ℝ) / ((k : ℝ) + 2) := by dsimp [w]; field_simp [hk2.ne']; ring
    rw [this]; positivity
  have hstep_diff : xBarNext - xMd = w • (xNext - x) := by
    dsimp [xBarNext, xMd]; module
  have hsmooth : qpObj Q c.ofLp xBarNext.ofLp ≤
      qpObj Q c.ofLp xMd.ofLp + w * ⟪gradF, xNext - x⟫_ℝ +
        (w ^ 2 / 2) * ‖Q‖ * ‖xNext - x‖ ^ 2 := by
    have hadd := qpObj_add hSymm c.ofLp xMd.ofLp (xBarNext - xMd).ofLp
    have heq : xMd.ofLp + (xBarNext - xMd).ofLp = xBarNext.ofLp := add_sub_cancel _ _
    rw [heq] at hadd
    have hlin : (c.ofLp + Q *ᵥ xMd.ofLp) ⬝ᵥ (xBarNext - xMd).ofLp =
        w * ⟪gradF, xNext - x⟫_ℝ := by
      rw [hstep_diff, euclidean_inner_eq_dotProduct]
      change (c.ofLp + Q *ᵥ xMd.ofLp) ⬝ᵥ (w • (xNext - x).ofLp) =
        w * ((Q *ᵥ xMd.ofLp + c.ofLp) ⬝ᵥ (xNext - x).ofLp)
      rw [dotProduct_smul, smul_eq_mul, add_comm c.ofLp]
    have hquad : (xBarNext - xMd).ofLp ⬝ᵥ (Q *ᵥ (xBarNext - xMd).ofLp) ≤
        w ^ 2 * (‖Q‖ * ‖xNext - x‖ ^ 2) := by
      rw [hstep_diff]
      change (w • (xNext - x).ofLp) ⬝ᵥ (Q *ᵥ (w • (xNext - x).ofLp)) ≤ _
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hinner : (xNext - x).ofLp ⬝ᵥ (Q *ᵥ (xNext - x).ofLp) ≤ ‖Q‖ * ‖xNext - x‖ ^ 2 := by
        have h1 : (xNext - x).ofLp ⬝ᵥ (Q *ᵥ (xNext - x).ofLp) =
            ⟪xNext - x, (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ (xNext - x).ofLp)⟫_ℝ := by
          rw [euclidean_inner_eq_dotProduct]; rfl
        rw [h1]
        calc ⟪xNext - x, (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ (xNext - x).ofLp)⟫_ℝ
            ≤ ‖xNext - x‖ * ‖(EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ (xNext - x).ofLp)‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖xNext - x‖ * (‖Q‖ * ‖xNext - x‖) :=
              mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Q (xNext - x)) (norm_nonneg _)
          _ = ‖Q‖ * ‖xNext - x‖ ^ 2 := by ring
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      calc w * (w * ((xNext - x).ofLp ⬝ᵥ (Q *ᵥ (xNext - x).ofLp)))
          = w ^ 2 * ((xNext - x).ofLp ⬝ᵥ (Q *ᵥ (xNext - x).ofLp)) := by ring
        _ ≤ w ^ 2 * (‖Q‖ * ‖xNext - x‖ ^ 2) := mul_le_mul_of_nonneg_left hinner hw2
    linarith
  have hconv_bar : qpObj Q c.ofLp xMd.ofLp ≤
      qpObj Q c.ofLp xBar.ofLp + ⟪gradF, xMd - xBar⟫_ℝ := by
    have hsub := qpObj_sub_eq hSymm c.ofLp xMd.ofLp xBar.ofLp
    have hpsd := dotProduct_mulVec_nonneg_of_posSemidef hQ (xBar.ofLp - xMd.ofLp)
    have hlin : (c.ofLp + Q *ᵥ xMd.ofLp) ⬝ᵥ (xBar.ofLp - xMd.ofLp) =
        -⟪gradF, xMd - xBar⟫_ℝ := by
      rw [euclidean_inner_eq_dotProduct]
      change (c.ofLp + Q *ᵥ xMd.ofLp) ⬝ᵥ (xBar.ofLp - xMd.ofLp) =
        -((Q *ᵥ xMd.ofLp + c.ofLp) ⬝ᵥ (xMd.ofLp - xBar.ofLp))
      rw [add_comm c.ofLp, ← dotProduct_neg]
      congr 1; abel
    linarith
  have hconv_hat : qpObj Q c.ofLp xMd.ofLp ≤
      qpObj Q c.ofLp xHat.ofLp + ⟪gradF, xMd - xHat⟫_ℝ := by
    have hsub := qpObj_sub_eq hSymm c.ofLp xMd.ofLp xHat.ofLp
    have hpsd := dotProduct_mulVec_nonneg_of_posSemidef hQ (xHat.ofLp - xMd.ofLp)
    have hlin : (c.ofLp + Q *ᵥ xMd.ofLp) ⬝ᵥ (xHat.ofLp - xMd.ofLp) =
        -⟪gradF, xMd - xHat⟫_ℝ := by
      rw [euclidean_inner_eq_dotProduct]
      change (c.ofLp + Q *ᵥ xMd.ofLp) ⬝ᵥ (xHat.ofLp - xMd.ofLp) =
        -((Q *ᵥ xMd.ofLp + c.ofLp) ⬝ᵥ (xMd.ofLp - xHat.ofLp))
      rw [add_comm c.ofLp, ← dotProduct_neg]
      congr 1; abel
    linarith
  have hcomb_vec : (1 - w) • (xMd - xBar) + w • (xMd - xHat) + w • (xNext - x) =
      w • (xNext - xHat) := by
    dsimp [xMd]; module
  have hcomb_inner : (1 - w) * ⟪gradF, xMd - xBar⟫_ℝ + w * ⟪gradF, xMd - xHat⟫_ℝ +
      w * ⟪gradF, xNext - x⟫_ℝ = w * ⟪gradF, xNext - xHat⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← real_inner_smul_right,
      ← real_inner_smul_right, ← inner_add_right, ← inner_add_right, hcomb_vec]
  have hmd_bound : qpObj Q c.ofLp xMd.ofLp ≤
      (1 - w) * qpObj Q c.ofLp xBar.ofLp + w * qpObj Q c.ofLp xHat.ofLp +
        (1 - w) * ⟪gradF, xMd - xBar⟫_ℝ + w * ⟪gradF, xMd - xHat⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hconv_bar h1w_nonneg
    have h2 := mul_le_mul_of_nonneg_left hconv_hat hw_pos
    linarith
  have hstep_f : qpObj Q c.ofLp xBarNext.ofLp - qpObj Q c.ofLp xHat.ofLp ≤
      (1 - w) * (qpObj Q c.ofLp xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) +
        w * ⟪gradF, xNext - xHat⟫_ℝ + (w ^ 2 / 2) * ‖Q‖ * ‖xNext - x‖ ^ 2 := by
    linarith
  let Γnext : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2
  have hΓ_nonneg : 0 ≤ Γnext := by dsimp [Γnext]; positivity
  have hmul := mul_le_mul_of_nonneg_left hstep_f hΓ_nonneg
  have hΓ1 : Γnext * (1 - w) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    dsimp [Γnext, w]; field_simp [hk2.ne']; ring
  have hΓw : Γnext * w = (k : ℝ) + 1 := by
    dsimp [Γnext, w]; field_simp [hk2.ne']
  have hΓw2 : Γnext * (w ^ 2 / 2) ≤ 1 := by
    have heq : Γnext * (w ^ 2 / 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      dsimp [Γnext, w]; field_simp [hk2.ne']
    rw [heq, div_le_one hk2]
    linarith
  have hQnorm_nonneg : 0 ≤ ‖Q‖ * ‖xNext - x‖ ^ 2 := by positivity
  have hquad_le : Γnext * ((w ^ 2 / 2) * ‖Q‖ * ‖xNext - x‖ ^ 2) ≤ ‖Q‖ * ‖xNext - x‖ ^ 2 := by
    calc Γnext * ((w ^ 2 / 2) * ‖Q‖ * ‖xNext - x‖ ^ 2)
        = (Γnext * (w ^ 2 / 2)) * (‖Q‖ * ‖xNext - x‖ ^ 2) := by ring
      _ ≤ 1 * (‖Q‖ * ‖xNext - x‖ ^ 2) := mul_le_mul_of_nonneg_right hΓw2 hQnorm_nonneg
      _ = ‖Q‖ * ‖xNext - x‖ ^ 2 := one_mul _
  calc Γnext * (qpObj Q c.ofLp xBarNext.ofLp - qpObj Q c.ofLp xHat.ofLp) -
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * (qpObj Q c.ofLp xBar.ofLp - qpObj Q c.ofLp xHat.ofLp)
      ≤ Γnext * ((1 - w) * (qpObj Q c.ofLp xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) +
          w * ⟪gradF, xNext - xHat⟫_ℝ + (w ^ 2 / 2) * ‖Q‖ * ‖xNext - x‖ ^ 2) -
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * (qpObj Q c.ofLp xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) := by
          linarith
    _ = (Γnext * w) * ⟪gradF, xNext - xHat⟫_ℝ +
          Γnext * ((w ^ 2 / 2) * ‖Q‖ * ‖xNext - x‖ ^ 2) := by
          rw [← hΓ1]; ring
    _ ≤ ((k : ℝ) + 1) * ⟪gradF, xNext - xHat⟫_ℝ + ‖Q‖ * ‖xNext - x‖ ^ 2 := by
          rw [hΓw]; linarith

private def apdhgLyapunov (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (K : ℕ) (xHat : EuclideanSpace ℝ ι) (yHat : EuclideanSpace ℝ κ)
    (t : ℕ) (s : APDHGState ι κ) : ℝ :=
  (((t : ℝ) * ((t : ℝ) + 1)) / 2) *
      (qpEqLagrangian Q c A b s.xBar yHat - qpEqLagrangian Q c A b xHat s.yBar) +
    ((2 * (‖Q‖ + (K : ℝ) * ‖A‖)) / 2) * ‖s.x - xHat‖ ^ 2 +
    ((2 * (K : ℝ) * ‖A‖) / 2) * ‖s.y - yHat‖ ^ 2 -
    (t : ℝ) * ⟪s.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ +
    ((K : ℝ) * ‖A‖ / 2) * ‖s.x - s.xPrev‖ ^ 2

private lemma apdhgLyapunov_step_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) {A : Matrix κ ι ℝ} (hA : 0 < ‖A‖) (b : EuclideanSpace ℝ κ)
    {K : ℕ} (hK : 1 ≤ K) (xHat : EuclideanSpace ℝ ι) (yHat : EuclideanSpace ℝ κ)
    {k : ℕ} (hk : k ≤ K) (s : APDHGState ι κ) :
    apdhgLyapunov Q c A b K xHat yHat (k + 1) (apdhgInnerStep Q c A b K k s) ≤
      apdhgLyapunov Q c A b K xHat yHat k s := by
  let s' := apdhgInnerStep Q c A b K k s
  let Mx : ℝ := 2 * (‖Q‖ + (K : ℝ) * ‖A‖)
  let My : ℝ := 2 * (K : ℝ) * ‖A‖
  let w : ℝ := 2 / ((k : ℝ) + 2)
  let xExtrap : EuclideanSpace ℝ ι := s.x + apdhgTheta k • (s.x - s.xPrev)
  let xMd : EuclideanSpace ℝ ι := (1 - w) • s.xBar + w • s.x
  let gradF : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ xMd.ofLp + c.ofLp)
  let gradX : EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ xMd.ofLp + c.ofLp - Aᵀ *ᵥ s'.y.ofLp)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hQ_nonneg : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hMx_pos : 0 < Mx := by dsimp [Mx]; positivity
  have hMy_pos : 0 < My := by dsimp [My]; positivity
  have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
  have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
  let Γ : ℝ := (k : ℝ) * ((k : ℝ) + 1) / 2
  let Γ' : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2
  have hΓ1 : Γ' * (1 - w) = Γ := by dsimp [Γ', Γ, w]; field_simp [hk2_pos.ne']; ring
  have hΓw : Γ' * w = (k : ℝ) + 1 := by dsimp [Γ', w]; field_simp [hk2_pos.ne']
  have hf_step := qpObj_smooth_convex_step hQ c s.xBar s.x s'.x xHat k
  have hAx_step :
      Γ' * (-⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.xBar.ofLp) - b⟫_ℝ) -
        Γ * (-⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b⟫_ℝ) =
      -((k : ℝ) + 1) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ := by
    have hbar : (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.xBar.ofLp) - b =
        (1 - w) • ((EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b) +
          w • ((EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b) := by
      ext j
      change (A *ᵥ ((1 - w) • s.xBar + w • s'.x).ofLp) j - b.ofLp j =
        (1 - w) * ((A *ᵥ s.xBar.ofLp) j - b.ofLp j) +
          w * ((A *ᵥ s'.x.ofLp) j - b.ofLp j)
      have hm : ((1 - w) • s.xBar + w • s'.x).ofLp = (1 - w) • s.xBar.ofLp + w • s'.x.ofLp := rfl
      rw [hm, mulVec_add, mulVec_smul, mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hbar, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc Γ' * -((1 - w) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b⟫_ℝ +
            w * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ) -
          Γ * -⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b⟫_ℝ
        = -(Γ' * (1 - w) - Γ) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b⟫_ℝ -
            (Γ' * w) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ := by ring
      _ = -((k : ℝ) + 1) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ := by
            rw [hΓ1, hΓw]; ring
  have hAy_step :
      Γ' * ⟪s'.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ -
        Γ * ⟪s.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ =
      ((k : ℝ) + 1) * ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ := by
    have hybar : s'.yBar = (1 - w) • s.yBar + w • s'.y := rfl
    rw [hybar, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc Γ' * ((1 - w) * ⟪s.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ +
            w * ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ) -
          Γ * ⟪s.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ
        = (Γ' * (1 - w) - Γ) * ⟪s.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ +
            (Γ' * w) * ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ := by ring
      _ = ((k : ℝ) + 1) * ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ := by
            rw [hΓ1, hΓw]; ring
  have hprimal_3pt :
      ((k : ℝ) + 1) * ⟪gradX, s'.x - xHat⟫_ℝ =
        (Mx / 2) * (‖s.x - xHat‖ ^ 2 - ‖s'.x - xHat‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) := by
    have hx_upd : ((k : ℝ) + 1) • gradX = Mx • (s.x - s'.x) := by
      have h1 : s.x - s'.x = apdhgEta Q A K k • gradX := by
        change s.x - (s.x - apdhgEta Q A K k • gradX) = _
        abel
      rw [h1, smul_smul]
      congr 1
      dsimp [apdhgEta, Mx]
      field_simp [hMx_pos.ne']
    rw [← real_inner_smul_left, hx_upd, real_inner_smul_left, inner_sub_three_point]
    ring
  have hdual_3pt :
      ((k : ℝ) + 1) *
        ⟪(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b, s'.y - yHat⟫_ℝ =
        (My / 2) * (‖s.y - yHat‖ ^ 2 - ‖s'.y - yHat‖ ^ 2 - ‖s'.y - s.y‖ ^ 2) := by
    have hy_upd :
        ((k : ℝ) + 1) • ((EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b) =
          My • (s.y - s'.y) := by
      have h1 : s.y - s'.y =
          apdhgTau A K k • ((EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b) := by
        change s.y - (s.y + apdhgTau A K k •
          (b - (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp))) = _
        module
      rw [h1, smul_smul]
      congr 1
      dsimp [apdhgTau, My]
      field_simp [hMy_pos.ne']
    rw [← real_inner_smul_left, hy_upd, real_inner_smul_left, inner_sub_three_point]
    ring
  have hgrad_split : gradF - gradX = (EuclideanSpace.equiv ι ℝ).symm (Aᵀ *ᵥ s'.y.ofLp) := by
    ext i
    change (Q *ᵥ xMd.ofLp + c.ofLp) i - (Q *ᵥ xMd.ofLp + c.ofLp - Aᵀ *ᵥ s'.y.ofLp) i =
      (Aᵀ *ᵥ s'.y.ofLp) i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hlin_decomp :
      ⟪gradF, s'.x - xHat⟫_ℝ -
        ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ +
        ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ =
      ⟪gradX, s'.x - xHat⟫_ℝ +
        ⟪(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b, s'.y - yHat⟫_ℝ -
        ⟪s'.y - yHat,
          (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp)⟫_ℝ := by
    have hadj : ⟪gradF - gradX, s'.x - xHat⟫_ℝ =
        ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp)⟫_ℝ -
          ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp)⟫_ℝ := by
      rw [hgrad_split, inner_symm_adjoint]
      have hsub : (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - xHat).ofLp) =
          (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) -
            (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) := by
        ext j; change (A *ᵥ (s'.x.ofLp - xHat.ofLp)) j = _; rw [mulVec_sub]; rfl
      rw [hsub, inner_sub_right]
    have hfg : ⟪gradF, s'.x - xHat⟫_ℝ = ⟪gradX, s'.x - xHat⟫_ℝ + ⟪gradF - gradX, s'.x - xHat⟫_ℝ :=
      by rw [inner_sub_left]; ring
    have hex : (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp) =
        (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) -
          (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) := by
      ext j; change (A *ᵥ (xExtrap.ofLp - s'.x.ofLp)) j = _; rw [mulVec_sub]; rfl
    have hcomm :
        ⟪(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b, s'.y - yHat⟫_ℝ =
          ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b⟫_ℝ :=
      real_inner_comm _ _
    rw [hfg, hadj, hex, hcomm]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hextrap_diff :
      ((k : ℝ) + 1) • (xExtrap - s'.x) =
        (k : ℝ) • (s.x - s.xPrev) - ((k : ℝ) + 1) • (s'.x - s.x) := by
    have htheta : ((k : ℝ) + 1) * apdhgTheta k = (k : ℝ) := by
      dsimp [apdhgTheta]; field_simp [hk1_pos.ne']
    dsimp [xExtrap]
    rw [smul_sub, smul_add, smul_smul, htheta]
    module
  have hbilin_tel :
      -((k : ℝ) + 1) *
        ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp)⟫_ℝ =
      ((k : ℝ) + 1) *
          ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s'.xPrev).ofLp)⟫_ℝ -
        (k : ℝ) *
          ⟪s.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ -
        (k : ℝ) *
          ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ := by
    have hmap : ((k : ℝ) + 1) •
        (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp) =
        (k : ℝ) • (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp) -
          ((k : ℝ) + 1) • (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s.x).ofLp) := by
      ext j
      change (((k : ℝ) + 1) * (A *ᵥ (xExtrap - s'.x).ofLp) j) =
        (k : ℝ) * (A *ᵥ (s.x - s.xPrev).ofLp) j -
          ((k : ℝ) + 1) * (A *ᵥ (s'.x - s.x).ofLp) j
      have h1 : ((k : ℝ) + 1) • (A *ᵥ (xExtrap - s'.x).ofLp) =
          A *ᵥ (((k : ℝ) + 1) • (xExtrap - s'.x)).ofLp := (mulVec_smul _ _ _).symm
      rw [show ((k : ℝ) + 1) * (A *ᵥ (xExtrap - s'.x).ofLp) j =
          (((k : ℝ) + 1) • (A *ᵥ (xExtrap - s'.x).ofLp)) j from rfl, h1, hextrap_diff]
      change (A *ᵥ ((k : ℝ) • (s.x - s.xPrev).ofLp - ((k : ℝ) + 1) • (s'.x - s.x).ofLp)) j = _
      rw [mulVec_sub, mulVec_smul, mulVec_smul]
      rfl
    have hxprev : s'.xPrev = s.x := rfl
    rw [hxprev]
    have hsplit_y : s'.y - yHat = (s.y - yHat) + (s'.y - s.y) := by abel
    calc -((k : ℝ) + 1) *
          ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp)⟫_ℝ
        = -⟪s'.y - yHat, ((k : ℝ) + 1) •
            (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp)⟫_ℝ := by
            rw [real_inner_smul_right]; ring
      _ = -⟪s'.y - yHat,
            (k : ℝ) • (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp) -
              ((k : ℝ) + 1) • (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s.x).ofLp)⟫_ℝ := by
            rw [hmap]
      _ = ((k : ℝ) + 1) *
            ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s.x).ofLp)⟫_ℝ -
          (k : ℝ) *
            ⟪(s.y - yHat) + (s'.y - s.y),
              (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ := by
            rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hsplit_y]
            ring
      _ = ((k : ℝ) + 1) *
            ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s.x).ofLp)⟫_ℝ -
          (k : ℝ) *
            ⟪s.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ -
          (k : ℝ) *
            ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ := by
            rw [inner_add_left]; ring
  have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  have hyoung :
      -(k : ℝ) * ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ ≤
        ((K : ℝ) * ‖A‖ / 2) * ‖s'.y - s.y‖ ^ 2 +
          ((K : ℝ) * ‖A‖ / 2) * ‖s.x - s.xPrev‖ ^ 2 := by
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hK_nonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    calc -(k : ℝ) *
          ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ
        ≤ (k : ℝ) *
          |⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ| := by
          have h := neg_le_abs
            ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ
          nlinarith
      _ ≤ (K : ℝ) *
          |⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ| :=
          mul_le_mul_of_nonneg_right hk_le_K (abs_nonneg _)
      _ ≤ ((K : ℝ) * ‖A‖ / 2) * ‖s'.y - s.y‖ ^ 2 +
          ((K : ℝ) * ‖A‖ / 2) * ‖s.x - s.xPrev‖ ^ 2 :=
          abs_inner_mulVec_le_sq A (s'.y - s.y) (s.x - s.xPrev) hK_nonneg
  have hL_diff :
      Γ' * (qpEqLagrangian Q c A b s'.xBar yHat - qpEqLagrangian Q c A b xHat s'.yBar) -
        Γ * (qpEqLagrangian Q c A b s.xBar yHat - qpEqLagrangian Q c A b xHat s.yBar) =
      (Γ' * (qpObj Q c.ofLp s'.xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) -
          Γ * (qpObj Q c.ofLp s.xBar.ofLp - qpObj Q c.ofLp xHat.ofLp)) +
        (Γ' * (-⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.xBar.ofLp) - b⟫_ℝ) -
          Γ * (-⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b⟫_ℝ)) +
        (Γ' * ⟪s'.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ -
          Γ * ⟪s.yBar, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ) := by
    simp only [qpEqLagrangian_apply]
    ring
  have hGamma_cast : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / 2 = Γ' := by
    dsimp [Γ']; push_cast; ring
  have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hlin_mul :
      ((k : ℝ) + 1) * ⟪gradF, s'.x - xHat⟫_ℝ -
        ((k : ℝ) + 1) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ +
        ((k : ℝ) + 1) * ⟪s'.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xHat.ofLp) - b⟫_ℝ =
      ((k : ℝ) + 1) * ⟪gradX, s'.x - xHat⟫_ℝ +
        ((k : ℝ) + 1) *
          ⟪(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b, s'.y - yHat⟫_ℝ -
        ((k : ℝ) + 1) *
          ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp)⟫_ℝ := by
    have hmul := congr_arg (((k : ℝ) + 1) * ·) hlin_decomp
    linarith [hmul]
  have hprimal_exp :
      ((k : ℝ) + 1) * ⟪gradX, s'.x - xHat⟫_ℝ =
        (Mx / 2) * ‖s.x - xHat‖ ^ 2 - (Mx / 2) * ‖s'.x - xHat‖ ^ 2 -
          (Mx / 2) * ‖s'.x - s.x‖ ^ 2 := by
    linarith [hprimal_3pt]
  have hdual_exp :
      ((k : ℝ) + 1) *
          ⟪(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ xExtrap.ofLp) - b, s'.y - yHat⟫_ℝ =
        (My / 2) * ‖s.y - yHat‖ ^ 2 - (My / 2) * ‖s'.y - yHat‖ ^ 2 -
          (My / 2) * ‖s'.y - s.y‖ ^ 2 := by
    linarith [hdual_3pt]
  have hMx_diff : ‖Q‖ - Mx / 2 ≤ -((K : ℝ) * ‖A‖ / 2) := by
    have hKA_nn : 0 ≤ (K : ℝ) * ‖A‖ := mul_nonneg hK_pos.le (norm_nonneg A)
    dsimp [Mx]
    linarith
  have hMx_cancel : (‖Q‖ - Mx / 2) * ‖s'.x - s.x‖ ^ 2 ≤
      (-((K : ℝ) * ‖A‖ / 2)) * ‖s'.x - s.x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hMx_diff (sq_nonneg _)
  have hMy_diff : (K : ℝ) * ‖A‖ / 2 - My / 2 ≤ 0 := by
    have hKA_nn : 0 ≤ (K : ℝ) * ‖A‖ := mul_nonneg hK_pos.le (norm_nonneg A)
    dsimp [My]
    linarith
  have hMy_cancel : ((K : ℝ) * ‖A‖ / 2 - My / 2) * ‖s'.y - s.y‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hMy_diff (sq_nonneg _)
  have hMx_cancel_lin : ‖Q‖ * ‖s'.x - s.x‖ ^ 2 - (Mx / 2) * ‖s'.x - s.x‖ ^ 2 ≤
      -((K : ℝ) * ‖A‖ / 2) * ‖s'.x - s.x‖ ^ 2 := by
    linarith [hMx_cancel]
  have hMy_cancel_lin :
      ((K : ℝ) * ‖A‖ / 2) * ‖s'.y - s.y‖ ^ 2 - (My / 2) * ‖s'.y - s.y‖ ^ 2 ≤ 0 := by
    linarith [hMy_cancel]
  have hf_step' :
      Γ' * (qpObj Q c.ofLp s'.xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) -
        Γ * (qpObj Q c.ofLp s.xBar.ofLp - qpObj Q c.ofLp xHat.ofLp) ≤
      ((k : ℝ) + 1) * ⟪gradF, s'.x - xHat⟫_ℝ + ‖Q‖ * ‖s'.x - s.x‖ ^ 2 := by
    have := hf_step
    dsimp only at this
    rwa [show (2 / ((k : ℝ) + 2)) = w from rfl,
      show (1 - w) • s.xBar + w • s.x = xMd from rfl,
      show (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ xMd.ofLp + c.ofLp) = gradF from rfl,
      show (1 - w) • s.xBar + w • s'.x = s'.xBar from rfl] at this
  have hxprev_norm : ‖s'.x - s'.xPrev‖ ^ 2 = ‖s'.x - s.x‖ ^ 2 := rfl
  dsimp only [apdhgLyapunov]
  rw [hGamma_cast, hk1_cast, hxprev_norm]
  change Γ' * (qpEqLagrangian Q c A b s'.xBar yHat - qpEqLagrangian Q c A b xHat s'.yBar) +
      (Mx / 2) * ‖s'.x - xHat‖ ^ 2 + (My / 2) * ‖s'.y - yHat‖ ^ 2 -
      ((k : ℝ) + 1) *
        ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s'.xPrev).ofLp)⟫_ℝ +
      ((K : ℝ) * ‖A‖ / 2) * ‖s'.x - s.x‖ ^ 2 ≤
    Γ * (qpEqLagrangian Q c A b s.xBar yHat - qpEqLagrangian Q c A b xHat s.yBar) +
      (Mx / 2) * ‖s.x - xHat‖ ^ 2 + (My / 2) * ‖s.y - yHat‖ ^ 2 -
      (k : ℝ) * ⟪s.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ +
      ((K : ℝ) * ‖A‖ / 2) * ‖s.x - s.xPrev‖ ^ 2
  have hAx_step' :
      Γ' * (-⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.xBar.ofLp) - b⟫_ℝ) -
        Γ * (-⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s.xBar.ofLp) - b⟫_ℝ) =
      -(((k : ℝ) + 1) * ⟪yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ s'.x.ofLp) - b⟫_ℝ) := by
    rw [hAx_step, neg_mul]
  have hbilin_tel' :
      -(((k : ℝ) + 1) *
        ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (xExtrap - s'.x).ofLp)⟫_ℝ) =
      ((k : ℝ) + 1) *
          ⟪s'.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s'.x - s'.xPrev).ofLp)⟫_ℝ -
        (k : ℝ) *
          ⟪s.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ -
        (k : ℝ) *
          ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ := by
    rw [← neg_mul]; exact hbilin_tel
  have hyoung' :
      -((k : ℝ) * ⟪s'.y - s.y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (s.x - s.xPrev).ofLp)⟫_ℝ) ≤
        ((K : ℝ) * ‖A‖ / 2) * ‖s'.y - s.y‖ ^ 2 +
          ((K : ℝ) * ‖A‖ / 2) * ‖s.x - s.xPrev‖ ^ 2 := by
    rw [← neg_mul]; exact hyoung
  have hMx_cancel_lin' : ‖Q‖ * ‖s'.x - s.x‖ ^ 2 - (Mx / 2) * ‖s'.x - s.x‖ ^ 2 ≤
      -(((K : ℝ) * ‖A‖ / 2) * ‖s'.x - s.x‖ ^ 2) := by
    rw [← neg_mul]; exact hMx_cancel_lin
  linarith only [hL_diff, hf_step', hAx_step', hAy_step, hlin_mul, hprimal_exp, hdual_exp,
    hbilin_tel', hyoung', hMx_cancel_lin', hMy_cancel_lin]

/-- Ergodic Lagrangian gap and iterate-distance bound for accelerated PDHG at any inner step
`t ≤ K` against an arbitrary test pair `(xHat, yHat)`. -/
theorem apdhg_ergodic_gap_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) {A : Matrix κ ι ℝ} (hA : 0 < ‖A‖) (b : EuclideanSpace ℝ κ)
    {K : ℕ} (hK : 1 ≤ K) (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    (xHat : EuclideanSpace ℝ ι) (yHat : EuclideanSpace ℝ κ) {t : ℕ} (ht : t ≤ K) :
    let st := apdhgInnerIter Q c A b K z₀ t
    let Mx : ℝ := 2 * (‖Q‖ + (K : ℝ) * ‖A‖)
    let My : ℝ := 2 * (K : ℝ) * ‖A‖
    ((t : ℝ) * ((t : ℝ) + 1) / 2) *
        (qpEqLagrangian Q c A b st.xBar yHat - qpEqLagrangian Q c A b xHat st.yBar) +
      (Mx / 4) * ‖st.x - xHat‖ ^ 2 + (My / 4) * ‖st.y - yHat‖ ^ 2 ≤
      (Mx / 2) * ‖z₀.fst - xHat‖ ^ 2 + (My / 2) * ‖z₀.snd - yHat‖ ^ 2 := by
  intro st Mx My
  have hmono : apdhgLyapunov Q c A b K xHat yHat t st ≤
      apdhgLyapunov Q c A b K xHat yHat 0 (apdhgInnerIter Q c A b K z₀ 0) := by
    dsimp [st]
    induction t with
    | zero => exact le_rfl
    | succ k ih =>
      have hkK : k ≤ K := Nat.le_of_succ_le ht
      exact (apdhgLyapunov_step_le hQ c hA b hK xHat yHat hkK _).trans (ih hkK)
  have h0 : apdhgLyapunov Q c A b K xHat yHat 0 (apdhgInnerIter Q c A b K z₀ 0) =
      (Mx / 2) * ‖z₀.fst - xHat‖ ^ 2 + (My / 2) * ‖z₀.snd - yHat‖ ^ 2 := by
    simp [apdhgLyapunov, Mx, My]
  have ht_le_K : (t : ℝ) ≤ (K : ℝ) := by exact_mod_cast ht
  have ht_nonneg : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have hK_nonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hB_bound :
      (t : ℝ) * ⟪st.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (st.x - st.xPrev).ofLp)⟫_ℝ ≤
        ((K : ℝ) * ‖A‖ / 2) * ‖st.y - yHat‖ ^ 2 +
          ((K : ℝ) * ‖A‖ / 2) * ‖st.x - st.xPrev‖ ^ 2 := by
    calc (t : ℝ) * ⟪st.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (st.x - st.xPrev).ofLp)⟫_ℝ
        ≤ (t : ℝ) *
          |⟪st.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (st.x - st.xPrev).ofLp)⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht_nonneg
      _ ≤ (K : ℝ) *
          |⟪st.y - yHat, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (st.x - st.xPrev).ofLp)⟫_ℝ| :=
          mul_le_mul_of_nonneg_right ht_le_K (abs_nonneg _)
      _ ≤ ((K : ℝ) * ‖A‖ / 2) * ‖st.y - yHat‖ ^ 2 +
          ((K : ℝ) * ‖A‖ / 2) * ‖st.x - st.xPrev‖ ^ 2 :=
          abs_inner_mulVec_le_sq A (st.y - yHat) (st.x - st.xPrev) hK_nonneg
  have hMx_nonneg : 0 ≤ Mx * ‖st.x - xHat‖ ^ 2 := by
    have : 0 ≤ Mx := by dsimp [Mx]; positivity
    positivity
  rw [h0] at hmono
  dsimp only [apdhgLyapunov, Mx, My] at hmono hMx_nonneg ⊢
  linarith

/-- Boundedness of all inner primal-dual iterates `(s_t.x, s_t.y)` around any saddle point `zStar`
whenever `‖Q‖ / ‖A‖ ≤ K`. -/
theorem norm_apdhgInnerIter_sub_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) {A : Matrix κ ι ℝ} (hA : 0 < ‖A‖) (b : EuclideanSpace ℝ κ)
    {K : ℕ} (hK : 1 ≤ K) (hKA : ‖Q‖ / ‖A‖ ≤ (K : ℝ))
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    {zStar : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hzStar : zStar ∈ qpEqSaddleSet Q c A b) {t : ℕ} (ht : t ≤ K) :
    ‖WithLp.toLp 2 ((apdhgInnerIter Q c A b K z₀ t).x, (apdhgInnerIter Q c A b K z₀ t).y) -
        zStar‖ ≤ 2 * ‖z₀ - zStar‖ := by
  let st := apdhgInnerIter Q c A b K z₀ t
  let Mx : ℝ := 2 * (‖Q‖ + (K : ℝ) * ‖A‖)
  let My : ℝ := 2 * (K : ℝ) * ‖A‖
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hMy_pos : 0 < My := by dsimp [My]; positivity
  have hQ_le : ‖Q‖ ≤ (K : ℝ) * ‖A‖ := (div_le_iff₀ hA).mp hKA
  have hMy_le_Mx : My ≤ Mx := by
    have : 0 ≤ ‖Q‖ := norm_nonneg Q
    dsimp [Mx, My]; linarith
  have hMx_le_2My : Mx ≤ 2 * My := by dsimp [Mx, My]; linarith
  have hgap := apdhg_ergodic_gap_le hQ c hA b hK z₀ zStar.fst zStar.snd ht
  have hsad : 0 ≤ qpEqLagrangian Q c A b st.xBar zStar.snd -
      qpEqLagrangian Q c A b zStar.fst st.yBar := by
    have h := hzStar
    rw [mem_qpEqSaddleSet_iff, isQPEqSaddlePoint_def] at h
    linarith [h st.xBar st.yBar]
  have ht_coeff : 0 ≤ (t : ℝ) * ((t : ℝ) + 1) / 2 := by positivity
  have hgap_nonneg : 0 ≤ ((t : ℝ) * ((t : ℝ) + 1) / 2) *
      (qpEqLagrangian Q c A b st.xBar zStar.snd - qpEqLagrangian Q c A b zStar.fst st.yBar) :=
    mul_nonneg ht_coeff hsad
  let zt : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) := WithLp.toLp 2 (st.x, st.y)
  have hzt_norm : ‖zt - zStar‖ ^ 2 = ‖st.x - zStar.fst‖ ^ 2 + ‖st.y - zStar.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (zt - zStar)
  have hz0_norm : ‖z₀ - zStar‖ ^ 2 = ‖z₀.fst - zStar.fst‖ ^ 2 + ‖z₀.snd - zStar.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (z₀ - zStar)
  have hlhs : (My / 4) * ‖zt - zStar‖ ^ 2 ≤
      (Mx / 4) * ‖st.x - zStar.fst‖ ^ 2 + (My / 4) * ‖st.y - zStar.snd‖ ^ 2 := by
    rw [hzt_norm]; nlinarith [sq_nonneg ‖st.x - zStar.fst‖]
  have hrhs : (Mx / 2) * ‖z₀.fst - zStar.fst‖ ^ 2 + (My / 2) * ‖z₀.snd - zStar.snd‖ ^ 2 ≤
      My * ‖z₀ - zStar‖ ^ 2 := by
    rw [hz0_norm]; nlinarith [sq_nonneg ‖z₀.fst - zStar.fst‖, sq_nonneg ‖z₀.snd - zStar.snd‖]
  have hsq : ‖zt - zStar‖ ^ 2 ≤ (2 * ‖z₀ - zStar‖) ^ 2 := by
    have h1 : (My / 4) * ‖zt - zStar‖ ^ 2 ≤ My * ‖z₀ - zStar‖ ^ 2 := by linarith
    have h2 : My * (‖zt - zStar‖ ^ 2 - 4 * ‖z₀ - zStar‖ ^ 2) ≤ 0 := by linarith
    have h3 : ‖zt - zStar‖ ^ 2 - 4 * ‖z₀ - zStar‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h2 hMy_pos
    linarith
  have hnonneg : 0 ≤ 2 * ‖z₀ - zStar‖ := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq

/-- Distance bound from the ergodic epoch output `Optimization.apdhgEpoch` to any saddle point
`zStar`. -/
theorem norm_apdhgEpoch_sub_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) {A : Matrix κ ι ℝ} (hA : 0 < ‖A‖) (b : EuclideanSpace ℝ κ)
    {K : ℕ} (hK : 1 ≤ K) (hKA : ‖Q‖ / ‖A‖ ≤ (K : ℝ))
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    {zStar : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hzStar : zStar ∈ qpEqSaddleSet Q c A b) :
    ‖apdhgEpoch Q c A b K z₀ - zStar‖ ≤ 2 * ‖z₀ - zStar‖ := by
  suffices h : ∀ t ≤ K,
      ‖WithLp.toLp 2
          ((apdhgInnerIter Q c A b K z₀ t).xBar, (apdhgInnerIter Q c A b K z₀ t).yBar) -
        zStar‖ ≤ 2 * ‖z₀ - zStar‖ from h K le_rfl
  intro t ht
  induction t with
  | zero =>
    have h0 : WithLp.toLp 2
        ((apdhgInnerIter Q c A b K z₀ 0).xBar, (apdhgInnerIter Q c A b K z₀ 0).yBar) = z₀ := rfl
    rw [h0]
    linarith [norm_nonneg (z₀ - zStar)]
  | succ k ih =>
    have hk : k ≤ K := Nat.le_of_succ_le ht
    let w : ℝ := 2 / ((k : ℝ) + 2)
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    have hw_nonneg : 0 ≤ w := by dsimp [w]; positivity
    have h1w_nonneg : 0 ≤ 1 - w := by
      have : 1 - w = (k : ℝ) / ((k : ℝ) + 2) := by dsimp [w]; field_simp [hk2.ne']; ring
      rw [this]; positivity
    let zBar_k : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
      WithLp.toLp 2 ((apdhgInnerIter Q c A b K z₀ k).xBar, (apdhgInnerIter Q c A b K z₀ k).yBar)
    let z_next : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
      WithLp.toLp 2
        ((apdhgInnerIter Q c A b K z₀ (k + 1)).x, (apdhgInnerIter Q c A b K z₀ (k + 1)).y)
    let zBar_next : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
      WithLp.toLp 2
        ((apdhgInnerIter Q c A b K z₀ (k + 1)).xBar, (apdhgInnerIter Q c A b K z₀ (k + 1)).yBar)
    have hzBar_k_fst : zBar_k.fst = (apdhgInnerIter Q c A b K z₀ k).xBar := rfl
    have hzBar_k_snd : zBar_k.snd = (apdhgInnerIter Q c A b K z₀ k).yBar := rfl
    have hz_next_fst : z_next.fst = (apdhgInnerIter Q c A b K z₀ (k + 1)).x := rfl
    have hz_next_snd : z_next.snd = (apdhgInnerIter Q c A b K z₀ (k + 1)).y := rfl
    have hconv : zBar_next - zStar = (1 - w) • (zBar_k - zStar) + w • (z_next - zStar) := by
      apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_
      · ext i
        change ((1 - w) • (apdhgInnerIter Q c A b K z₀ k).xBar +
            w • (apdhgInnerIter Q c A b K z₀ (k + 1)).x - zStar.fst).ofLp i =
          ((1 - w) • (zBar_k.fst - zStar.fst) + w • (z_next.fst - zStar.fst)).ofLp i
        rw [hzBar_k_fst, hz_next_fst]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · ext i
        change ((1 - w) • (apdhgInnerIter Q c A b K z₀ k).yBar +
            w • (apdhgInnerIter Q c A b K z₀ (k + 1)).y - zStar.snd).ofLp i =
          ((1 - w) • (zBar_k.snd - zStar.snd) + w • (z_next.snd - zStar.snd)).ofLp i
        rw [hzBar_k_snd, hz_next_snd]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    have h_iter := norm_apdhgInnerIter_sub_le hQ c hA b hK hKA z₀ hzStar ht
    change ‖zBar_next - zStar‖ ≤ 2 * ‖z₀ - zStar‖
    rw [hconv]
    calc ‖(1 - w) • (zBar_k - zStar) + w • (z_next - zStar)‖
        ≤ ‖(1 - w) • (zBar_k - zStar)‖ + ‖w • (z_next - zStar)‖ := norm_add_le _ _
      _ = (1 - w) * ‖zBar_k - zStar‖ + w * ‖z_next - zStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1w_nonneg, Real.norm_of_nonneg hw_nonneg]
      _ ≤ (1 - w) * (2 * ‖z₀ - zStar‖) + w * (2 * ‖z₀ - zStar‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hk) h1w_nonneg)
            (mul_le_mul_of_nonneg_left h_iter hw_nonneg)
      _ = 2 * ‖z₀ - zStar‖ := by ring

/-- Step displacement bound from initial point `z₀` across a single epoch of accelerated PDHG. -/
theorem norm_apdhgEpoch_sub_init_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) {A : Matrix κ ι ℝ} (hA : 0 < ‖A‖) (b : EuclideanSpace ℝ κ)
    {K : ℕ} (hK : 1 ≤ K) (hKA : ‖Q‖ / ‖A‖ ≤ (K : ℝ))
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    {zStar : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hzStar : zStar ∈ qpEqSaddleSet Q c A b) :
    ‖apdhgEpoch Q c A b K z₀ - z₀‖ ≤ 3 * ‖z₀ - zStar‖ := by
  have h1 := norm_apdhgEpoch_sub_le hQ c hA b hK hKA z₀ hzStar
  have hsplit : apdhgEpoch Q c A b K z₀ - z₀ =
      (apdhgEpoch Q c A b K z₀ - zStar) - (z₀ - zStar) := by abel
  rw [hsplit]
  calc ‖(apdhgEpoch Q c A b K z₀ - zStar) - (z₀ - zStar)‖
      ≤ ‖apdhgEpoch Q c A b K z₀ - zStar‖ + ‖z₀ - zStar‖ := norm_sub_le _ _
    _ ≤ 2 * ‖z₀ - zStar‖ + ‖z₀ - zStar‖ := by linarith
    _ = 3 * ‖z₀ - zStar‖ := by ring

/-- `O(1 / K)` proximal-smoothed duality gap bound after one `K`-step epoch of accelerated PDHG. -/
theorem qpSmoothedGap_apdhgEpoch_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) {A : Matrix κ ι ℝ} (hA : 0 < ‖A‖) (b : EuclideanSpace ℝ κ)
    {ξ : ℝ} (hξ : 0 < ξ) {K : ℕ} (hK_pos : 1 ≤ K)
    (hK : max (64 * ‖Q‖ / ξ) (max (64 * ‖A‖ / ξ) (‖Q‖ / ‖A‖)) ≤ (K : ℝ))
    (z₀ zRef : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    qpSmoothedGap Q c A b ξ (apdhgEpoch Q c A b K z₀) zRef ≤
      (8 * ‖A‖ / (K : ℝ)) * ‖z₀ - zRef‖ ^ 2 := by
  have hK_right := le_of_max_le_right hK
  have hK_xi : 64 * ‖A‖ / ξ ≤ (K : ℝ) := le_of_max_le_left hK_right
  have hKA : ‖Q‖ / ‖A‖ ≤ (K : ℝ) := le_of_max_le_right hK_right
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos)
  have hQ_le : ‖Q‖ ≤ (K : ℝ) * ‖A‖ := (div_le_iff₀ hA).mp hKA
  rw [qpSmoothedGap_le_iff hQ c A b hξ]
  intro zHat
  have hgap := apdhg_ergodic_gap_le hQ c hA b hK_pos z₀ zHat.fst zHat.snd (le_rfl : K ≤ K)
  let sK := apdhgInnerIter Q c A b K z₀ K
  let Mx : ℝ := 2 * (‖Q‖ + (K : ℝ) * ‖A‖)
  let My : ℝ := 2 * (K : ℝ) * ‖A‖
  have hMx_nonneg : 0 ≤ (Mx / 4) * ‖sK.x - zHat.fst‖ ^ 2 := by
    have : 0 ≤ Mx := by dsimp [Mx]; positivity
    positivity
  have hMy_nonneg : 0 ≤ (My / 4) * ‖sK.y - zHat.snd‖ ^ 2 := by
    have : 0 ≤ My := by dsimp [My]; positivity
    positivity
  have hMx_le : Mx / 2 ≤ 2 * (K : ℝ) * ‖A‖ := by dsimp [Mx]; linarith
  have hMy_le : My / 2 ≤ 2 * (K : ℝ) * ‖A‖ := by
    have : 0 ≤ (K : ℝ) * ‖A‖ := by positivity
    dsimp [My]; linarith
  have hrhs_bound :
      (Mx / 2) * ‖z₀.fst - zHat.fst‖ ^ 2 + (My / 2) * ‖z₀.snd - zHat.snd‖ ^ 2 ≤
        4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 + 4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2 := by
    have hx := norm_sub_sq_le_two_mul_add z₀.fst zHat.fst zRef.fst
    have hy := norm_sub_sq_le_two_mul_add z₀.snd zHat.snd zRef.snd
    have hz0 : ‖z₀ - zRef‖ ^ 2 = ‖z₀.fst - zRef.fst‖ ^ 2 + ‖z₀.snd - zRef.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (z₀ - zRef)
    have hzh : ‖zHat - zRef‖ ^ 2 = ‖zHat.fst - zRef.fst‖ ^ 2 + ‖zHat.snd - zRef.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (zHat - zRef)
    have h1 : (Mx / 2) * ‖z₀.fst - zHat.fst‖ ^ 2 ≤
        2 * (K : ℝ) * ‖A‖ * ‖z₀.fst - zHat.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hMx_le (sq_nonneg _)
    have h2 : (My / 2) * ‖z₀.snd - zHat.snd‖ ^ 2 ≤
        2 * (K : ℝ) * ‖A‖ * ‖z₀.snd - zHat.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hMy_le (sq_nonneg _)
    have hKA_nn : 0 ≤ 2 * (K : ℝ) * ‖A‖ := by positivity
    nlinarith
  have hGamma_pos : 0 < (K : ℝ) * ((K : ℝ) + 1) / 2 := by positivity
  have hGamma_ge : (K : ℝ) ^ 2 / 2 ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 := by nlinarith
  let ΔL : ℝ := qpEqLagrangian Q c A b (apdhgEpoch Q c A b K z₀).fst zHat.snd -
    qpEqLagrangian Q c A b zHat.fst (apdhgEpoch Q c A b K z₀).snd
  have hΔL_mul : ((K : ℝ) * ((K : ℝ) + 1) / 2) * ΔL ≤
      4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 + 4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2 := by
    have hepoch_fst : (apdhgEpoch Q c A b K z₀).fst = sK.xBar := rfl
    have hepoch_snd : (apdhgEpoch Q c A b K z₀).snd = sK.yBar := rfl
    dsimp [ΔL]
    rw [hepoch_fst, hepoch_snd]
    linarith
  have hΔL_div : ΔL ≤ (8 * ‖A‖ / (K : ℝ)) * ‖z₀ - zRef‖ ^ 2 +
      (8 * ‖A‖ / (K : ℝ)) * ‖zHat - zRef‖ ^ 2 := by
    have hRHS_nn : 0 ≤ 4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 +
        4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2 := by positivity
    have hdiv1 : ΔL ≤ (4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 +
        4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2) / ((K : ℝ) * ((K : ℝ) + 1) / 2) :=
      (le_div_iff₀ hGamma_pos).mpr (by linarith)
    have hK2_pos : 0 < (K : ℝ) ^ 2 / 2 := by positivity
    have hdiv2 : (4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 +
        4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2) / ((K : ℝ) * ((K : ℝ) + 1) / 2) ≤
        (4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 +
          4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2) / ((K : ℝ) ^ 2 / 2) :=
      div_le_div_of_nonneg_left hRHS_nn hK2_pos hGamma_ge
    have hsimp : (4 * (K : ℝ) * ‖A‖ * ‖z₀ - zRef‖ ^ 2 +
        4 * (K : ℝ) * ‖A‖ * ‖zHat - zRef‖ ^ 2) / ((K : ℝ) ^ 2 / 2) =
        (8 * ‖A‖ / (K : ℝ)) * ‖z₀ - zRef‖ ^ 2 +
          (8 * ‖A‖ / (K : ℝ)) * ‖zHat - zRef‖ ^ 2 := by
      field_simp [hK_real_pos.ne']
      ring
    linarith
  have h8A_le_xi : 8 * ‖A‖ / (K : ℝ) ≤ ξ / 2 := by
    have h64 : 64 * ‖A‖ ≤ ξ * (K : ℝ) := by
      have := (div_le_iff₀ hξ).mp hK_xi
      linarith
    rw [div_le_div_iff₀ hK_real_pos two_pos]
    linarith
  have hpen : (8 * ‖A‖ / (K : ℝ)) * ‖zHat - zRef‖ ^ 2 ≤ (ξ / 2) * ‖zHat - zRef‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h8A_le_xi (sq_nonneg _)
  change ΔL - (ξ / 2) * ‖zHat - zRef‖ ^ 2 ≤ (8 * ‖A‖ / (K : ℝ)) * ‖z₀ - zRef‖ ^ 2
  linarith

end APDHGAlgorithm

/-! ### Concrete `Fin 2` Epoch and Averaging-Weight Sharpness Witnesses -/

/-- Non-vacuity witness on `Fin 2` for `Optimization.qpSmoothedGap_apdhgEpoch_le` and
`Optimization.norm_apdhgEpoch_sub_le`: at `Q = 1`, `A = 1`, `c = 0`, `b = 0`, `ξ = 1`, and
`K = 64`, all epoch hypotheses hold jointly at a non-saddle initial point `z₀ ≠ 0`. -/
theorem exists_apdhgEpoch_witness_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b : EuclideanSpace ℝ (Fin 2))
      (K : ℕ) (z₀ zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      Q.PosSemidef ∧
      0 < ‖A‖ ∧
      1 ≤ K ∧
      zStar ∈ qpEqSaddleSet Q c A b ∧
      z₀ ∉ qpEqSaddleSet Q c A b ∧
      max (64 * ‖Q‖ / 1) (max (64 * ‖A‖ / 1) (‖Q‖ / ‖A‖)) ≤ (K : ℝ) ∧
      ‖apdhgEpoch Q c A b K z₀ - zStar‖ ≤ 2 * ‖z₀ - zStar‖ ∧
      qpSmoothedGap Q c A b 1 (apdhgEpoch Q c A b K z₀) zStar ≤
        (8 * ‖A‖ / (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 := by
  obtain ⟨Q, A, c, b, rfl, rfl, rfl, rfl, hQ, hsaddle_eq, _⟩ :=
    exists_hasSmoothedGapQuadGrowth_fin2
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    apply le_antisymm Matrix.l2_opNorm_one_le
    calc (1 : ℝ) = ‖(1 : ℝ)‖ := (norm_one (α := ℝ)).symm
      _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0‖ := by rw [Matrix.one_apply_eq]
      _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := Matrix.norm_apply_le_l2_opNorm _ 0 0
  have hA_pos : 0 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by rw [hnorm1]; norm_num
  have hzStar : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∈
      qpEqSaddleSet 1 0 1 0 := by
    rw [hsaddle_eq]; exact Set.mem_singleton 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ 1)
  let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (x₀, 0)
  have hz₀_not : z₀ ∉ qpEqSaddleSet 1 0 1 0 := by
    rw [hsaddle_eq, Set.mem_singleton_iff]
    intro h0
    have : z₀.fst.ofLp 0 = (0 : WithLp 2
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).fst.ofLp 0 := by rw [h0]
    change (1 : ℝ) = 0 at this
    norm_num at this
  have hK_bound : max (64 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / 1)
      (max (64 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / 1)
        (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖)) ≤ (64 : ℝ) := by
    rw [hnorm1]; norm_num
  have hKA : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ (64 : ℝ) := by
    rw [hnorm1]; norm_num
  have hnorm_ep : ‖apdhgEpoch 1 0 1 0 64 z₀ - 0‖ ≤ 2 * ‖z₀ - 0‖ :=
    norm_apdhgEpoch_sub_le (Q := 1) hQ 0 (A := 1) hA_pos 0 (K := 64) (by decide) hKA z₀ hzStar
  have hgap_ep : qpSmoothedGap 1 0 1 0 1 (apdhgEpoch 1 0 1 0 64 z₀) 0 ≤
      (8 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ / ((64 : ℕ) : ℝ)) * ‖z₀ - 0‖ ^ 2 :=
    qpSmoothedGap_apdhgEpoch_le (Q := 1) hQ 0 (A := 1) hA_pos 0 (ξ := 1)
      (by norm_num) (K := 64) (by decide) hK_bound z₀ 0
  exact ⟨1, 1, 0, 0, 64, z₀, 0, hQ, hA_pos, by decide, hzStar, hz₀_not, hK_bound,
    hnorm_ep, hgap_ep⟩

/-- Sharpness witness for inverted averaging weights on `EuclideanSpace ℝ (Fin 2)`: at inner step
`k = 1`, the convex combination weight `(apdhgBeta 1)⁻¹ = 2 / 3` preserves unit-ball and `[0, 1]²`
membership, whereas using the un-inverted parameter `apdhgBeta 1 = 3 / 2` directly produces a
combination with Euclidean norm `3 / 2 > 1` leaving `[0, 1]²`. -/
theorem exists_nonconvex_beta_step_norm_gt :
    ∃ xBar xNext : EuclideanSpace ℝ (Fin 2),
      ‖xBar‖ ≤ 1 ∧
      ‖xNext‖ ≤ 1 ∧
      (∀ i : Fin 2, 0 ≤ xBar.ofLp i ∧ xBar.ofLp i ≤ 1) ∧
      (∀ i : Fin 2, 0 ≤ xNext.ofLp i ∧ xNext.ofLp i ≤ 1) ∧
      ‖(1 - (apdhgBeta 1)⁻¹) • xBar + (apdhgBeta 1)⁻¹ • xNext‖ ≤ 1 ∧
      1 < ‖(1 - apdhgBeta 1) • xBar + apdhgBeta 1 • xNext‖ ∧
      ¬ (∀ i : Fin 2,
          0 ≤ ((1 - apdhgBeta 1) • xBar + apdhgBeta 1 • xNext).ofLp i ∧
            ((1 - apdhgBeta 1) • xBar + apdhgBeta 1 • xNext).ofLp i ≤ 1) := by
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  let xNext : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then 1 else 0)
  have hxNext_norm : ‖xNext‖ = 1 := by
    have hsq : ‖xNext‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [xNext]
    have h1 : ‖xNext‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [hsq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1
  have hbeta : apdhgBeta 1 = 3 / 2 := by rw [apdhgBeta_def]; norm_num
  have hinv : (apdhgBeta 1)⁻¹ = 2 / 3 := by rw [hbeta]; norm_num
  refine ⟨xBar, xNext, by simp [xBar], hxNext_norm.le, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [xBar]
  · intro i
    fin_cases i <;> simp [xNext]
  · simp only [xBar, smul_zero, zero_add, hinv, norm_smul, hxNext_norm]
    norm_num
  · simp only [xBar, smul_zero, zero_add, hbeta, norm_smul, hxNext_norm]
    norm_num
  · intro hbox
    have h0 := (hbox 0).2
    simp only [xBar, smul_zero, zero_add, hbeta] at h0
    change (3 / 2 : ℝ) * 1 ≤ 1 at h0
    norm_num at h0

end Optimization
