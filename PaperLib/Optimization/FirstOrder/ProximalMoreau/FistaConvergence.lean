/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalMoreau.Basic

/-!
# Composite Proximal-Gradient (ISTA) and Accelerated (FISTA / Nesterov) Convergence

This module develops non-asymptotic convergence rates under standard Lean axioms for composite
convex minimization `min_{x ∈ H} F(x) := f(x) + g(x)` on a real Hilbert space `H`, where
`f : H → ℝ` is convex (or `μ`-strongly convex) with `L`-Lipschitz gradient
(`TauCeti.HasLipschitzGrad L f gradf`) and `g : H → EReal` is closed, proper, and convex
(`Optimization.ProxMoreau.IsClosedProperConvex g`).

## Main definitions

* `PaperLib.Optimization.ProxMoreau.istaStep`, `PaperLib.Optimization.ProxMoreau.istaSeq`:
  real-step proximal-gradient step and iterative shrinkage-thresholding (ISTA) sequence.
* `PaperLib.Optimization.ProxMoreau.beckTeboulleWeight`,
  `PaperLib.Optimization.ProxMoreau.linearMomentumWeight`: the classical Beck–Teboulle momentum
  schedule `t_{k+1} = (1 + √(1 + 4 t_k²)) / 2` and the linear momentum schedule `t_k = (k + 2) / 2`.
* `PaperLib.Optimization.ProxMoreau.fistaState`, `PaperLib.Optimization.ProxMoreau.fistaSeq`,
  `PaperLib.Optimization.ProxMoreau.fistaExtrap`,
  `PaperLib.Optimization.ProxMoreau.fistaEnergy`: FISTA / Nesterov accelerated proximal-gradient
  iterates and explicit Lyapunov energy functional.

## Main results

* `PaperLib.Optimization.ProxMoreau.proxGrad_descent_lemma_sharp`,
  `PaperLib.Optimization.ProxMoreau.proxGrad_descent_lemma`,
  `PaperLib.Optimization.ProxMoreau.proxGrad_three_point_stronglyConvex`,
  `PaperLib.Optimization.ProxMoreau.proxGrad_three_point_convex`: composite proximal-gradient
  descent lemmas and three-point inequalities.
* `PaperLib.Optimization.ProxMoreau.ista_rate_inv_k_step`,
  `PaperLib.Optimization.ProxMoreau.ista_rate_inv_k`: non-asymptotic `O(1 / k)` ISTA suboptimality
  bound `F(x_k) - F(x*) ≤ L ‖x_0 - x*‖² / (2 k)`.
* `PaperLib.Optimization.ProxMoreau.ista_iterate_linear_rate_stronglyConvex`,
  `PaperLib.Optimization.ProxMoreau.ista_linear_rate_stronglyConvex`: linear iterate contraction and
  objective decay when `f` is `μ`-strongly convex.
* `PaperLib.Optimization.ProxMoreau.fista_lyapunov_decrement`,
  `PaperLib.Optimization.ProxMoreau.fista_rate_inv_k_sq`,
  `PaperLib.Optimization.ProxMoreau.fista_rate_inv_k_sq_beckTeboulle`,
  `PaperLib.Optimization.ProxMoreau.fista_rate_inv_k_sq_linearWeight`: explicit Lyapunov energy
  decrement and Beck–Teboulle / Nesterov `O(1 / (k + 1)²)` rate
  `F(x_k) - F(x*) ≤ 2 L ‖x_0 - x*‖² / (k + 1)²` for both the square-root and `(k + 2) / 2`
  momentum schedules.

## References

* A. Beck and M. Teboulle, *A Fast Iterative Shrinkage-Thresholding Algorithm for Linear Inverse
  Problems*, SIAM J. Imaging Sci. 2(1) (2009), Theorems 3.1 and 4.4.
* Y. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Springer, 2004.
* A. Chambolle and C. Dossal, *On the convergence of the iterates of the "Fast Iterative
  Shrinkage/Thresholding Algorithm"*, J. Optim. Theory Appl. 166 (2015).
* A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  Chapter 10.

## Tags

ISTA, FISTA, Nesterov acceleration, proximal gradient, Lyapunov energy, composite optimization
-/

public section

noncomputable section

open Set
open scoped BigOperators RealInnerProductSpace
open Optimization.ProxMoreau (IsClosedProperConvex proxOp proxOp_def proxOp_variational_ineq
  proxOp_apply_ne_top isClosedProperConvex_l1Norm proxOp_l1Norm_finTwo_witness
  proxOp_eq_iff_isMinOn)

namespace PaperLib

namespace Optimization.ProxMoreau

/-! ### Momentum weight schedules -/

section MomentumWeights

/-- The classical Beck–Teboulle / Nesterov square-root momentum weight sequence
`t_0 = 1`, `t_{k+1} = (1 + √(1 + 4 t_k²)) / 2`. -/
def beckTeboulleWeight : ℕ → ℝ := TauCeti.nesterovWeight

/-- Definitional unfolding of `beckTeboulleWeight`. -/
theorem beckTeboulleWeight_def : beckTeboulleWeight = TauCeti.nesterovWeight := by
  rfl

/-- Initial value `beckTeboulleWeight 0 = 1`. -/
@[simp, grind =]
theorem beckTeboulleWeight_zero : beckTeboulleWeight 0 = 1 :=
  TauCeti.nesterovWeight_zero

/-- Recurrence `beckTeboulleWeight (k + 1) = (1 + √(1 + 4 t_k²)) / 2`. -/
theorem beckTeboulleWeight_succ (k : ℕ) :
    beckTeboulleWeight (k + 1) = (1 + Real.sqrt (1 + 4 * beckTeboulleWeight k ^ 2)) / 2 :=
  TauCeti.nesterovWeight_succ k

/-- Exact quadratic identity `t_{k+1}² - t_{k+1} = t_k²` for `beckTeboulleWeight`. -/
theorem beckTeboulleWeight_sq_sub (k : ℕ) :
    beckTeboulleWeight (k + 1) ^ 2 - beckTeboulleWeight (k + 1) = beckTeboulleWeight k ^ 2 :=
  TauCeti.nesterovWeight_sq_sub k

/-- Lower bound `(k + 2) / 2 ≤ beckTeboulleWeight k` for every `k : ℕ`. -/
theorem half_add_two_le_beckTeboulleWeight (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ beckTeboulleWeight k :=
  TauCeti.half_add_two_le_nesterovWeight k

/-- `beckTeboulleWeight` is an admissible Nesterov weight sequence. -/
theorem isNesterovWeightSeq_beckTeboulleWeight : TauCeti.IsNesterovWeightSeq beckTeboulleWeight :=
  TauCeti.isNesterovWeightSeq_nesterovWeight

/-- The linear momentum schedule `t_k = (k + 2) / 2`. -/
def linearMomentumWeight (k : ℕ) : ℝ := ((k : ℝ) + 2) / 2

/-- Definitional unfolding of `linearMomentumWeight`. -/
theorem linearMomentumWeight_def (k : ℕ) : linearMomentumWeight k = ((k : ℝ) + 2) / 2 := by
  rfl

/-- Initial value `linearMomentumWeight 0 = 1`. -/
@[simp, grind =]
theorem linearMomentumWeight_zero : linearMomentumWeight 0 = 1 := by
  rw [linearMomentumWeight_def]; norm_num

/-- `linearMomentumWeight` equals `TauCeti.chambolleDossalWeight 2`. -/
theorem linearMomentumWeight_eq_chambolleDossal (k : ℕ) :
    linearMomentumWeight k = TauCeti.chambolleDossalWeight 2 k := by
  rw [linearMomentumWeight_def, TauCeti.chambolleDossalWeight_def]

/-- `linearMomentumWeight` is an admissible Nesterov weight sequence. -/
theorem isNesterovWeightSeq_linearMomentumWeight :
    TauCeti.IsNesterovWeightSeq linearMomentumWeight := by
  have h : linearMomentumWeight = TauCeti.chambolleDossalWeight 2 :=
    funext linearMomentumWeight_eq_chambolleDossal
  rw [h]
  exact TauCeti.isNesterovWeightSeq_chambolleDossalWeight le_rfl

end MomentumWeights

/-! ### ISTA and FISTA operators and Lyapunov energy -/

section Algorithms

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single proximal-gradient (ISTA) step `x ↦ prox_{η g}(x - η • gradf x)`. -/
def istaStep (gradf : H → H) (g : H → EReal) (η : ℝ) (x : H) : H :=
  proxOp η g (x - η • gradf x)

/-- Definitional unfolding of `istaStep`. -/
theorem istaStep_def (gradf : H → H) (g : H → EReal) (η : ℝ) (x : H) :
    istaStep gradf g η x = proxOp η g (x - η • gradf x) := by
  rfl

/-- For `0 ≤ η`, `istaStep` coincides with `TauCeti.proxGradStep` at `η.toNNReal`. -/
theorem istaStep_eq_proxGradStep (gradf : H → H) (g : H → EReal) {η : ℝ} (hη : 0 ≤ η) (x : H) :
    istaStep gradf g η x = TauCeti.proxGradStep gradf g η.toNNReal x := by
  rw [istaStep_def, proxOp_def, TauCeti.proxGradStep_def, Real.coe_toNNReal η hη]

/-- The ISTA proximal-gradient sequence starting at `x₀` with step size `η`. -/
def istaSeq (gradf : H → H) (g : H → EReal) (η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => istaStep gradf g η (istaSeq gradf g η x₀ k)

/-- Initial iterate of `istaSeq`. -/
@[simp, grind =]
theorem istaSeq_zero (gradf : H → H) (g : H → EReal) (η : ℝ) (x₀ : H) :
    istaSeq gradf g η x₀ 0 = x₀ := by
  rfl

/-- Recursive step of `istaSeq`. -/
@[simp, grind =]
theorem istaSeq_succ (gradf : H → H) (g : H → EReal) (η : ℝ) (x₀ : H) (k : ℕ) :
    istaSeq gradf g η x₀ (k + 1) = istaStep gradf g η (istaSeq gradf g η x₀ k) := by
  rfl

/-- Definitional unfolding of `istaSeq`. -/
theorem istaSeq_def (gradf : H → H) (g : H → EReal) (η : ℝ) (x₀ : H) (k : ℕ) :
    istaSeq gradf g η x₀ k =
      Nat.casesOn k x₀ (fun m ↦ istaStep gradf g η (istaSeq gradf g η x₀ m)) := by
  cases k <;> rfl

/-- For `0 ≤ η`, `istaSeq` coincides with `TauCeti.proxGradIter` at `η.toNNReal`. -/
theorem istaSeq_eq_proxGradIter (gradf : H → H) (g : H → EReal) {η : ℝ} (hη : 0 ≤ η) (x₀ : H)
    (k : ℕ) : istaSeq gradf g η x₀ k = TauCeti.proxGradIter gradf g η.toNNReal x₀ k := by
  induction k with
  | zero => rw [istaSeq_zero, TauCeti.proxGradIter_zero]
  | succ k ih =>
    rw [istaSeq_succ, TauCeti.proxGradIter_succ, ih, istaStep_eq_proxGradStep gradf g hη]

/-- Coupled FISTA state `(x_k, y_k)` starting from `(x₀, x₀)` with step size `η` and momentum
weight sequence `t : ℕ → ℝ`. -/
def fistaState (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let st := fistaState gradf g η t x₀ k
    let xNext := istaStep gradf g η st.2
    (xNext, xNext + ((t k - 1) / t (k + 1)) • (xNext - st.1))

/-- Initial state of `fistaState`. -/
@[simp, grind =]
theorem fistaState_zero (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) :
    fistaState gradf g η t x₀ 0 = (x₀, x₀) := by
  rfl

/-- Recursive update of `fistaState`. -/
theorem fistaState_succ (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaState gradf g η t x₀ (k + 1) =
      (istaStep gradf g η (fistaState gradf g η t x₀ k).2,
        istaStep gradf g η (fistaState gradf g η t x₀ k).2 +
          ((t k - 1) / t (k + 1)) •
            (istaStep gradf g η (fistaState gradf g η t x₀ k).2 -
              (fistaState gradf g η t x₀ k).1)) := by
  rfl

/-- Primal FISTA iterate sequence `x_k = (fistaState gradf g η t x₀ k).1`. -/
def fistaSeq (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fistaState gradf g η t x₀ k).1

/-- Definitional unfolding of `fistaSeq`. -/
theorem fistaSeq_def (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaSeq gradf g η t x₀ k = (fistaState gradf g η t x₀ k).1 := by
  rfl

/-- Extrapolated FISTA sequence `y_k = (fistaState gradf g η t x₀ k).2`. -/
def fistaExtrap (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fistaState gradf g η t x₀ k).2

/-- Definitional unfolding of `fistaExtrap`. -/
theorem fistaExtrap_def (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaExtrap gradf g η t x₀ k = (fistaState gradf g η t x₀ k).2 := by
  rfl

/-- Initial primal FISTA iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem fistaSeq_zero (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) :
    fistaSeq gradf g η t x₀ 0 = x₀ := by
  rfl

/-- Initial extrapolated FISTA iterate `y_0 = x₀`. -/
@[simp, grind =]
theorem fistaExtrap_zero (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) :
    fistaExtrap gradf g η t x₀ 0 = x₀ := by
  rfl

/-- Primal FISTA update `x_{k+1} = istaStep gradf g η y_k`. -/
@[simp, grind =]
theorem fistaSeq_succ (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaSeq gradf g η t x₀ (k + 1) = istaStep gradf g η (fistaExtrap gradf g η t x₀ k) := by
  rfl

/-- Extrapolated FISTA update `y_{k+1} = x_{k+1} + ((t_k - 1) / t_{k+1}) • (x_{k+1} - x_k)`. -/
@[simp, grind =]
theorem fistaExtrap_succ (gradf : H → H) (g : H → EReal) (η : ℝ) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaExtrap gradf g η t x₀ (k + 1) =
      fistaSeq gradf g η t x₀ (k + 1) +
        ((t k - 1) / t (k + 1)) •
          (fistaSeq gradf g η t x₀ (k + 1) - fistaSeq gradf g η t x₀ k) := by
  rfl

/-- For `0 ≤ η`, `fistaState` coincides with `TauCeti.fistaState` at `η.toNNReal`. -/
theorem fistaState_eq_tauCeti (gradf : H → H) (g : H → EReal) {η : ℝ} (hη : 0 ≤ η) (t : ℕ → ℝ)
    (x₀ : H) (k : ℕ) :
    fistaState gradf g η t x₀ k = TauCeti.fistaState gradf g η.toNNReal t x₀ k := by
  induction k with
  | zero => rw [fistaState_zero, TauCeti.fistaState_zero]
  | succ k ih =>
    rw [fistaState_succ, TauCeti.fistaState_succ, ih, istaStep_eq_proxGradStep gradf g hη]

/-- For `0 ≤ η`, `fistaSeq` coincides with `TauCeti.fistaX` at `η.toNNReal`. -/
theorem fistaSeq_eq_fistaX (gradf : H → H) (g : H → EReal) {η : ℝ} (hη : 0 ≤ η) (t : ℕ → ℝ)
    (x₀ : H) (k : ℕ) :
    fistaSeq gradf g η t x₀ k = TauCeti.fistaX gradf g η.toNNReal t x₀ k := by
  rw [fistaSeq_def, TauCeti.fistaX_def, fistaState_eq_tauCeti gradf g hη]

/-- For `0 ≤ η`, `fistaExtrap` coincides with `TauCeti.fistaY` at `η.toNNReal`. -/
theorem fistaExtrap_eq_fistaY (gradf : H → H) (g : H → EReal) {η : ℝ} (hη : 0 ≤ η) (t : ℕ → ℝ)
    (x₀ : H) (k : ℕ) :
    fistaExtrap gradf g η t x₀ k = TauCeti.fistaY gradf g η.toNNReal t x₀ k := by
  rw [fistaExtrap_def, TauCeti.fistaY_def, fistaState_eq_tauCeti gradf g hη]

/-- Explicit Beck–Teboulle / Nesterov Lyapunov energy functional for a sequence `x : ℕ → H` and
weight schedule `t : ℕ → ℝ` relative to a reference point `z : H`:
`E_0 = ‖x_0 - z‖²` and
`E_{m+1} = 2 η t_m² (F(x_{m+1}) - F(z)) + ‖x_m + t_m (x_{m+1} - x_m) - z‖²`. -/
def fistaEnergy (f : H → ℝ) (g : H → EReal) (η : ℝ) (x : ℕ → H) (t : ℕ → ℝ) (z : H) : ℕ → ℝ
  | 0 => ‖x 0 - z‖ ^ 2
  | m + 1 =>
    2 * η * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
      ‖x m + t m • (x (m + 1) - x m) - z‖ ^ 2

/-- Initial Lyapunov energy `E_0 = ‖x_0 - z‖²`. -/
@[simp, grind =]
theorem fistaEnergy_zero (f : H → ℝ) (g : H → EReal) (η : ℝ) (x : ℕ → H) (t : ℕ → ℝ) (z : H) :
    fistaEnergy f g η x t z 0 = ‖x 0 - z‖ ^ 2 := by
  rfl

/-- Successor formula for `fistaEnergy`. -/
theorem fistaEnergy_succ (f : H → ℝ) (g : H → EReal) (η : ℝ) (x : ℕ → H) (t : ℕ → ℝ) (z : H)
    (m : ℕ) :
    fistaEnergy f g η x t z (m + 1) =
      2 * η * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
        ‖x m + t m • (x (m + 1) - x m) - z‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `fistaEnergy`. -/
theorem fistaEnergy_def (f : H → ℝ) (g : H → EReal) (η : ℝ) (x : ℕ → H) (t : ℕ → ℝ) (z : H)
    (k : ℕ) :
    fistaEnergy f g η x t z k =
      Nat.casesOn k (‖x 0 - z‖ ^ 2) fun m ↦
        2 * η * t m ^ 2 * (TauCeti.compositeObj f g (x (m + 1)) - TauCeti.compositeObj f g z) +
          ‖x m + t m • (x (m + 1) - x m) - z‖ ^ 2 := by
  cases k <;> rfl

/-- For `0 ≤ η`, `fistaEnergy` agrees with `TauCeti.nesterovLyapunov` at `η.toNNReal`. -/
theorem fistaEnergy_eq_nesterovLyapunov (f : H → ℝ) (g : H → EReal) {η : ℝ} (hη : 0 ≤ η)
    (x : ℕ → H) (t : ℕ → ℝ) (z : H) (k : ℕ) :
    fistaEnergy f g η x t z k = TauCeti.nesterovLyapunov f g η.toNNReal x t z k := by
  cases k with
  | zero => rw [fistaEnergy_zero, TauCeti.nesterovLyapunov_zero]
  | succ m =>
    rw [fistaEnergy_succ, TauCeti.nesterovLyapunov_succ, TauCeti.nesterovAnchor_succ,
      Real.coe_toNNReal η hη]

end Algorithms

/-! ### Composite proximal-gradient descent lemma and three-point inequalities -/

section DescentLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Sharp composite proximal-gradient descent lemma.** For `L`-smooth `f` (not necessarily
convex), closed proper convex `g`, step size `η > 0`, and `x` with `g x ≠ ⊤`,
`F(istaStep gradf g η x) + (1 / η - L / 2) * ‖istaStep gradf g η x - x‖² ≤ F(x)`. -/
theorem proxGrad_descent_lemma_sharp {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hg : IsClosedProperConvex g)
    (hη : 0 < η) {x : H} (hx : g x ≠ ⊤) :
    TauCeti.compositeObj f g (istaStep gradf g η x) +
        (1 / η - L / 2) * ‖istaStep gradf g η x - x‖ ^ 2 ≤
      TauCeti.compositeObj f g x := by
  set p := istaStep gradf g η x
  -- Step 1: Combine the `L`-smoothness quadratic upper bound with the proximal inequality.
  have hf_le : f p ≤ f x + ⟪gradf x, p - x⟫ + L / 2 * ‖p - x‖ ^ 2 :=
    hsmooth.apply_le_add_inner_add_div_norm_sq x p
  have hvar := proxOp_variational_ineq hg hη (x - η • gradf x) hx
  change ⟪(x - η • gradf x) - p, x - p⟫ ≤ η * ((g x).toReal - (g p).toReal) at hvar
  -- Step 2: Expand the proximal inner product and divide by `η > 0`.
  have hinner : ⟪(x - η • gradf x) - p, x - p⟫ =
      ‖p - x‖ ^ 2 + η * ⟪gradf x, p - x⟫ := by
    have h1 : (x - η • gradf x) - p = (x - p) - η • gradf x := by abel
    rw [h1, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, norm_sub_rev]
    have h2 : ⟪gradf x, p - x⟫ = -⟪gradf x, x - p⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [h2]
    ring
  rw [hinner] at hvar
  have hdiv : (g p).toReal + ⟪gradf x, p - x⟫ + (1 / η) * ‖p - x‖ ^ 2 ≤ (g x).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hvar (inv_nonneg.2 hη.le)
    have hlhs : η⁻¹ * (‖p - x‖ ^ 2 + η * ⟪gradf x, p - x⟫) =
        (1 / η) * ‖p - x‖ ^ 2 + ⟪gradf x, p - x⟫ := by field_simp [hη.ne']
    have hrhs : η⁻¹ * (η * ((g x).toReal - (g p).toReal)) = (g x).toReal - (g p).toReal := by
      field_simp [hη.ne']
    linarith
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  linarith

/-- **Composite proximal-gradient descent lemma.** For `L`-smooth `f`, closed proper convex `g`,
step size `0 < η` with `η * L ≤ 1`, and `g x ≠ ⊤`,
`F(istaStep gradf g η x) + (1 / (2 η)) * ‖istaStep gradf g η x - x‖² ≤ F(x)`. -/
theorem proxGrad_descent_lemma {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hg : IsClosedProperConvex g)
    (hη : 0 < η) (hηL : η * L ≤ 1) {x : H} (hx : g x ≠ ⊤) :
    TauCeti.compositeObj f g (istaStep gradf g η x) +
        (1 / (2 * η)) * ‖istaStep gradf g η x - x‖ ^ 2 ≤
      TauCeti.compositeObj f g x := by
  have hsharp := proxGrad_descent_lemma_sharp hsmooth hg hη hx
  have hcoeff : 1 / (2 * η) ≤ 1 / η - L / 2 := by
    have hdiff : (1 / η - L / 2) - 1 / (2 * η) = (1 - η * L) / (2 * η) := by
      field_simp [hη.ne']
      ring
    have hnonneg : 0 ≤ (1 - η * L) / (2 * η) := div_nonneg (sub_nonneg.2 hηL) (by positivity)
    linarith
  linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖istaStep gradf g η x - x‖)]

/-- **Three-point proximal-gradient inequality under `μ`-strong convexity.** For `L`-smooth,
`μ`-strongly convex `f`, closed proper convex `g`, `η > 0`, and any `z` with `g z ≠ ⊤`,
`F(istaStep gradf g η x) - F(z) ≤
  (1 / (2 η)) * ((1 - η μ) ‖x - z‖² - ‖istaStep gradf g η x - z‖² -
    (1 - η L) ‖istaStep gradf g η x - x‖²)`. -/
theorem proxGrad_three_point_stronglyConvex {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L μ η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hstrong : StrongConvexOn univ μ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (x : H) {z : H} (hz : g z ≠ ⊤) :
    TauCeti.compositeObj f g (istaStep gradf g η x) - TauCeti.compositeObj f g z ≤
      (1 / (2 * η)) * ((1 - η * μ) * ‖x - z‖ ^ 2 - ‖istaStep gradf g η x - z‖ ^ 2 -
        (1 - η * L) * ‖istaStep gradf g η x - x‖ ^ 2) := by
  have hτ : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have h3 := TauCeti.compositeObj_proxGradStep_sub_le (γ := η.toNNReal) (L := L) (μ := μ)
    hg.isProper hg.lowerSemicontinuous hg.convex_epigraph hτ
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v) x hz
  rwa [Real.coe_toNNReal η hη.le, ← istaStep_eq_proxGradStep gradf g hη.le] at h3

/-- **Three-point proximal-gradient inequality for convex `L`-smooth `f`.** -/
theorem proxGrad_three_point_convex {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (x : H) {z : H} (hz : g z ≠ ⊤) :
    TauCeti.compositeObj f g (istaStep gradf g η x) - TauCeti.compositeObj f g z ≤
      (1 / (2 * η)) * (‖x - z‖ ^ 2 - ‖istaStep gradf g η x - z‖ ^ 2 -
        (1 - η * L) * ‖istaStep gradf g η x - x‖ ^ 2) := by
  have hτ : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have h3 := TauCeti.compositeObj_proxGradStep_sub_le (γ := η.toNNReal) (L := L) (μ := 0)
    hg.isProper hg.lowerSemicontinuous hg.convex_epigraph hτ
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ by simpa using hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v) x hz
  rw [Real.coe_toNNReal η hη.le, ← istaStep_eq_proxGradStep gradf g hη.le] at h3
  simpa using h3

end DescentLemma

/-! ### ISTA `O(1 / k)` and strongly convex linear convergence rates -/

section IstaRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **General-step ISTA `O(1 / k)` convergence rate.** For `L`-smooth convex `f`, closed proper
convex `g`, step size `0 < η` with `η * L ≤ 1`, any `z` with `g z ≠ ⊤`, and `1 ≤ k`,
`F(x_k) - F(z) ≤ ‖x_0 - z‖² / (2 η k)`. -/
theorem ista_rate_inv_k_step {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (hηL : η * L ≤ 1)
    (x₀ : H) {z : H} (hz : g z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (istaSeq gradf g η x₀ k) - TauCeti.compositeObj f g z ≤
      ‖x₀ - z‖ ^ 2 / (2 * η * (k : ℝ)) := by
  have hτ : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have hrate := TauCeti.compositeObj_proxGradIter_sub_le (γ := η.toNNReal) (L := L)
    hg.isProper hg.lowerSemicontinuous hg.convex_epigraph hτ
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v)
    (by rwa [Real.coe_toNNReal η hη.le]) x₀ hz hk
  rwa [Real.coe_toNNReal η hη.le, ← istaSeq_eq_proxGradIter gradf g hη.le] at hrate

/-- **Non-asymptotic ISTA `O(1 / k)` convergence rate at step size `1 / L`.** For convex
`L`-smooth `f` (`0 < L`), closed proper convex `g`, any `xStar` with `g xStar ≠ ⊤`, and `1 ≤ k`,
`F(x_k) - F(x*) ≤ L ‖x_0 - x*‖² / (2 k)`. -/
theorem ista_rate_inv_k {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (x₀ : H) {xStar : H} (hxStar : g xStar ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (istaSeq gradf g (1 / L) x₀ k) - TauCeti.compositeObj f g xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 / (2 * (k : ℝ)) := by
  have hη : 0 < 1 / L := one_div_pos.2 hL
  have hηL : (1 / L) * L ≤ 1 := by rw [one_div_mul_cancel hL.ne']
  have hrate := ista_rate_inv_k_step hsmooth hconv hg hη hηL x₀ hxStar hk
  refine hrate.trans_eq ?_
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk)
  field_simp [hL.ne', hkne]

/-- **General-step linear iterate contraction of ISTA under `μ`-strong convexity.** -/
theorem ista_iterate_linear_rate_step {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L μ η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hstrong : StrongConvexOn univ μ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (hημ : η * μ ≤ 1) (hηL : η * L ≤ 1)
    {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ y : H, g y ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g y)
    (x₀ : H) (k : ℕ) :
    ‖istaSeq gradf g η x₀ k - xStar‖ ^ 2 ≤ (1 - η * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hτ : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have hrate := TauCeti.norm_proxGradIter_sub_sq_le (γ := η.toNNReal) (L := L) (μ := μ)
    hg.isProper hg.lowerSemicontinuous hg.convex_epigraph hτ
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v)
    (by rwa [Real.coe_toNNReal η hη.le]) (by rwa [Real.coe_toNNReal η hη.le])
    hxStar_dom hxStar_min x₀ k
  rwa [Real.coe_toNNReal η hη.le, ← istaSeq_eq_proxGradIter gradf g hη.le] at hrate

/-- **Linear iterate contraction of ISTA at step size `1 / L` under `μ`-strong convexity.** -/
theorem ista_iterate_linear_rate_stronglyConvex {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    {L μ : ℝ} (hL : 0 < L) (hμL : μ ≤ L) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hstrong : StrongConvexOn univ μ f) (hg : IsClosedProperConvex g)
    {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ y : H, g y ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g y)
    (x₀ : H) (k : ℕ) :
    ‖istaSeq gradf g (1 / L) x₀ k - xStar‖ ^ 2 ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hη : 0 < 1 / L := one_div_pos.2 hL
  have hημ : (1 / L) * μ ≤ 1 := by rwa [one_div_mul_eq_div, div_le_one hL]
  have hηL : (1 / L) * L ≤ 1 := by rw [one_div_mul_cancel hL.ne']
  have h := ista_iterate_linear_rate_step hsmooth hstrong hg hη hημ hηL
    hxStar_dom hxStar_min x₀ k
  rwa [one_div_mul_eq_div] at h

/-- **General-step linear objective convergence of ISTA under `μ`-strong convexity.** For `1 ≤ k`,
`F(x_k) - F(x*) ≤ (1 - η μ)^k / (2 η) * ‖x_0 - x*‖²`. -/
theorem ista_linear_rate_stronglyConvex_step {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    {L μ η : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hstrong : StrongConvexOn univ μ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (hημ : η * μ ≤ 1) (hηL : η * L ≤ 1)
    {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ y : H, g y ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g y)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (istaSeq gradf g η x₀ k) - TauCeti.compositeObj f g xStar ≤
      (1 - η * μ) ^ k / (2 * η) * ‖x₀ - xStar‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [istaSeq_succ]
  set xm := istaSeq gradf g η x₀ m
  have h3 := proxGrad_three_point_stronglyConvex hsmooth hstrong hg hη xm hxStar_dom
  have hstep : TauCeti.compositeObj f g (istaStep gradf g η xm) - TauCeti.compositeObj f g xStar ≤
      (1 / (2 * η)) * ((1 - η * μ) * ‖xm - xStar‖ ^ 2) := by
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [sq_nonneg ‖istaStep gradf g η xm - xStar‖,
      mul_nonneg (sub_nonneg.2 hηL) (sq_nonneg ‖istaStep gradf g η xm - xm‖)]
  have hiter := ista_iterate_linear_rate_step hsmooth hstrong hg hη hημ hηL hxStar_dom hxStar_min
    x₀ m
  have hcomb : (1 - η * μ) * ‖xm - xStar‖ ^ 2 ≤ (1 - η * μ) ^ (m + 1) * ‖x₀ - xStar‖ ^ 2 := by
    calc (1 - η * μ) * ‖xm - xStar‖ ^ 2
        ≤ (1 - η * μ) * ((1 - η * μ) ^ m * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hiter (sub_nonneg.2 hημ)
      _ = (1 - η * μ) ^ (m + 1) * ‖x₀ - xStar‖ ^ 2 := by ring
  exact (hstep.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))).trans_eq (by ring)

/-- **Linear convergence of ISTA under `μ`-strong convexity at step size `1 / L`.** For `L`-smooth,
`μ`-strongly convex `f` (`0 < L`, `μ ≤ L`), closed proper convex `g`, minimizer `xStar` on `dom g`,
and `1 ≤ k`, `F(x_k) - F(x*) ≤ (L / 2) * (1 - μ / L)^k * ‖x_0 - x*‖²`. -/
theorem ista_linear_rate_stronglyConvex {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L μ : ℝ}
    (hL : 0 < L) (hμL : μ ≤ L) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hstrong : StrongConvexOn univ μ f) (hg : IsClosedProperConvex g)
    {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ y : H, g y ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g y)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (istaSeq gradf g (1 / L) x₀ k) - TauCeti.compositeObj f g xStar ≤
      (L / 2) * (1 - μ / L) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hη : 0 < 1 / L := one_div_pos.2 hL
  have hημ : (1 / L) * μ ≤ 1 := by rwa [one_div_mul_eq_div, div_le_one hL]
  have hηL : (1 / L) * L ≤ 1 := by rw [one_div_mul_cancel hL.ne']
  have hrate := ista_linear_rate_stronglyConvex_step hsmooth hstrong hg hη hημ hηL
    hxStar_dom hxStar_min x₀ hk
  refine hrate.trans_eq ?_
  rw [one_div_mul_eq_div]
  field_simp [hL.ne']

end IstaRates

/-! ### Explicit Lyapunov energy decrement and FISTA / Nesterov `O(1 / (k + 1)²)` convergence -/

section FistaRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Explicit one-step Lyapunov energy decrement for FISTA.** For convex `L`-smooth `f`, closed
proper convex `g`, step size `0 < η` with `η * L ≤ 1`, any admissible Nesterov weight sequence `t`,
and any minimizer `xStar` on `dom g`, the Lyapunov energy `fistaEnergy` decreases at every step:
`E_{k+1}(x*) ≤ E_k(x*)`. -/
theorem fista_lyapunov_decrement {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L η : ℝ}
    {t : ℕ → ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (hηL : η * L ≤ 1)
    (ht : TauCeti.IsNesterovWeightSeq t) {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, g w ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w)
    (x₀ : H) (k : ℕ) :
    fistaEnergy f g η (fistaSeq gradf g η t x₀) t xStar (k + 1) ≤
      fistaEnergy f g η (fistaSeq gradf g η t x₀) t xStar k := by
  have hτ : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista gradf g η.toNNReal ht x₀
  have hanti := TauCeti.antitone_nesterovLyapunov_of_isMin
    hg.isProper hg.lowerSemicontinuous hg.convex_epigraph hτ
    (fun w y ↦ hsmooth.apply_le_add_inner_add_div_norm_sq y w)
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v)
    (by rwa [Real.coe_toNNReal η hη.le]) htraj hxStar_dom hxStar_min
  have hseq : fistaSeq gradf g η t x₀ = TauCeti.fistaX gradf g η.toNNReal t x₀ :=
    funext (fistaSeq_eq_fistaX gradf g hη.le t x₀)
  rw [hseq, fistaEnergy_eq_nesterovLyapunov f g hη.le, fistaEnergy_eq_nesterovLyapunov f g hη.le]
  exact hanti (Nat.le_succ k)

/-- **Lyapunov energy upper bound.** For any admissible Nesterov weight sequence `t` and minimizer
`xStar`, `fistaEnergy ... k ≤ ‖x_0 - x*‖²` for all `k : ℕ`. -/
theorem fista_lyapunov_le_init {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L η : ℝ} {t : ℕ → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (hη : 0 < η) (hηL : η * L ≤ 1)
    (ht : TauCeti.IsNesterovWeightSeq t) {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, g w ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w)
    (x₀ : H) (k : ℕ) :
    fistaEnergy f g η (fistaSeq gradf g η t x₀) t xStar k ≤ ‖x₀ - xStar‖ ^ 2 := by
  induction k with
  | zero => simp [fistaEnergy_zero]
  | succ m ih =>
    exact (fista_lyapunov_decrement hsmooth hconv hg hη hηL ht hxStar_dom hxStar_min x₀ m).trans ih

/-- **Beck–Teboulle / Nesterov `O(1 / (k + 1)²)` FISTA convergence theorem.** For convex `L`-smooth
`f` (`0 < L`), closed proper convex `g`, any admissible momentum schedule `t` satisfying
`TauCeti.IsNesterovWeightSeq t` and `∀ m, (m + 2) / 2 ≤ t m` (covering both the Beck–Teboulle
square-root schedule and the linear schedule `(k + 2) / 2`), minimizer `xStar` on `dom g`, and
`1 ≤ k`,
`F(x_k) - F(x*) ≤ 2 L ‖x_0 - x*‖² / (k + 1)²`. -/
theorem fista_rate_inv_k_sq {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L : ℝ} {t : ℕ → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (ht : TauCeti.IsNesterovWeightSeq t)
    (ht_lb : ∀ m : ℕ, ((m : ℝ) + 2) / 2 ≤ t m)
    {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, g w ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) t x₀ k) - TauCeti.compositeObj f g xStar ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hη : 0 < 1 / L := one_div_pos.2 hL
  have hηL : (1 / L) * L ≤ 1 := by rw [one_div_mul_cancel hL.ne']
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- Step 1: Bound `2 * (1 / L) * t_m² * (F(x_{m+1}) - F(x*))` by the initial Lyapunov energy.
  have hlyap := fista_lyapunov_le_init hsmooth hconv hg hη hηL ht hxStar_dom hxStar_min x₀ (m + 1)
  rw [fistaEnergy_succ] at hlyap
  have hdrop :
      2 * (1 / L) * t m ^ 2 *
        (TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) t x₀ (m + 1)) -
          TauCeti.compositeObj f g xStar) ≤ ‖x₀ - xStar‖ ^ 2 := by
    linarith [sq_nonneg ‖fistaSeq gradf g (1 / L) t x₀ m +
      t m • (fistaSeq gradf g (1 / L) t x₀ (m + 1) - fistaSeq gradf g (1 / L) t x₀ m) - xStar‖]
  -- Step 2: Apply the lower bound `(m + 2) / 2 ≤ t_m` using nonnegativity of the gap.
  have hnonneg :
      0 ≤ TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) t x₀ (m + 1)) -
        TauCeti.compositeObj f g xStar := by
    have hdom : g (fistaSeq gradf g (1 / L) t x₀ (m + 1)) ≠ ⊤ := by
      rw [fistaSeq_succ, istaStep_def]
      exact proxOp_apply_ne_top hg hη _
    exact sub_nonneg.2 (hxStar_min _ hdom)
  have htsq : (((m : ℝ) + 2) / 2) ^ 2 ≤ t m ^ 2 :=
    pow_le_pow_left₀ (by positivity) (ht_lb m) 2
  have hmul :
      2 * (1 / L) * (((m : ℝ) + 2) / 2) ^ 2 *
        (TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) t x₀ (m + 1)) -
          TauCeti.compositeObj f g xStar) ≤ ‖x₀ - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htsq (by positivity : (0 : ℝ) ≤ 2 * (1 / L))) hnonneg
    exact h1.trans hdrop
  -- Step 3: Clear `(m + 2)²` and `L` to obtain the `O(1 / (k + 1)²)` rate.
  have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast, le_div_iff₀ (by positivity)]
  have hmulL := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 * L)
  have hlhs :
      2 * L * (2 * (1 / L) * (((m : ℝ) + 2) / 2) ^ 2 *
        (TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) t x₀ (m + 1)) -
          TauCeti.compositeObj f g xStar)) =
      (TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) t x₀ (m + 1)) -
        TauCeti.compositeObj f g xStar) * ((m : ℝ) + 2) ^ 2 := by
    field_simp [hL.ne']
  linarith

/-- **FISTA `O(1 / (k + 1)²)` rate with the Beck–Teboulle square-root schedule.** Holds against
any reference point `z` with `g z ≠ ⊤` (without requiring `z` to be a global minimizer) for
`1 ≤ k`. -/
theorem fista_rate_inv_k_sq_beckTeboulle {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) (x₀ : H) {z : H} (hz : g z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) beckTeboulleWeight x₀ k) -
        TauCeti.compositeObj f g z ≤
      2 * L * ‖x₀ - z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hη : 0 < 1 / L := one_div_pos.2 hL
  have hτ : 0 < (1 / L).toNNReal := Real.toNNReal_pos.2 hη
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista gradf g (1 / L).toNNReal
    TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    hg.isProper hg.lowerSemicontinuous hg.convex_epigraph hτ
    (fun w y ↦ hsmooth.apply_le_add_inner_add_div_norm_sq y w)
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v)
    (by rw [Real.coe_toNNReal _ hη.le, one_div_mul_cancel hL.ne']) htraj hz hk
  rw [fistaSeq_eq_fistaX gradf g hη.le, beckTeboulleWeight_def]
  rw [TauCeti.fistaX_zero, Real.coe_toNNReal _ hη.le] at hrate
  refine hrate.trans_eq ?_
  have hkne : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hL.ne', hkne]

/-- **FISTA `O(1 / (k + 1)²)` rate with the linear momentum schedule `t_k = (k + 2) / 2`.** -/
theorem fista_rate_inv_k_sq_linearWeight {f : H → ℝ} {gradf : H → H} {g : H → EReal} {L : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hconv : ConvexOn ℝ univ f)
    (hg : IsClosedProperConvex g) {xStar : H} (hxStar_dom : g xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, g w ≠ ⊤ → TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (fistaSeq gradf g (1 / L) linearMomentumWeight x₀ k) -
        TauCeti.compositeObj f g xStar ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  fista_rate_inv_k_sq hL hsmooth hconv hg isNesterovWeightSeq_linearMomentumWeight
    (fun _ ↦ le_rfl) hxStar_dom hxStar_min x₀ hk

end FistaRates

/-! ### Concrete 2D composite LASSO example -/

-- Concrete 2D composite LASSO witness on `EuclideanSpace ℝ (Fin 2)` with `f(x) = ‖x - b‖² / 2`,
-- `g(x) = ‖x‖₁`, `b = (3, -1/2)`, unique minimizer `x* = (2, 0)`, and `istaStep gradf g 1 0 = x*`.
example :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -(1 / 2 : ℝ)]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - b‖ ^ 2 / 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - b
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ ((∑ i : Fin 2, |z i| : ℝ) : EReal)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    TauCeti.HasLipschitzGrad 1 f gradf ∧
      StrongConvexOn univ 1 f ∧
      IsClosedProperConvex g ∧
      g xStar ≠ ⊤ ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), g w ≠ ⊤ →
        TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w) ∧
      istaStep gradf g 1 0 = xStar := by
  intro b f gradf g xStar
  -- Step 1: Verify `1`-smoothness of `f(x) = ‖x - b‖² / 2`.
  have hsmooth : TauCeti.HasLipschitzGrad 1 f gradf := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have heq : (fun h : EuclideanSpace ℝ (Fin 2) ↦ f (x + h) - f x - innerSL ℝ (gradf x) h) =
          fun h ↦ ‖h‖ ^ 2 / 2 := by
        ext h
        have hsum : x + h - b = (x - b) + h := by abel
        simp only [f, gradf, innerSL_apply_apply, hsum, norm_add_sq_real]
        ring
      rw [heq, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards
        [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < 2 * c)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg h]
    · simp only [gradf, one_mul, sub_sub_sub_cancel_right, le_rfl]
  -- Step 2: Verify `1`-strong convexity of `f` via the parallelogram identity.
  have hstrong : StrongConvexOn univ 1 f := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hcomb : (a • x + b' • y) - b = a • (x - b) + b' • (y - b) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    have hdiff : (x - b) - (y - b) = x - y := sub_sub_sub_cancel_right x y b
    have hpara : ‖a • (x - b) + b' • (y - b)‖ ^ 2 + a * b' * ‖(x - b) - (y - b)‖ ^ 2 =
        a * ‖x - b‖ ^ 2 + b' * ‖y - b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb',
        real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      have h1 : a ^ 2 + a * b' = a := by nlinarith
      have h2 : b' ^ 2 + a * b' = b' := by nlinarith
      nlinarith
    rw [← hcomb, hdiff] at hpara
    linarith
  -- Step 3: Verify closed proper convexity of `‖·‖₁`, global optimality at `x*`, and `T₁(0) = x*`.
  have hg : IsClosedProperConvex g := isClosedProperConvex_l1Norm
  have hxStar_dom : g xStar ≠ ⊤ := EReal.coe_ne_top _
  have hprox : proxOp 1 g b = xStar := proxOp_l1Norm_finTwo_witness.2.1
  have hmin : ∀ w : EuclideanSpace ℝ (Fin 2), g w ≠ ⊤ →
      TauCeti.compositeObj f g xStar ≤ TauCeti.compositeObj f g w := by
    intro w _
    have hpm := ((proxOp_eq_iff_isMinOn (x := b) hg one_pos).1 hprox.symm) (mem_univ w)
    simp only [Set.mem_ofPred_eq, g, ← EReal.coe_add, EReal.coe_le_coe_iff, mul_one] at hpm
    simp only [TauCeti.compositeObj_def, f, g, EReal.toReal_coe]
    rw [norm_sub_rev xStar b, norm_sub_rev w b]
    linarith
  have hstep : istaStep gradf g 1 0 = xStar := by
    rw [istaStep_def]
    simpa [gradf] using hprox
  exact ⟨hsmooth, hstrong, hg, hxStar_dom, hmin, hstep⟩

end Optimization.ProxMoreau

end PaperLib

end
