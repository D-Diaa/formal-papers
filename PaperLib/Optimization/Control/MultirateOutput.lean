/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.ZeroOrderHold

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

/-!
# Multirate Output Feedback (MROF) Lifting and Deadbeat State Reconstruction

This module develops multirate output feedback (MROF) lifting, observability Gramian
invertibility, exact one-step deadbeat state reconstruction, and continuous-time zero-order hold
(ZOH) fast-to-slow compatibility for discrete-time linear systems over $\mathbb{R}$. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `Matrix.mrofStateMat`, `Matrix.mrofInputMat`, `Matrix.mrofDistMat`: fast-to-slow lifted state,
  control, and disturbance matrices over $\mathbb{R}$.
* `Matrix.mrofObsStack`, `Matrix.mrofInputStack`, `Matrix.mrofDistStack`: lifted multirate output
  stack matrices over `Fin N × p`.
* `Matrix.disturbedTrajectory`, `Matrix.mrofOutputStack`: fast-rate disturbed discrete-time state
  trajectory and $N$-step stacked output vector.
* `Matrix.mrofStateGainY`, `Matrix.mrofStateGainW`, `Matrix.mrofStateGainD`: deadbeat MROF
  state estimator gains for output stacks, control feedthrough, and disturbance feedthrough.

## Main results

* `Matrix.disturbedTrajectory_block_substep`, `Matrix.mrof_slow_state_eq`,
  `Matrix.mrof_output_stack_eq`: sub-step variation-of-constants formula and exact slow-rate state
  and output lifting under $N$-block-constant inputs.
* `Matrix.mrofObsStack_transpose_mul_eq_observabilityGramian`,
  `Matrix.mrofObsStack_mulVec_injective`, `Matrix.posDef_mrofObsStack_transpose_mul`,
  `Matrix.isUnit_mrofObsStack_transpose_mul`: identification of $C_0^\top C_0$ with the $N$-step
  observability Gramian, injectivity, positive definiteness, and invertibility under
  `Matrix.IsObservable Φ C` and `Fintype.card n ≤ N`.
* `Matrix.mrofStateGainY_mul_mrofObsStack`, `Matrix.mrof_state_reconstruction`,
  `Matrix.mrof_fast_state_reconstruction`: deadbeat consistency and exact one-step state
  reconstruction for slow-rate and fast-rate trajectories.
* `Dynamics.zohStateMat_nat_mul`, `Dynamics.zohInputMat_add`, `Dynamics.zohInputMat_nat_mul`,
  `Dynamics.controlTrajectory_zoh_nat_mul`: continuous-time ZOH fast-to-slow compatibility.

## References

* T. Kailath, *Linear Systems*, Prentice-Hall, 1980.
* R. W. Brockett, *Finite Dimensional Linear Systems*, Society for Industrial and Applied
  Mathematics, 2015, `doi:10.1137/1.9781611973884`, ISBN 9781611973877.
* E. Trélat and L. Bourdin, *Optimal sampled-data control, and generalizations on time scales*,
  Math. Control Relat. Fields **6** (2016), 53–94, `doi:10.3934/mcrf.2016.6.53`.
* E. K.-W. Chu, H.-Y. Fan, W.-W. Lin, and C.-S. Wang, *Structure-preserving algorithms for
  periodic discrete-time algebraic Riccati equations*, Internat. J. Control **77** (2004),
  767–788, `doi:10.1080/00207170410001714988`.
-/

public section

namespace Matrix

/-! ### 1. Fast-to-slow lifted matrices and multirate output stack matrices -/

section LiftedMatrices

variable {n m p q : Type*} [Fintype n] [DecidableEq n]

/-- Slow-rate state transition matrix $\Phi_\tau = \Phi^N \in M_n(\mathbb{R})$ over a multirate
horizon $N \in \mathbb{N}$. -/
@[expose] def mrofStateMat (Φ : Matrix n n ℝ) (N : ℕ) : Matrix n n ℝ :=
  Φ ^ N

/-- Definitional expression for `Matrix.mrofStateMat`. -/
theorem mrofStateMat_def (Φ : Matrix n n ℝ) (N : ℕ) :
    mrofStateMat Φ N = Φ ^ N := rfl

/-- Entrywise evaluation of `Matrix.mrofStateMat`. -/
@[simp, grind =]
lemma mrofStateMat_apply (Φ : Matrix n n ℝ) (N : ℕ) (i j : n) :
    mrofStateMat Φ N i j = (Φ ^ N) i j := rfl

/-- At multirate ratio $N = 0$, `Matrix.mrofStateMat` equals the identity matrix $I_n$. -/
theorem mrofStateMat_zero (Φ : Matrix n n ℝ) :
    mrofStateMat Φ 0 = 1 :=
  pow_zero Φ

/-- At multirate ratio $N = 1$, `Matrix.mrofStateMat` equals $\Phi$. -/
theorem mrofStateMat_one (Φ : Matrix n n ℝ) :
    mrofStateMat Φ 1 = Φ :=
  pow_one Φ

/-- Slow-rate control input matrix $\Gamma_\tau = \bigl(\sum_{i=0}^{N-1} \Phi^i\bigr) \Gamma$
in $M_{n \times m}(\mathbb{R})$. -/
@[expose] def mrofInputMat (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (N : ℕ) : Matrix n m ℝ :=
  (∑ i ∈ Finset.range N, Φ ^ i) * Γ

/-- Definitional expression for `Matrix.mrofInputMat`. -/
theorem mrofInputMat_def (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (N : ℕ) :
    mrofInputMat Φ Γ N = (∑ i ∈ Finset.range N, Φ ^ i) * Γ := rfl

/-- Entrywise evaluation of `Matrix.mrofInputMat`. -/
@[simp, grind =]
lemma mrofInputMat_apply (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (N : ℕ) (i : n) (j : m) :
    mrofInputMat Φ Γ N i j = ((∑ k ∈ Finset.range N, Φ ^ k) * Γ) i j := rfl

/-- At multirate ratio $N = 0$, `Matrix.mrofInputMat` vanishes. -/
theorem mrofInputMat_zero (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) :
    mrofInputMat Φ Γ 0 = 0 := by
  simp [mrofInputMat_def]

/-- One-step recursion for `Matrix.mrofInputMat`. -/
theorem mrofInputMat_succ (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (N : ℕ) :
    mrofInputMat Φ Γ (N + 1) = mrofInputMat Φ Γ N + Φ ^ N * Γ := by
  rw [mrofInputMat_def, mrofInputMat_def, Finset.sum_range_succ, Matrix.add_mul]

/-- Slow-rate disturbance input matrix $D_\tau = \bigl(\sum_{i=0}^{N-1} \Phi^i\bigr) D$
in $M_{n \times q}(\mathbb{R})$, defined as `Matrix.mrofInputMat Φ D N`. -/
@[expose] def mrofDistMat (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) (N : ℕ) : Matrix n q ℝ :=
  mrofInputMat Φ D N

/-- Definitional expression for `Matrix.mrofDistMat`. -/
theorem mrofDistMat_def (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) (N : ℕ) :
    mrofDistMat Φ D N = (∑ i ∈ Finset.range N, Φ ^ i) * D := rfl

/-- Entrywise evaluation of `Matrix.mrofDistMat`. -/
@[simp, grind =]
lemma mrofDistMat_apply (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) (N : ℕ) (i : n) (j : q) :
    mrofDistMat Φ D N i j = ((∑ k ∈ Finset.range N, Φ ^ k) * D) i j := rfl

/-- At multirate ratio $N = 0$, `Matrix.mrofDistMat` vanishes. -/
theorem mrofDistMat_zero (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) :
    mrofDistMat Φ D 0 = 0 :=
  mrofInputMat_zero Φ D

/-- One-step recursion for `Matrix.mrofDistMat`. -/
theorem mrofDistMat_succ (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) (N : ℕ) :
    mrofDistMat Φ D (N + 1) = mrofDistMat Φ D N + Φ ^ N * D :=
  mrofInputMat_succ Φ D N

/-- Lifted multirate observability stack matrix $C_0 \in M_{(N \times p) \times n}(\mathbb{R})$
with $j$-th block row $C \Phi^j$ for $j \in \mathrm{Fin}\,N$. -/
@[expose] def mrofObsStack (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (N : ℕ) :
    Matrix (Fin N × p) n ℝ :=
  Matrix.of fun r c ↦ (C * Φ ^ r.1.1) r.2 c

/-- Definitional expression for `Matrix.mrofObsStack`. -/
theorem mrofObsStack_def (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (N : ℕ) :
    mrofObsStack C Φ N = Matrix.of fun r c ↦ (C * Φ ^ r.1.1) r.2 c := rfl

/-- Entrywise evaluation of `Matrix.mrofObsStack`. -/
@[simp, grind =]
lemma mrofObsStack_apply (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (N : ℕ)
    (r : Fin N × p) (c : n) :
    mrofObsStack C Φ N r c = (C * Φ ^ r.1.1) r.2 c := rfl

/-- Action of `Matrix.mrofObsStack C Φ N` on a state vector $v \in \mathbb{R}^n$. -/
theorem mrofObsStack_mulVec_apply (C : Matrix p n ℝ) (Φ : Matrix n n ℝ)
    (N : ℕ) (v : n → ℝ) (r : Fin N × p) :
    (mrofObsStack C Φ N *ᵥ v) r = ((C * Φ ^ r.1.1) *ᵥ v) r.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- Lifted multirate control-to-output stack matrix $D_0 \in M_{(N \times p) \times m}(\mathbb{R})$
with $j$-th block row $C \bigl(\sum_{i=0}^{j-1} \Phi^i\bigr) \Gamma$ for $j \in \mathrm{Fin}\,N$. -/
@[expose] def mrofInputStack (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (N : ℕ) : Matrix (Fin N × p) m ℝ :=
  Matrix.of fun r c ↦ (C * ((∑ i ∈ Finset.range r.1.1, Φ ^ i) * Γ)) r.2 c

/-- Definitional expression for `Matrix.mrofInputStack`. -/
theorem mrofInputStack_def (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (N : ℕ) :
    mrofInputStack C Φ Γ N =
      Matrix.of fun r c ↦ (C * ((∑ i ∈ Finset.range r.1.1, Φ ^ i) * Γ)) r.2 c := rfl

/-- Entrywise evaluation of `Matrix.mrofInputStack`. -/
@[simp, grind =]
lemma mrofInputStack_apply (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (N : ℕ) (r : Fin N × p) (c : m) :
    mrofInputStack C Φ Γ N r c =
      (C * ((∑ i ∈ Finset.range r.1.1, Φ ^ i) * Γ)) r.2 c := rfl

/-- Action of `Matrix.mrofInputStack C Φ Γ N` on a control vector $u \in \mathbb{R}^m$. -/
theorem mrofInputStack_mulVec_apply [Fintype m] (C : Matrix p n ℝ)
    (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (N : ℕ) (u : m → ℝ) (r : Fin N × p) :
    (mrofInputStack C Φ Γ N *ᵥ u) r = ((C * mrofInputMat Φ Γ r.1.1) *ᵥ u) r.2 := by
  simp [Matrix.mulVec, dotProduct, mrofInputMat_def]

/-- Lifted multirate disturbance-to-output stack matrix
$D_y \in M_{(N \times p) \times q}(\mathbb{R})$ with $j$-th block row
$C \bigl(\sum_{i=0}^{j-1} \Phi^i\bigr) D$ for $j \in \mathrm{Fin}\,N$,
defined as `Matrix.mrofInputStack C Φ D N`. -/
@[expose] def mrofDistStack (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) (N : ℕ) :
    Matrix (Fin N × p) q ℝ :=
  mrofInputStack C Φ D N

/-- Definitional expression for `Matrix.mrofDistStack`. -/
theorem mrofDistStack_def (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (D : Matrix n q ℝ)
    (N : ℕ) :
    mrofDistStack C Φ D N =
      Matrix.of fun r c ↦ (C * ((∑ i ∈ Finset.range r.1.1, Φ ^ i) * D)) r.2 c := rfl

/-- Entrywise evaluation of `Matrix.mrofDistStack`. -/
@[simp, grind =]
lemma mrofDistStack_apply (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (D : Matrix n q ℝ)
    (N : ℕ) (r : Fin N × p) (c : q) :
    mrofDistStack C Φ D N r c =
      (C * ((∑ i ∈ Finset.range r.1.1, Φ ^ i) * D)) r.2 c := rfl

/-- Action of `Matrix.mrofDistStack C Φ D N` on a disturbance vector $v \in \mathbb{R}^q$. -/
theorem mrofDistStack_mulVec_apply [Fintype q] (C : Matrix p n ℝ)
    (Φ : Matrix n n ℝ) (D : Matrix n q ℝ) (N : ℕ) (v : q → ℝ) (r : Fin N × p) :
    (mrofDistStack C Φ D N *ᵥ v) r = ((C * mrofDistMat Φ D r.1.1) *ᵥ v) r.2 :=
  mrofInputStack_mulVec_apply C Φ D N v r

end LiftedMatrices

/-! ### 2. Fast-rate disturbed trajectory and slow-rate multirate lifting -/

section TrajectoryLifting

variable {n m p q : Type*} [Fintype n] [Fintype m] [Fintype q]

/-- Fast-rate discrete-time linear state trajectory $z(t)$ starting at $z_0 \in \mathbb{R}^n$
under state matrix $\Phi$, control matrix $\Gamma$, disturbance matrix $D$, control sequence
$w : \mathbb{N} \to \mathbb{R}^m$, and disturbance sequence $d : \mathbb{N} \to \mathbb{R}^q$,
defined recursively by $z(0) = z_0$ and $z(t + 1) = \Phi z(t) + \Gamma w(t) + D d(t)$. -/
@[expose] def disturbedTrajectory (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (D : Matrix n q ℝ)
    (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) : ℕ → n → ℝ
  | 0 => z₀
  | t + 1 => Φ *ᵥ disturbedTrajectory Φ Γ D z₀ w d t + Γ *ᵥ w t + D *ᵥ d t

/-- Structural recursion characterization of `Matrix.disturbedTrajectory`. -/
theorem disturbedTrajectory_def (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (D : Matrix n q ℝ)
    (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) :
    disturbedTrajectory Φ Γ D z₀ w d =
      Nat.rec z₀ (fun t zt ↦ Φ *ᵥ zt + Γ *ᵥ w t + D *ᵥ d t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [disturbedTrajectory, ih]

/-- Initial state evaluation of `Matrix.disturbedTrajectory`. -/
@[simp, grind =]
lemma disturbedTrajectory_zero (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (D : Matrix n q ℝ)
    (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) :
    disturbedTrajectory Φ Γ D z₀ w d 0 = z₀ := rfl

/-- One-step transition identity for `Matrix.disturbedTrajectory`. -/
@[simp, grind =]
lemma disturbedTrajectory_succ (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (D : Matrix n q ℝ)
    (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) (t : ℕ) :
    disturbedTrajectory Φ Γ D z₀ w d (t + 1) =
      Φ *ᵥ disturbedTrajectory Φ Γ D z₀ w d t + Γ *ᵥ w t + D *ᵥ d t := rfl

/-- Time-shift semigroup property of `Matrix.disturbedTrajectory`. -/
theorem disturbedTrajectory_add (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ) (D : Matrix n q ℝ)
    (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) (t s : ℕ) :
    disturbedTrajectory Φ Γ D z₀ w d (t + s) =
      disturbedTrajectory Φ Γ D (disturbedTrajectory Φ Γ D z₀ w d t)
        (fun r ↦ w (t + r)) (fun r ↦ d (t + r)) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, disturbedTrajectory_succ, disturbedTrajectory_succ, ih]

private lemma mulVec_sum_pow_mul {k : Type*} [Fintype k] [DecidableEq n]
    (Φ : Matrix n n ℝ) (M : Matrix n k ℝ) (u : ℕ → k → ℝ) (s : ℕ) :
    Φ *ᵥ ∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * M) *ᵥ u r =
      ∑ r ∈ Finset.range s, (Φ ^ (s - r) * M) *ᵥ u r := by
  rw [show Φ *ᵥ ∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * M) *ᵥ u r =
    ∑ r ∈ Finset.range s, Φ *ᵥ ((Φ ^ (s - 1 - r) * M) *ᵥ u r) from
      map_sum Φ.mulVecLin _ _]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrs : r < s := Finset.mem_range.mp hr
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
    show s - r = s - 1 - r + 1 by omega]

private lemma sum_pow_mul_const_block {k : Type*} [Fintype k] [DecidableEq n]
    (Φ : Matrix n n ℝ) (M : Matrix n k ℝ) (u : ℕ → k → ℝ) (u_slow : k → ℝ)
    {N s : ℕ} (hs : s ≤ N) (hu : ∀ j : Fin N, u j.1 = u_slow) :
    (∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * M) *ᵥ u r) =
      ((∑ i ∈ Finset.range s, Φ ^ i) * M) *ᵥ u_slow := by
  have hcongr :
      (∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * M) *ᵥ u r) =
        ∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * M) *ᵥ u_slow := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r < N := lt_of_lt_of_le (Finset.mem_range.mp hr) hs
    rw [hu ⟨r, hrN⟩]
  have hsum : (∑ r ∈ Finset.range s, Φ ^ (s - 1 - r) * M) =
      (∑ r ∈ Finset.range s, Φ ^ (s - 1 - r)) * M := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hcongr, ← Matrix.sum_mulVec, hsum, Finset.sum_range_reflect (fun i ↦ Φ ^ i) s]

/-- Discrete-time variation-of-constants expansion for `Matrix.disturbedTrajectory`:
$z(s) = \Phi^s z_0 + \sum_{r=0}^{s-1} \Phi^{s - 1 - r} \Gamma w(r)
+ \sum_{r=0}^{s-1} \Phi^{s - 1 - r} D d(r)$. -/
theorem disturbedTrajectory_eq_pow_add_sum [DecidableEq n] (Φ : Matrix n n ℝ)
    (Γ : Matrix n m ℝ) (D : Matrix n q ℝ) (z₀ : n → ℝ) (w : ℕ → m → ℝ)
    (d : ℕ → q → ℝ) (s : ℕ) :
    disturbedTrajectory Φ Γ D z₀ w d s =
      (Φ ^ s) *ᵥ z₀ +
        ∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * Γ) *ᵥ w r +
        ∑ r ∈ Finset.range s, (Φ ^ (s - 1 - r) * D) *ᵥ d r := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [disturbedTrajectory_succ, ih, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.one_mul,
      mulVec_sum_pow_mul Φ Γ w s, mulVec_sum_pow_mul Φ D d s]
    abel

/-- Sub-step state formula within each $N$-step slow interval whenever `w` and `d` are held
constant on each $N$-block: for every $k \in \mathbb{N}$ and every $s \le N$,
$z(k N + s) = \Phi^s z(k N) + \Gamma_s w_{\mathrm{slow}}(k) + D_s d_{\mathrm{slow}}(k)$. -/
theorem disturbedTrajectory_block_substep [DecidableEq n] (Φ : Matrix n n ℝ)
    (Γ : Matrix n m ℝ) (D : Matrix n q ℝ) (z₀ : n → ℝ) (w : ℕ → m → ℝ)
    (d : ℕ → q → ℝ) (N : ℕ) (w_slow : ℕ → m → ℝ) (d_slow : ℕ → q → ℝ)
    (hw : ∀ k (j : Fin N), w (k * N + j.1) = w_slow k)
    (hd : ∀ k (j : Fin N), d (k * N + j.1) = d_slow k)
    (k : ℕ) {s : ℕ} (hs : s ≤ N) :
    disturbedTrajectory Φ Γ D z₀ w d (k * N + s) =
      mrofStateMat Φ s *ᵥ disturbedTrajectory Φ Γ D z₀ w d (k * N) +
        mrofInputMat Φ Γ s *ᵥ w_slow k +
        mrofDistMat Φ D s *ᵥ d_slow k := by
  rw [disturbedTrajectory_add, disturbedTrajectory_eq_pow_add_sum,
    sum_pow_mul_const_block Φ Γ (fun r ↦ w (k * N + r)) (w_slow k) hs (hw k),
    sum_pow_mul_const_block Φ D (fun r ↦ d (k * N + r)) (d_slow k) hs (hd k),
    ← mrofStateMat_def, ← mrofInputMat_def, ← mrofDistMat_def]

/-- **Slow-rate lifted state equation**: when `w` and `d` are constant on each $N$-block, the
sampled slow-rate state $z_{\mathrm{slow}}(k) = z(k N)$ satisfies
$z_{\mathrm{slow}}(k + 1) = \Phi_\tau z_{\mathrm{slow}}(k) + \Gamma_\tau w_{\mathrm{slow}}(k)
+ D_\tau d_{\mathrm{slow}}(k)$. -/
theorem mrof_slow_state_eq [DecidableEq n] (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (D : Matrix n q ℝ) (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) (N : ℕ)
    (w_slow : ℕ → m → ℝ) (d_slow : ℕ → q → ℝ)
    (hw : ∀ k (j : Fin N), w (k * N + j.1) = w_slow k)
    (hd : ∀ k (j : Fin N), d (k * N + j.1) = d_slow k) (k : ℕ) :
    let z := disturbedTrajectory Φ Γ D z₀ w d
    let z_slow : ℕ → n → ℝ := fun t ↦ z (t * N)
    z_slow (k + 1) =
      mrofStateMat Φ N *ᵥ z_slow k +
        mrofInputMat Φ Γ N *ᵥ w_slow k +
        mrofDistMat Φ D N *ᵥ d_slow k := by
  intro z z_slow
  change z ((k + 1) * N) = _
  rw [Nat.succ_mul]
  exact disturbedTrajectory_block_substep Φ Γ D z₀ w d N w_slow d_slow hw hd k le_rfl

/-- Stacked multirate output vector $Y_{k+1} \in \mathbb{R}^{N \times p}$ collecting the $N$
fast-rate outputs $C z(k N + j)$ for $j \in \mathrm{Fin}\,N$ over the $k$-th slow period. -/
@[expose] def mrofOutputStack (C : Matrix p n ℝ) (z : ℕ → n → ℝ) (N k : ℕ) : Fin N × p → ℝ :=
  fun r ↦ (C *ᵥ z (k * N + r.1.1)) r.2

/-- Definitional expression for `Matrix.mrofOutputStack`. -/
theorem mrofOutputStack_def (C : Matrix p n ℝ) (z : ℕ → n → ℝ) (N k : ℕ) :
    mrofOutputStack C z N k = fun r ↦ (C *ᵥ z (k * N + r.1.1)) r.2 := rfl

/-- Entrywise evaluation of `Matrix.mrofOutputStack`. -/
@[simp, grind =]
lemma mrofOutputStack_apply (C : Matrix p n ℝ) (z : ℕ → n → ℝ) (N k : ℕ)
    (r : Fin N × p) :
    mrofOutputStack C z N k r = (C *ᵥ z (k * N + r.1.1)) r.2 := rfl

/-- **Slow-rate lifted output equation**: when `w` and `d` are constant on each $N$-block, the
stacked output vector `Matrix.mrofOutputStack C z N k` satisfies
$Y_{k+1} = C_0 z_{\mathrm{slow}}(k) + D_0 w_{\mathrm{slow}}(k) + D_y d_{\mathrm{slow}}(k)$. -/
theorem mrof_output_stack_eq [DecidableEq n] (Φ : Matrix n n ℝ)
    (Γ : Matrix n m ℝ) (D : Matrix n q ℝ) (C : Matrix p n ℝ) (z₀ : n → ℝ)
    (w : ℕ → m → ℝ) (d : ℕ → q → ℝ) (N : ℕ) (w_slow : ℕ → m → ℝ)
    (d_slow : ℕ → q → ℝ) (hw : ∀ k (j : Fin N), w (k * N + j.1) = w_slow k)
    (hd : ∀ k (j : Fin N), d (k * N + j.1) = d_slow k) (k : ℕ) :
    let z := disturbedTrajectory Φ Γ D z₀ w d
    let z_slow : ℕ → n → ℝ := fun t ↦ z (t * N)
    mrofOutputStack C z N k =
      mrofObsStack C Φ N *ᵥ z_slow k +
        mrofInputStack C Φ Γ N *ᵥ w_slow k +
        mrofDistStack C Φ D N *ᵥ d_slow k := by
  intro z z_slow
  ext ⟨j, i⟩
  simp only [Pi.add_apply, mrofOutputStack_apply, mrofObsStack_mulVec_apply,
    mrofInputStack_mulVec_apply, mrofDistStack_mulVec_apply]
  have hsub :=
    disturbedTrajectory_block_substep Φ Γ D z₀ w d N w_slow d_slow hw hd k j.isLt.le
  dsimp only [z, z_slow]
  rw [hsub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mrofStateMat_def]
  rfl

end TrajectoryLifting

/-! ### 3. Observability Gramian invertibility and deadbeat state reconstruction -/

section DeadbeatReconstruction

variable {n m p q : Type*} [Fintype n] [DecidableEq n]

/-- Identification of the normal matrix $C_0^\top C_0$ with the $N$-step Kalman observability
Gramian $W_o(\Phi, C, N)$. -/
theorem mrofObsStack_transpose_mul_eq_observabilityGramian [Fintype p]
    (C : Matrix p n ℝ) (Φ : Matrix n n ℝ) (N : ℕ) :
    (mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N = observabilityGramian Φ C N := by
  ext i j
  rw [observabilityGramian_def, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mrofObsStack_apply]

/-- If $(\Phi, C)$ is observable and $|n| \le N$, multiplication by `Matrix.mrofObsStack C Φ N`
is injective on $\mathbb{R}^n$. -/
theorem mrofObsStack_mulVec_injective [Finite p] {Φ : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : IsObservable Φ C) {N : ℕ} (hN : Fintype.card n ≤ N) :
    Function.Injective (mrofObsStack C Φ N).mulVec := by
  let instP : Fintype p := Fintype.ofFinite p
  have hinj : Function.Injective (observabilityMatrix Φ C).mulVec :=
    (observabilityRank_eq_card_iff_mulVec_injective Φ C).mp
      ((observabilityRank_eq_card_iff_isObservable Φ C).mpr hobs)
  intro v₁ v₂ hv
  apply hinj
  ext ⟨t, r⟩
  have htN : t.1 < N := lt_of_lt_of_le t.isLt hN
  have htr := congr_fun hv (⟨t.1, htN⟩, r)
  rw [mrofObsStack_mulVec_apply, mrofObsStack_mulVec_apply] at htr
  simpa only [observabilityMatrix_mulVec_apply] using htr

/-- **Observability Gramian positive definiteness**: if $(\Phi, C)$ is observable and
$|n| \le N$, then $C_0^\top C_0 \succ 0$ in $M_n(\mathbb{R})$. -/
theorem posDef_mrofObsStack_transpose_mul [Fintype p] {Φ : Matrix n n ℝ}
    {C : Matrix p n ℝ} (hobs : IsObservable Φ C) {N : ℕ} (hN : Fintype.card n ≤ N) :
    ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (mrofObsStack C Φ N)
      (mrofObsStack_mulVec_injective hobs hN)

/-- **Observability Gramian invertibility**: if $(\Phi, C)$ is observable and $|n| \le N$,
then $C_0^\top C_0$ is invertible (`IsUnit`) in $M_n(\mathbb{R})$. -/
theorem isUnit_mrofObsStack_transpose_mul [Fintype p] {Φ : Matrix n n ℝ}
    {C : Matrix p n ℝ} (hobs : IsObservable Φ C) {N : ℕ} (hN : Fintype.card n ≤ N) :
    IsUnit ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N) :=
  (posDef_mrofObsStack_transpose_mul hobs hN).isUnit

/-- Deadbeat MROF output-stack state estimator gain
$L_y = \Phi_\tau (C_0^\top C_0)^{-1} C_0^\top \in M_{n \times (N \times p)}(\mathbb{R})$. -/
@[expose] noncomputable def mrofStateGainY [Fintype p] (Φ : Matrix n n ℝ) (C : Matrix p n ℝ)
    (N : ℕ) : Matrix n (Fin N × p) ℝ :=
  mrofStateMat Φ N *
    (((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N)⁻¹ * (mrofObsStack C Φ N)ᵀ)

/-- Definitional expression for `Matrix.mrofStateGainY`. -/
theorem mrofStateGainY_def [Fintype p] (Φ : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    mrofStateGainY Φ C N =
      mrofStateMat Φ N *
        (((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N)⁻¹ * (mrofObsStack C Φ N)ᵀ) := rfl

/-- Entrywise evaluation of `Matrix.mrofStateGainY`. -/
@[simp, grind =]
lemma mrofStateGainY_apply [Fintype p] (Φ : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ)
    (i : n) (r : Fin N × p) :
    mrofStateGainY Φ C N i r =
      (mrofStateMat Φ N *
        (((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N)⁻¹ * (mrofObsStack C Φ N)ᵀ)) i r := rfl

/-- Deadbeat MROF control-feedthrough state estimator gain
$L_w = \Gamma_\tau - L_y D_0 \in M_{n \times m}(\mathbb{R})$. -/
@[expose] noncomputable def mrofStateGainW [Fintype p] (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : ℕ) : Matrix n m ℝ :=
  mrofInputMat Φ Γ N - mrofStateGainY Φ C N * mrofInputStack C Φ Γ N

/-- Definitional expression for `Matrix.mrofStateGainW`. -/
theorem mrofStateGainW_def [Fintype p] (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : ℕ) :
    mrofStateGainW Φ Γ C N =
      mrofInputMat Φ Γ N - mrofStateGainY Φ C N * mrofInputStack C Φ Γ N := rfl

/-- Entrywise evaluation of `Matrix.mrofStateGainW`. -/
@[simp, grind =]
lemma mrofStateGainW_apply [Fintype p] (Φ : Matrix n n ℝ) (Γ : Matrix n m ℝ)
    (C : Matrix p n ℝ) (N : ℕ) (i : n) (j : m) :
    mrofStateGainW Φ Γ C N i j =
      (mrofInputMat Φ Γ N - mrofStateGainY Φ C N * mrofInputStack C Φ Γ N) i j := rfl

/-- Deadbeat MROF disturbance-feedthrough state estimator gain
$L_d = D_\tau - L_y D_y \in M_{n \times q}(\mathbb{R})$. -/
@[expose] noncomputable def mrofStateGainD [Fintype p] (Φ : Matrix n n ℝ) (D : Matrix n q ℝ)
    (C : Matrix p n ℝ) (N : ℕ) : Matrix n q ℝ :=
  mrofDistMat Φ D N - mrofStateGainY Φ C N * mrofDistStack C Φ D N

/-- Definitional expression for `Matrix.mrofStateGainD`. -/
theorem mrofStateGainD_def [Fintype p] (Φ : Matrix n n ℝ) (D : Matrix n q ℝ)
    (C : Matrix p n ℝ) (N : ℕ) :
    mrofStateGainD Φ D C N =
      mrofDistMat Φ D N - mrofStateGainY Φ C N * mrofDistStack C Φ D N := rfl

/-- Entrywise evaluation of `Matrix.mrofStateGainD`. -/
@[simp, grind =]
lemma mrofStateGainD_apply [Fintype p] (Φ : Matrix n n ℝ) (D : Matrix n q ℝ)
    (C : Matrix p n ℝ) (N : ℕ) (i : n) (j : q) :
    mrofStateGainD Φ D C N i j =
      (mrofDistMat Φ D N - mrofStateGainY Φ C N * mrofDistStack C Φ D N) i j := rfl

/-- Deadbeat consistency identity $L_y C_0 = \Phi_\tau$ whenever $C_0^\top C_0$ is invertible. -/
theorem mrofStateGainY_mul_mrofObsStack [Fintype p] (Φ : Matrix n n ℝ) (C : Matrix p n ℝ)
    (N : ℕ) (hunit : IsUnit ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N)) :
    mrofStateGainY Φ C N * mrofObsStack C Φ N = mrofStateMat Φ N := by
  have hdet : IsUnit ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [mrofStateGainY_def, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Single-step deadbeat MROF state reconstruction identity. -/
theorem mrof_state_reconstruction_step [Fintype m] [Fintype p] [Fintype q]
    {Φ : Matrix n n ℝ} {Γ : Matrix n m ℝ} {D : Matrix n q ℝ} {C : Matrix p n ℝ}
    {N : ℕ} (hunit : IsUnit ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N))
    {z_curr z_next : n → ℝ} {w_curr : m → ℝ} {d_curr : q → ℝ}
    {Y_next : Fin N × p → ℝ}
    (hz : z_next =
      mrofStateMat Φ N *ᵥ z_curr + mrofInputMat Φ Γ N *ᵥ w_curr +
        mrofDistMat Φ D N *ᵥ d_curr)
    (hY : Y_next =
      mrofObsStack C Φ N *ᵥ z_curr + mrofInputStack C Φ Γ N *ᵥ w_curr +
        mrofDistStack C Φ D N *ᵥ d_curr) :
    z_next =
      mrofStateGainW Φ Γ C N *ᵥ w_curr +
        mrofStateGainY Φ C N *ᵥ Y_next +
        mrofStateGainD Φ D C N *ᵥ d_curr := by
  have hLyC0 : mrofStateGainY Φ C N * mrofObsStack C Φ N = mrofStateMat Φ N :=
    mrofStateGainY_mul_mrofObsStack Φ C N hunit
  rw [hY, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, hLyC0,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mrofStateGainW_def, mrofStateGainD_def,
    Matrix.sub_mulVec, Matrix.sub_mulVec, hz]
  abel

/-- **Exact one-step deadbeat MROF state reconstruction**: whenever $C_0^\top C_0$ is invertible,
any slow-rate trajectory $(z, Y)$ governed by $(\Phi_\tau, \Gamma_\tau, D_\tau, C_0, D_0, D_y)$
satisfies $z(k + 1) = L_w w(k) + L_y Y(k + 1) + L_d d(k)$ for every $k \in \mathbb{N}$. -/
theorem mrof_state_reconstruction [Fintype m] [Fintype p] [Fintype q]
    {Φ : Matrix n n ℝ} {Γ : Matrix n m ℝ} {D : Matrix n q ℝ} {C : Matrix p n ℝ}
    {N : ℕ} (hunit : IsUnit ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N))
    {z : ℕ → n → ℝ} {w : ℕ → m → ℝ} {d : ℕ → q → ℝ} {Y : ℕ → Fin N × p → ℝ}
    (hz : ∀ k : ℕ, z (k + 1) =
      mrofStateMat Φ N *ᵥ z k + mrofInputMat Φ Γ N *ᵥ w k + mrofDistMat Φ D N *ᵥ d k)
    (hY : ∀ k : ℕ, Y (k + 1) =
      mrofObsStack C Φ N *ᵥ z k + mrofInputStack C Φ Γ N *ᵥ w k +
        mrofDistStack C Φ D N *ᵥ d k)
    (k : ℕ) :
    z (k + 1) =
      mrofStateGainW Φ Γ C N *ᵥ w k +
        mrofStateGainY Φ C N *ᵥ Y (k + 1) +
        mrofStateGainD Φ D C N *ᵥ d k :=
  mrof_state_reconstruction_step hunit (hz k) (hY k)

/-- **End-to-end fast-rate deadbeat state reconstruction**: if $(\Phi, C)$ is observable,
$|n| \le N$, and $w, d$ are constant on each $N$-block, then the fast-rate state at every slow
sampling instant $(k + 1) N$ is recovered in one step from $w_{\mathrm{slow}}(k)$,
$d_{\mathrm{slow}}(k)$, and the stacked multirate output $Y_{k+1}$. -/
theorem mrof_fast_state_reconstruction [Fintype m] [Fintype p] [Fintype q]
    {Φ : Matrix n n ℝ} (Γ : Matrix n m ℝ) (D : Matrix n q ℝ) {C : Matrix p n ℝ}
    (hobs : IsObservable Φ C) {N : ℕ} (hN : Fintype.card n ≤ N)
    (z₀ : n → ℝ) (w : ℕ → m → ℝ) (d : ℕ → q → ℝ)
    (w_slow : ℕ → m → ℝ) (d_slow : ℕ → q → ℝ)
    (hw : ∀ k (j : Fin N), w (k * N + j.1) = w_slow k)
    (hd : ∀ k (j : Fin N), d (k * N + j.1) = d_slow k) (k : ℕ) :
    let z := disturbedTrajectory Φ Γ D z₀ w d
    z ((k + 1) * N) =
      mrofStateGainW Φ Γ C N *ᵥ w_slow k +
        mrofStateGainY Φ C N *ᵥ mrofOutputStack C z N k +
        mrofStateGainD Φ D C N *ᵥ d_slow k := by
  intro z
  have hunit := isUnit_mrofObsStack_transpose_mul hobs hN
  have hz := mrof_slow_state_eq Φ Γ D z₀ w d N w_slow d_slow hw hd k
  have hY := mrof_output_stack_eq Φ Γ D C z₀ w d N w_slow d_slow hw hd k
  exact mrof_state_reconstruction_step hunit hz hY

end DeadbeatReconstruction

end Matrix

/-! ### 4. Continuous-time zero-order hold (ZOH) fast-to-slow compatibility -/

namespace Dynamics

section ZOHCompatibility

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Fast-to-slow ZOH state transition compatibility: sampling the continuous-time state-transition
matrix at step $N \rho$ equals the $N$-th power of the fast-rate ZOH state matrix at step $\rho$. -/
theorem zohStateMat_nat_mul (A : Matrix n n ℝ) (N : ℕ) (ρ : ℝ) :
    zohStateMat A ((N : ℝ) * ρ) = Matrix.mrofStateMat (zohStateMat A ρ) N := by
  induction N with
  | zero =>
    simp [Matrix.mrofStateMat_def]
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, zohStateMat_add, ih,
      Matrix.mrofStateMat_def, Matrix.mrofStateMat_def, pow_succ]

/-- Step-addition identity for the continuous-time ZOH input matrix:
$B_d(s + t) = B_d(s) + \Phi(s) B_d(t)$ for all $s, t \in \mathbb{R}$. -/
theorem zohInputMat_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s t : ℝ) :
    zohInputMat A B (s + t) =
      zohInputMat A B s + zohStateMat A s * zohInputMat A B t := by
  rw [zohInputMat_eq_integral_exp_mul, zohInputMat_eq_integral_exp_mul,
    zohInputMat_eq_integral_exp_mul]
  have hint₁ :
      IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) MeasureTheory.volume 0 s :=
    (continuous_zohStateMat A).intervalIntegrable 0 s
  have hint₂ :
      IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A))
        MeasureTheory.volume s (s + t) :=
    (continuous_zohStateMat A).intervalIntegrable s (s + t)
  have hsplit : (∫ τ in (0 : ℝ)..(s + t), NormedSpace.exp (τ • A)) =
      (∫ τ in (0 : ℝ)..s, NormedSpace.exp (τ • A)) +
        ∫ τ in s..(s + t), NormedSpace.exp (τ • A) :=
    (intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂).symm
  have hint_t :
      IntervalIntegrable (fun σ : ℝ ↦ NormedSpace.exp (σ • A)) MeasureTheory.volume 0 t :=
    (continuous_zohStateMat A).intervalIntegrable 0 t
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mul ℝ (Matrix n n ℝ) (zohStateMat A s)).toContinuousLinearMap
  have hshift : (∫ τ in s..(s + t), NormedSpace.exp (τ • A)) =
      zohStateMat A s * ∫ σ in (0 : ℝ)..t, NormedSpace.exp (σ • A) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) s (a := 0) (b := t)
    rw [add_zero] at hcomp
    rw [← hcomp]
    change _ = L (∫ σ in (0 : ℝ)..t, NormedSpace.exp (σ • A))
    rw [← L.intervalIntegral_comp_comm hint_t]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    change zohStateMat A (s + σ) = zohStateMat A s * zohStateMat A σ
    exact zohStateMat_add A s σ
  rw [hsplit, hshift, Matrix.add_mul, Matrix.mul_assoc]

/-- Fast-to-slow ZOH input matrix compatibility: sampling the continuous-time ZOH input matrix
at step $N \rho$ equals the lifted MROF input matrix of $(\Phi(\rho), B_d(\rho))$ over $N$ fast
steps. -/
theorem zohInputMat_nat_mul (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (ρ : ℝ) :
    zohInputMat A B ((N : ℝ) * ρ) =
      Matrix.mrofInputMat (zohStateMat A ρ) (zohInputMat A B ρ) N := by
  induction N with
  | zero =>
    simp [Matrix.mrofInputMat_def]
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, zohInputMat_add, ih,
      zohStateMat_nat_mul, Matrix.mrofStateMat_def, Matrix.mrofInputMat_def,
      Matrix.mrofInputMat_def, Finset.sum_range_succ, Matrix.add_mul]

/-- Discrete-time trajectory compatibility between fast-rate ZOH steps of size $\rho$ with
block-constant control and slow-rate ZOH steps of size $N \rho$. -/
theorem controlTrajectory_zoh_nat_mul [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : ℕ) (ρ : ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (u_slow : ℕ → m → ℝ)
    (hu : ∀ k (j : Fin N), u (k * N + j.1) = u_slow k) (k : ℕ) :
    Matrix.controlTrajectory (zohStateMat A ρ) (zohInputMat A B ρ) x₀ u (k * N) =
      Matrix.controlTrajectory (zohStateMat A ((N : ℝ) * ρ))
        (zohInputMat A B ((N : ℝ) * ρ)) x₀ u_slow k := by
  have hzero : ∀ t,
      Matrix.disturbedTrajectory (zohStateMat A ρ) (zohInputMat A B ρ)
        (0 : Matrix n (Fin 0) ℝ) x₀ u 0 t =
        Matrix.controlTrajectory (zohStateMat A ρ) (zohInputMat A B ρ) x₀ u t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => simp [ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ← ih, zohStateMat_nat_mul, zohInputMat_nat_mul]
    have hslow := Matrix.mrof_slow_state_eq (zohStateMat A ρ) (zohInputMat A B ρ)
      (0 : Matrix n (Fin 0) ℝ) x₀ u 0 N u_slow 0 hu (fun _ _ ↦ rfl) k
    dsimp only at hslow
    rw [hzero ((k + 1) * N), hzero (k * N)] at hslow
    simpa using hslow

end ZOHCompatibility

end Dynamics

/-! ### 5. Concrete `Fin 3` observable and unobservable sharpness witnesses -/

namespace Matrix

section Witnesses

private lemma not_isUnit_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    ¬ IsUnit M := by
  intro hunit
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  apply hv
  calc
    v = (1 : Matrix n n ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hdet]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
    _ = M⁻¹ *ᵥ 0 := by rw [hMv]
    _ = 0 := Matrix.mulVec_zero M⁻¹

private lemma not_posDef_of_mulVec_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    ¬ M.PosDef := by
  intro hpos
  have hlt := hpos.dotProduct_mulVec_pos hv
  rw [star_trivial, hMv, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- **Concrete observable `Fin 3` MROF witness with $N = 1$ sharpness**: for the observable
3-state single-output pair $(\Phi, C)$ with $\Phi = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\
2 & 0 & 0 \end{pmatrix}$ and $C = \begin{pmatrix} 1 & 0 & 0 \end{pmatrix}$:
1. `IsObservable Φ C` holds.
2. At multirate ratio $N = 3 = |\mathrm{Fin}\,3|$, the stacked observability Gramian equals
   $I_3$, hence is `PosDef` and `IsUnit`, and exact deadbeat state reconstruction recovers
   $z(3(k+1))$ from $w_{\mathrm{slow}}(k)$, $d_{\mathrm{slow}}(k)$, and $Y_{k+1}$.
3. At single-rate $N = 1 < |\mathrm{Fin}\,3|$, $C_0^\top C_0$ is neither `PosDef` nor `IsUnit`. -/
theorem exists_mrof_observable_fin_three_witness :
    ∃ (Φ : Matrix (Fin 3) (Fin 3) ℝ) (Γ : Matrix (Fin 3) (Fin 1) ℝ)
      (D : Matrix (Fin 3) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ),
      IsObservable Φ C ∧
      ((mrofObsStack C Φ 3)ᵀ * mrofObsStack C Φ 3).PosDef ∧
      IsUnit ((mrofObsStack C Φ 3)ᵀ * mrofObsStack C Φ 3) ∧
      ¬ ((mrofObsStack C Φ 1)ᵀ * mrofObsStack C Φ 1).PosDef ∧
      ¬ IsUnit ((mrofObsStack C Φ 1)ᵀ * mrofObsStack C Φ 1) ∧
      (∀ (z₀ : Fin 3 → ℝ) (w d : ℕ → Fin 1 → ℝ) (w_slow d_slow : ℕ → Fin 1 → ℝ),
        (∀ k (j : Fin 3), w (k * 3 + j.1) = w_slow k) →
        (∀ k (j : Fin 3), d (k * 3 + j.1) = d_slow k) →
        ∀ k : ℕ,
          let z := disturbedTrajectory Φ Γ D z₀ w d
          z ((k + 1) * 3) =
            mrofStateGainW Φ Γ C 3 *ᵥ w_slow k +
              mrofStateGainY Φ C 3 *ᵥ mrofOutputStack C z 3 k +
              mrofStateGainD Φ D C 3 *ᵥ d_slow k) := by
  let Φ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1
    else if i = 2 ∧ j = 0 then 2
    else 0
  let Γ : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 2 then 1 else 0
  let D : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 0 then 1 else 0
  have hobs : IsObservable Φ C := by
    rw [← observabilityRank_eq_card_iff_isObservable,
      observabilityRank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hv
    have h0 := congr_fun hv (⟨0, by decide⟩, 0)
    have h1 := congr_fun hv (⟨1, by decide⟩, 0)
    have h2 := congr_fun hv (⟨2, by decide⟩, 0)
    rw [observabilityMatrix_mulVec_apply, observabilityMatrix_mulVec_apply] at h0 h1 h2
    have hv0 : v₁ 0 = v₂ 0 := by
      simpa [Φ, C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0
    have hv1 : v₁ 1 = v₂ 1 := by
      simpa [Φ, C, pow_one, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h1
    have hv2 : v₁ 2 = v₂ 2 := by
      simpa [Φ, C, pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h2
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  have hpos3 : ((mrofObsStack C Φ 3)ᵀ * mrofObsStack C Φ 3).PosDef :=
    posDef_mrofObsStack_transpose_mul hobs (by decide)
  have hunit3 : IsUnit ((mrofObsStack C Φ 3)ᵀ * mrofObsStack C Φ 3) :=
    hpos3.isUnit
  let e₁ : Fin 3 → ℝ := Pi.single 1 1
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [e₁] at h1
  have he₁_ker : ((mrofObsStack C Φ 1)ᵀ * mrofObsStack C Φ 1) *ᵥ e₁ = 0 := by
    have hstack1 : mrofObsStack C Φ 1 *ᵥ e₁ = 0 := by
      ext ⟨j, r⟩
      fin_cases j; fin_cases r
      simp [Φ, C, e₁, Matrix.mulVec, dotProduct]
    rw [← Matrix.mulVec_mulVec, hstack1, Matrix.mulVec_zero]
  refine ⟨Φ, Γ, D, C, hobs, hpos3, hunit3,
    not_posDef_of_mulVec_eq_zero he₁_ne he₁_ker,
    not_isUnit_of_mulVec_eq_zero he₁_ne he₁_ker, ?_⟩
  intro z₀ w d w_slow d_slow hw hd k
  exact mrof_fast_state_reconstruction Γ D hobs (by decide) z₀ w d w_slow d_slow hw hd k

/-- **Concrete unobservable `Fin 3` sharpness witness**: for the unobservable pair
$\Phi = \mathrm{diag}(1, 2, 3)$ and $C = \begin{pmatrix} 1 & 1 & 0 \end{pmatrix}$:
1. `¬ IsObservable Φ C` holds (the third coordinate vector lies in the unobservable submodule).
2. For every multirate ratio $N \in \mathbb{N}$ (even when $3 \le N$), $C_0^\top C_0$ is neither
   `PosDef` nor `IsUnit`. -/
theorem exists_mrof_unobservable_fin_three_witness :
    ∃ (Φ : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ),
      ¬ IsObservable Φ C ∧
      ∀ N : ℕ,
        ¬ ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N).PosDef ∧
        ¬ IsUnit ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N) := by
  let Φ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal fun i : Fin 3 ↦ (i : ℝ) + 1
  let C : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦ if j = 2 then 0 else 1
  let e₂ : Fin 3 → ℝ := Pi.single 2 1
  have he₂_ne : e₂ ≠ 0 := by
    intro h
    have h2 := congr_fun h 2
    simp [e₂] at h2
  have hPhi_e₂ : Φ *ᵥ e₂ = (3 : ℝ) • e₂ := by
    ext i
    fin_cases i <;>
      simp [Φ, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hpow_e₂ : ∀ t : ℕ, (Φ ^ t) *ᵥ e₂ = (3 : ℝ) ^ t • e₂ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hPhi_e₂,
        smul_smul, pow_succ', mul_comm]
  have hC_e₂ : C *ᵥ e₂ = 0 := by
    ext r
    fin_cases r
    simp [C, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hobs_zero : ∀ t : ℕ, (C * Φ ^ t) *ᵥ e₂ = 0 := by
    intro t
    rw [← Matrix.mulVec_mulVec, hpow_e₂, Matrix.mulVec_smul, hC_e₂, smul_zero]
  have hnot_obs : ¬ IsObservable Φ C := by
    intro hobs
    have hmem : e₂ ∈ unobservableSubmodule Φ C :=
      (mem_unobservableSubmodule_iff (A := Φ) (C := C)).mpr hobs_zero
    rw [isObservable_iff] at hobs
    rw [hobs, Submodule.mem_bot] at hmem
    exact he₂_ne hmem
  refine ⟨Φ, C, hnot_obs, fun N ↦ ?_⟩
  have hker : ((mrofObsStack C Φ N)ᵀ * mrofObsStack C Φ N) *ᵥ e₂ = 0 := by
    have hstack : mrofObsStack C Φ N *ᵥ e₂ = 0 := by
      ext ⟨j, r⟩
      rw [mrofObsStack_mulVec_apply, hobs_zero j.1]
      rfl
    rw [← Matrix.mulVec_mulVec, hstack, Matrix.mulVec_zero]
  exact ⟨not_posDef_of_mulVec_eq_zero he₂_ne hker,
    not_isUnit_of_mulVec_eq_zero he₂_ne hker⟩

end Witnesses

end Matrix
