module

public import PaperLib.Optimization.Control.SecondOrderLinearization
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete-Time Differential Dynamic Programming and Local Quadratic Convergence

Discrete-time finite-horizon unconstrained optimal control, Bellman value and action-value
recursions, local quadratic value and action-value models, exact second-order chain-rule
expansions with dynamics residuals, exact stagewise Riccati minimization, Levenberg--Marquardt
regularized backward updates with backtracking descent bounds, Pontryagin adjoint stationarity,
and local quadratic convergence of unconstrained discrete-time differential dynamic programming
(Murray--Yakowitz 1984; Liao--Shoemaker 1991).

## Main declarations

- **Optimal control problem and Bellman recursion**: `Optimization.ddpRollout`,
  `Optimization.ddpRollout_eq_stateRollout`, `Optimization.ddpTotalCost`,
  `Optimization.bellmanValue`, `Optimization.bellmanActionValue`,
  `Optimization.bellmanValue_zero_le_ddpTotalCost`.
- **Quadratic models and coordinate derivatives**: `Optimization.QuadraticValueModel`,
  `Optimization.QuadraticValueModel.V0`, `Optimization.QuadraticValueModel.v`,
  `Optimization.QuadraticValueModel.S`, `Optimization.QuadraticValueModel.eval`,
  `Optimization.QuadraticActionValueModel`, `Optimization.QuadraticActionValueModel.Q0`,
  `Optimization.QuadraticActionValueModel.Qx`, `Optimization.QuadraticActionValueModel.Qu`,
  `Optimization.QuadraticActionValueModel.Qxx`, `Optimization.QuadraticActionValueModel.Qxu`,
  `Optimization.QuadraticActionValueModel.Quu`, `Optimization.QuadraticActionValueModel.eval`,
  `Optimization.eucGrad`, `Optimization.eucHess`, `Optimization.gradX`, `Optimization.gradU`,
  `Optimization.hessXX`, `Optimization.hessXU`, `Optimization.hessUX`, `Optimization.hessUU`,
  `Optimization.jacX`, `Optimization.jacU`, `Optimization.hessXXCoord`, `Optimization.hessXUCoord`,
  `Optimization.hessUXCoord`, `Optimization.hessUUCoord`.
- **Second-order action-value expansion**: `Optimization.ddpSecondOrderExpand`,
  `Optimization.isSymm_ddpSecondOrderExpand_Qxx`, `Optimization.isSymm_ddpSecondOrderExpand_Quu`,
  `Optimization.ddpSecondOrderExpand_fderiv_eq`,
  `Optimization.ddpSecondOrderExpand_snd_fderiv_eq`.
-/

public section

namespace Optimization

open Filter Asymptotics
open scoped Topology Matrix

attribute [scoped instance]
  Matrix.seminormedAddCommGroup Matrix.normedAddCommGroup
  Matrix.normedSpace Matrix.isBoundedSMul Matrix.normSMulClass

/-! ### Private `EuclideanSpace` and `Matrix` linear-algebra helpers -/

section PrivateLinAlg

private lemma euc_eq_sum_single {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) :
    w = ∑ i : Fin p, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma euc_inner_toLp_mulVec {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) =
      ∑ i : Fin p, ∑ j : Fin q, x i * A i j * y j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma euc_inner_transpose_mulVec {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) y =
      inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) := by
  rw [real_inner_comm, euc_inner_toLp_mulVec Aᵀ y x, euc_inner_toLp_mulVec A x y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

private lemma euc_inner_symm_mulVec_comm {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsSymm) (x y : EuclideanSpace ℝ (Fin p)) :
    inner ℝ x (WithLp.toLp 2 (S *ᵥ y.ofLp)) =
      inner ℝ y (WithLp.toLp 2 (S *ᵥ x.ofLp)) := by
  calc inner ℝ x (WithLp.toLp 2 (S *ᵥ y.ofLp))
      = inner ℝ (WithLp.toLp 2 (Sᵀ *ᵥ x.ofLp)) y :=
        (euc_inner_transpose_mulVec S x y).symm
    _ = inner ℝ (WithLp.toLp 2 (S *ᵥ x.ofLp)) y := by rw [hS]
    _ = inner ℝ y (WithLp.toLp 2 (S *ᵥ x.ofLp)) := real_inner_comm _ _

private lemma euc_inner_mulVec_add {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y₁ y₂ : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (WithLp.toLp 2 (A *ᵥ (y₁ + y₂).ofLp)) =
      inner ℝ x (WithLp.toLp 2 (A *ᵥ y₁.ofLp)) +
        inner ℝ x (WithLp.toLp 2 (A *ᵥ y₂.ofLp)) := by
  have h : WithLp.toLp 2 (A *ᵥ (y₁ + y₂).ofLp) =
      WithLp.toLp 2 (A *ᵥ y₁.ofLp) + WithLp.toLp 2 (A *ᵥ y₂.ofLp) := by
    ext i; simp [Matrix.mulVec_add]
  rw [h, inner_add_right]

private lemma euc_inner_mulVec_sub {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y₁ y₂ : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (WithLp.toLp 2 (A *ᵥ (y₁ - y₂).ofLp)) =
      inner ℝ x (WithLp.toLp 2 (A *ᵥ y₁.ofLp)) -
        inner ℝ x (WithLp.toLp 2 (A *ᵥ y₂.ofLp)) := by
  have h : WithLp.toLp 2 (A *ᵥ (y₁ - y₂).ofLp) =
      WithLp.toLp 2 (A *ᵥ y₁.ofLp) - WithLp.toLp 2 (A *ᵥ y₂.ofLp) := by
    ext i; simp [Matrix.mulVec_sub]
  rw [h, inner_sub_right]

private lemma euc_inner_mulVec_smul {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (WithLp.toLp 2 (A *ᵥ (c • y).ofLp)) =
      c * inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) := by
  have h : WithLp.toLp 2 (A *ᵥ (c • y).ofLp) =
      c • WithLp.toLp 2 (A *ᵥ y.ofLp) := by
    ext i; simp [Matrix.mulVec_smul]
  rw [h, inner_smul_right]

private lemma euc_inner_mul_mulVec {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ x (WithLp.toLp 2 ((A * B) *ᵥ y.ofLp)) =
      inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) (WithLp.toLp 2 (B *ᵥ y.ofLp)) := by
  have h : WithLp.toLp 2 ((A * B) *ᵥ y.ofLp) =
      WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ y.ofLp)).ofLp) := by
    ext i; simp [Matrix.mulVec_mulVec]
  rw [h, ← euc_inner_transpose_mulVec]

private lemma euc_posDef_quad_nonneg {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ inner ℝ v (WithLp.toLp 2 (S *ᵥ v.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
  exact hS.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma euc_posDef_quad_eq_zero_iff {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    inner ℝ v (WithLp.toLp 2 (S *ᵥ v.ofLp)) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm] at h
  by_contra hv0
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ hv0 (by ext i; exact congr_fun h0 i)
  have hfs_ne : Finsupp.equivFunOnFinite.symm v.ofLp ≠ 0 := by
    intro h0
    apply hv_ne
    ext i
    exact DFunLike.congr_fun h0 i
  have hpos : 0 < v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
      hS.2 hfs_ne
  linarith

private lemma euc_posDef_inv_quad_pos {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) {q : EuclideanSpace ℝ (Fin p)} (hq : q ≠ 0) :
    0 < inner ℝ q (WithLp.toLp 2 (S⁻¹ *ᵥ q.ofLp)) := by
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (S⁻¹ *ᵥ q.ofLp)
  have hSu : WithLp.toLp 2 (S *ᵥ u.ofLp) = q := by
    ext i
    simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hdet]
  have hu : u ≠ 0 := by
    intro hu0
    apply hq
    rw [← hSu, hu0]; ext i; simp
  have heq : inner ℝ q u = inner ℝ u (WithLp.toLp 2 (S *ᵥ u.ofLp)) := by
    calc inner ℝ q u = inner ℝ (WithLp.toLp 2 (S *ᵥ u.ofLp)) u := by rw [hSu]
      _ = inner ℝ u (WithLp.toLp 2 (S *ᵥ u.ofLp)) := real_inner_comm _ _
  have hnonneg := euc_posDef_quad_nonneg hS u
  have hne : inner ℝ u (WithLp.toLp 2 (S *ᵥ u.ofLp)) ≠ 0 :=
    mt (euc_posDef_quad_eq_zero_iff hS u).mp hu
  rw [show WithLp.toLp 2 (S⁻¹ *ᵥ q.ofLp) = u from rfl, heq]
  exact lt_of_le_of_ne hnonneg hne.symm

end PrivateLinAlg

/-! ### Discrete-time optimal control problem and Bellman recursion -/

section ControlProblem

/-- Rolled-out state trajectory `k ↦ x_k(u; x₀)` (`k : Fin (N + 1)`) induced by dynamics `f`,
initial state `x₀`, and control sequence `u`. -/
def ddpRollout {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  | ⟨0, _⟩ => x₀
  | ⟨k + 1, hk⟩ =>
      let k' : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      f k' (ddpRollout f x₀ u k'.castSucc) (u k')

@[simp]
lemma ddpRollout_zero {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpRollout f x₀ u 0 = x₀ := by unfold ddpRollout; rfl

@[simp]
lemma ddpRollout_succ {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) (k : Fin N) :
    ddpRollout f x₀ u k.succ = f k (ddpRollout f x₀ u k.castSucc) (u k) := by
  conv_lhs => unfold ddpRollout
  rfl

/-- Definitional unfolding of `Optimization.ddpRollout`. -/
theorem ddpRollout_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpRollout f x₀ u = fun
      | ⟨0, _⟩ => x₀
      | ⟨k + 1, hk⟩ =>
          let k' : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          f k' (ddpRollout f x₀ u k'.castSucc) (u k') := by
  funext k; rcases k with ⟨_ | k, hk⟩
  · exact ddpRollout_zero f x₀ u
  · exact ddpRollout_succ f x₀ u ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Bridge equating finite-horizon DDP rollout `Optimization.ddpRollout` on `Fin (N + 1)` with
general discrete-time `PaperLib.Dynamics.stateRollout`. -/
theorem ddpRollout_eq_stateRollout {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s))
    (k : Fin (N + 1)) :
    ddpRollout f x₀ u k =
      PaperLib.Dynamics.stateRollout
        (fun j x v ↦ if hj : j < N then f ⟨j, hj⟩ x v else x)
        x₀ (fun j ↦ if hj : j < N then u ⟨j, hj⟩ else 0) k.1 := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [show (⟨0, hm⟩ : Fin (N + 1)) = 0 from rfl, ddpRollout_zero]; rfl
  | succ m ih =>
    let k' : Fin N := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have hcast : (⟨m + 1, hm⟩ : Fin (N + 1)) = k'.succ := rfl
    rw [hcast, ddpRollout_succ, Fin.val_succ, PaperLib.Dynamics.stateRollout_succ]
    simp only [k'.isLt, ↓reduceDIte]
    congr 1; exact ih (Nat.lt_of_succ_lt hm)

/-- Total finite-horizon cost `J(u; x₀) = ℓ_N(x_N) + ∑_{k=0}^{N-1} ℓ_k(x_k, u_k)`. -/
def ddpTotalCost {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) : ℝ :=
  ℓT (ddpRollout f x₀ u (Fin.last N)) +
    ∑ k : Fin N, ℓ k (ddpRollout f x₀ u k.castSucc) (u k)

/-- Definitional characterization of `Optimization.ddpTotalCost`. -/
theorem ddpTotalCost_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpTotalCost f ℓ ℓT x₀ u =
      ℓT (ddpRollout f x₀ u (Fin.last N)) +
        ∑ k : Fin N, ℓ k (ddpRollout f x₀ u k.castSucc) (u k) := by
  unfold ddpTotalCost; rfl

/-- Backward Bellman value function `V_k : EuclideanSpace ℝ (Fin n) → EReal` (`k : Fin (N + 1)`),
defined by `V_N(x) = ℓ_N(x)` and `V_k(x) = ⨅ u, (ℓ_k(x, u) + V_{k+1}(f_k(x, u)))`. -/
noncomputable def bellmanValue {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EReal
  | ⟨k, hk⟩ =>
      if h : k = N then fun x ↦ (ℓT x : EReal)
      else
        have hkN : k < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) h
        let k' : Fin N := ⟨k, hkN⟩
        fun x ↦ ⨅ u : EuclideanSpace ℝ (Fin s),
          ((ℓ k' x u : EReal) + bellmanValue f ℓ ℓT k'.succ (f k' x u))
termination_by k => N - k.1
decreasing_by simp; omega

/-- Bellman action-value function `Q_k(x, u) = ℓ_k(x, u) + V_{k+1}(f_k(x, u))` on `EReal`. -/
noncomputable def bellmanActionValue {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin N) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : EReal :=
  (ℓ k x u : EReal) + bellmanValue f ℓ ℓT k.succ (f k x u)

/-- Definitional characterization of `Optimization.bellmanActionValue`. -/
theorem bellmanActionValue_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin N) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    bellmanActionValue f ℓ ℓT k x u =
      (ℓ k x u : EReal) + bellmanValue f ℓ ℓT k.succ (f k x u) := by
  unfold bellmanActionValue; rfl

@[simp]
lemma bellmanValue_last {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValue f ℓ ℓT (Fin.last N) x = (ℓT x : EReal) := by unfold bellmanValue; simp

@[simp]
lemma bellmanValue_castSucc {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValue f ℓ ℓT k.castSucc x =
      ⨅ u : EuclideanSpace ℝ (Fin s), bellmanActionValue f ℓ ℓT k x u := by
  unfold bellmanValue; simp [k.isLt.ne, bellmanActionValue_def]

/-- Bellman dynamic-programming upper bound: for every admissible control sequence `u`, the
initial Bellman value `V_0(x₀)` is bounded above by the rolled-out total cost `J(u; x₀)`. -/
theorem bellmanValue_zero_le_ddpTotalCost {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    bellmanValue f ℓ ℓT 0 x₀ ≤ (ddpTotalCost f ℓ ℓT x₀ u : EReal) := by
  suffices h : ∀ m : ℕ, ∀ hm : m ≤ N,
      let idx : Fin (N + 1) := ⟨N - m, by omega⟩
      bellmanValue f ℓ ℓT idx (ddpRollout f x₀ u idx) ≤
        ((ℓT (ddpRollout f x₀ u (Fin.last N)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - m ≤ j.1),
            ℓ j (ddpRollout f x₀ u j.castSucc) (u j) : ℝ) : EReal) by
    simpa [ddpTotalCost_def] using h N le_rfl
  intro m
  induction m with
  | zero =>
    intro _; dsimp only
    have hidx : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := by ext; simp
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ N - 0 ≤ j.1) = ∅ := by
      ext j; simp [Nat.not_le.mpr j.2]
    rw [hidx, hfilt]; simp
  | succ m ih =>
    intro hm; dsimp only
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    let k : Fin N := ⟨N - (m + 1), by omega⟩
    have hcast : k.castSucc = (⟨N - (m + 1), by omega⟩ : Fin (N + 1)) := rfl
    have hsucc : k.succ = (⟨N - m, by omega⟩ : Fin (N + 1)) := by ext; simp [k]; omega
    rw [← hcast, bellmanValue_castSucc]
    refine iInf_le_of_le (u k) ?_
    rw [bellmanActionValue_def, ← ddpRollout_succ f x₀ u k, hsucc]
    have hstep := ih hm'
    have hsplit : Finset.univ.filter (fun j : Fin N ↦ N - (m + 1) ≤ j.1) =
        insert k (Finset.univ.filter (fun j : Fin N ↦ N - m ≤ j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k]
      omega
    have hk_not_mem : k ∉ Finset.univ.filter (fun j : Fin N ↦ N - m ≤ j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
    rw [hsplit, Finset.sum_insert hk_not_mem]
    calc ((ℓ k (ddpRollout f x₀ u k.castSucc) (u k) : EReal) +
            bellmanValue f ℓ ℓT ⟨N - m, by omega⟩ (ddpRollout f x₀ u ⟨N - m, by omega⟩))
        ≤ ((ℓ k (ddpRollout f x₀ u k.castSucc) (u k) : EReal) +
            ((ℓT (ddpRollout f x₀ u (Fin.last N)) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - m ≤ j.1),
                ℓ j (ddpRollout f x₀ u j.castSucc) (u j) : ℝ) : EReal)) :=
          add_le_add le_rfl hstep
      _ = ((ℓT (ddpRollout f x₀ u (Fin.last N)) +
            (ℓ k (ddpRollout f x₀ u k.castSucc) (u k) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - m ≤ j.1),
                ℓ j (ddpRollout f x₀ u j.castSucc) (u j)) : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring

end ControlProblem

/-! ### Quadratic value and action-value models -/

section QuadraticModels

/-- Local quadratic value model `V̂(y) = V0 - ⟪v, y - x̂⟫ + ½ ⟪y - x̂, S (y - x̂)⟫` around `x̂`
(with sign convention `∇V̂(x̂) = -v` and `∇²V̂(x̂) = S`), represented on the canonical triple
`(V0, v, S)`. -/
abbrev QuadraticValueModel (n : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ

/-- Constant value `V̂(x̂)` at the nominal expansion state. -/
def QuadraticValueModel.V0 {n : ℕ} (M : QuadraticValueModel n) : ℝ := M.1
@[simp] theorem QuadraticValueModel.V0_def {n : ℕ} (M : QuadraticValueModel n) :
    M.V0 = M.1 := by unfold QuadraticValueModel.V0; rfl

/-- Negative cost-to-go gradient `-∇V̂(x̂)` at the nominal state. -/
def QuadraticValueModel.v {n : ℕ} (M : QuadraticValueModel n) : EuclideanSpace ℝ (Fin n) := M.2.1
@[simp] theorem QuadraticValueModel.v_def {n : ℕ} (M : QuadraticValueModel n) :
    M.v = M.2.1 := by unfold QuadraticValueModel.v; rfl

/-- Cost-to-go Hessian `∇²V̂(x̂)`. -/
def QuadraticValueModel.S {n : ℕ} (M : QuadraticValueModel n) : Matrix (Fin n) (Fin n) ℝ := M.2.2
@[simp] theorem QuadraticValueModel.S_def {n : ℕ} (M : QuadraticValueModel n) :
    M.S = M.2.2 := by unfold QuadraticValueModel.S; rfl

/-- Evaluate a `QuadraticValueModel` at `y` around expansion point `xHat`. -/
noncomputable def QuadraticValueModel.eval {n : ℕ} (M : QuadraticValueModel n)
    (xHat y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  M.V0 - inner ℝ M.v (y - xHat) +
    (1 / 2 : ℝ) * inner ℝ (y - xHat) (WithLp.toLp 2 (M.S *ᵥ (y - xHat).ofLp))

/-- Definitional characterization of `Optimization.QuadraticValueModel.eval`. -/
theorem QuadraticValueModel.eval_def {n : ℕ} (M : QuadraticValueModel n)
    (xHat y : EuclideanSpace ℝ (Fin n)) :
    M.eval xHat y =
      M.V0 - inner ℝ M.v (y - xHat) +
        (1 / 2 : ℝ) * inner ℝ (y - xHat) (WithLp.toLp 2 (M.S *ᵥ (y - xHat).ofLp)) := by
  unfold QuadraticValueModel.eval; rfl

@[simp]
lemma QuadraticValueModel.eval_self {n : ℕ} (M : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    M.eval xHat xHat = M.V0 := by
  simp [QuadraticValueModel.eval_def]

@[simp]
lemma QuadraticValueModel.eval_add {n : ℕ} (M : QuadraticValueModel n)
    (xHat dx : EuclideanSpace ℝ (Fin n)) :
    M.eval xHat (xHat + dx) =
      M.V0 - inner ℝ M.v dx +
        (1 / 2 : ℝ) * inner ℝ dx (WithLp.toLp 2 (M.S *ᵥ dx.ofLp)) := by
  simp [QuadraticValueModel.eval_def]

/-- Local quadratic action-value model `Q̂(x̂ + δx, û + δu)` around `(x̂, û)`, represented on the
canonical 6-tuple `(Q0, Qx, Qu, Qxx, Qxu, Quu)`. -/
abbrev QuadraticActionValueModel (n s : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin s) ℝ × Matrix (Fin s) (Fin s) ℝ

/-- Constant action value `Q̂(x̂, û)` at the nominal expansion pair. -/
def QuadraticActionValueModel.Q0 {n s : ℕ} (M : QuadraticActionValueModel n s) : ℝ := M.1
@[simp] theorem QuadraticActionValueModel.Q0_def {n s : ℕ} (M : QuadraticActionValueModel n s) :
    M.Q0 = M.1 := by unfold QuadraticActionValueModel.Q0; rfl

/-- State gradient `∇_x Q̂(x̂, û)`. -/
def QuadraticActionValueModel.Qx {n s : ℕ} (M : QuadraticActionValueModel n s) :
    EuclideanSpace ℝ (Fin n) := M.2.1
@[simp] theorem QuadraticActionValueModel.Qx_def {n s : ℕ} (M : QuadraticActionValueModel n s) :
    M.Qx = M.2.1 := by unfold QuadraticActionValueModel.Qx; rfl

/-- Control gradient `∇_u Q̂(x̂, û)`. -/
def QuadraticActionValueModel.Qu {n s : ℕ} (M : QuadraticActionValueModel n s) :
    EuclideanSpace ℝ (Fin s) := M.2.2.1
@[simp] theorem QuadraticActionValueModel.Qu_def {n s : ℕ} (M : QuadraticActionValueModel n s) :
    M.Qu = M.2.2.1 := by unfold QuadraticActionValueModel.Qu; rfl

/-- State Hessian block `∇²_{xx} Q̂(x̂, û)`. -/
def QuadraticActionValueModel.Qxx {n s : ℕ} (M : QuadraticActionValueModel n s) :
    Matrix (Fin n) (Fin n) ℝ := M.2.2.2.1
@[simp] theorem QuadraticActionValueModel.Qxx_def {n s : ℕ} (M : QuadraticActionValueModel n s) :
    M.Qxx = M.2.2.2.1 := by unfold QuadraticActionValueModel.Qxx; rfl

/-- Cross state-control Hessian block `∇²_{xu} Q̂(x̂, û)`. -/
def QuadraticActionValueModel.Qxu {n s : ℕ} (M : QuadraticActionValueModel n s) :
    Matrix (Fin n) (Fin s) ℝ := M.2.2.2.2.1
@[simp] theorem QuadraticActionValueModel.Qxu_def {n s : ℕ} (M : QuadraticActionValueModel n s) :
    M.Qxu = M.2.2.2.2.1 := by unfold QuadraticActionValueModel.Qxu; rfl

/-- Control Hessian block `∇²_{uu} Q̂(x̂, û)`. -/
def QuadraticActionValueModel.Quu {n s : ℕ} (M : QuadraticActionValueModel n s) :
    Matrix (Fin s) (Fin s) ℝ := M.2.2.2.2.2
@[simp] theorem QuadraticActionValueModel.Quu_def {n s : ℕ} (M : QuadraticActionValueModel n s) :
    M.Quu = M.2.2.2.2.2 := by unfold QuadraticActionValueModel.Quu; rfl

/-- Evaluate a `QuadraticActionValueModel` at `(x, u)` around `(xHat, uHat)`. -/
noncomputable def QuadraticActionValueModel.eval {n s : ℕ} (M : QuadraticActionValueModel n s)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : ℝ :=
  let dx := x - xHat
  let du := u - uHat
  M.Q0 + inner ℝ M.Qx dx + inner ℝ M.Qu du +
    (1 / 2 : ℝ) * inner ℝ dx (WithLp.toLp 2 (M.Qxx *ᵥ dx.ofLp)) +
    inner ℝ dx (WithLp.toLp 2 (M.Qxu *ᵥ du.ofLp)) +
    (1 / 2 : ℝ) * inner ℝ du (WithLp.toLp 2 (M.Quu *ᵥ du.ofLp))

/-- Definitional characterization of `Optimization.QuadraticActionValueModel.eval`. -/
theorem QuadraticActionValueModel.eval_def {n s : ℕ} (M : QuadraticActionValueModel n s)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    M.eval xHat uHat x u =
      let dx := x - xHat
      let du := u - uHat
      M.Q0 + inner ℝ M.Qx dx + inner ℝ M.Qu du +
        (1 / 2 : ℝ) * inner ℝ dx (WithLp.toLp 2 (M.Qxx *ᵥ dx.ofLp)) +
        inner ℝ dx (WithLp.toLp 2 (M.Qxu *ᵥ du.ofLp)) +
        (1 / 2 : ℝ) * inner ℝ du (WithLp.toLp 2 (M.Quu *ᵥ du.ofLp)) := by
  unfold QuadraticActionValueModel.eval; rfl

@[simp]
lemma QuadraticActionValueModel.eval_self {n s : ℕ} (M : QuadraticActionValueModel n s)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s)) :
    M.eval xHat uHat xHat uHat = M.Q0 := by
  simp [QuadraticActionValueModel.eval_def]

@[simp]
lemma QuadraticActionValueModel.eval_add {n s : ℕ} (M : QuadraticActionValueModel n s)
    (xHat dx : EuclideanSpace ℝ (Fin n)) (uHat du : EuclideanSpace ℝ (Fin s)) :
    M.eval xHat uHat (xHat + dx) (uHat + du) =
      M.Q0 + inner ℝ M.Qx dx + inner ℝ M.Qu du +
        (1 / 2 : ℝ) * inner ℝ dx (WithLp.toLp 2 (M.Qxx *ᵥ dx.ofLp)) +
        inner ℝ dx (WithLp.toLp 2 (M.Qxu *ᵥ du.ofLp)) +
        (1 / 2 : ℝ) * inner ℝ du (WithLp.toLp 2 (M.Quu *ᵥ du.ofLp)) := by
  simp [QuadraticActionValueModel.eval_def]

end QuadraticModels

/-! ### Coordinate gradients, Jacobians, and Hessians on `EuclideanSpace` -/

section CoordDerivs

/-- Euclidean gradient vector `∇φ(z)` of `φ : EuclideanSpace ℝ (Fin p) → ℝ`. -/
noncomputable def eucGrad {p : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i : Fin p ↦ fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))

/-- Definitional characterization of `Optimization.eucGrad`. -/
theorem eucGrad_def {p : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    eucGrad φ z =
      WithLp.toLp 2 fun i : Fin p ↦ fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) := by
  unfold eucGrad; rfl

@[simp]
lemma eucGrad_apply {p : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    eucGrad φ z i = fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) := by
  unfold eucGrad; rfl

/-- Euclidean Hessian matrix `∇²φ(z)` of `φ : EuclideanSpace ℝ (Fin p) → ℝ`. -/
noncomputable def eucHess {p : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j : Fin p ↦
    fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- Definitional characterization of `Optimization.eucHess`. -/
theorem eucHess_def {p : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    eucHess φ z = Matrix.of fun i j : Fin p ↦
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  unfold eucHess; rfl

@[simp]
lemma eucHess_apply {p : ℕ} (φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    eucHess φ z i j =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  unfold eucHess; rfl

/-- Partial state gradient `∇_x g(x, u)` of
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ`. -/
noncomputable def gradX {n s : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin n) :=
  eucGrad (fun y ↦ g y u) x

/-- Definitional characterization of `Optimization.gradX`. -/
theorem gradX_def {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    gradX g x u = eucGrad (fun y ↦ g y u) x := by unfold gradX; rfl

/-- Partial control gradient `∇_u g(x, u)` of
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ`. -/
noncomputable def gradU {n s : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  eucGrad (fun v ↦ g x v) u

/-- Definitional characterization of `Optimization.gradU`. -/
theorem gradU_def {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    gradU g x u = eucGrad (fun v ↦ g x v) u := by unfold gradU; rfl

/-- State-state Hessian block `∇²_{xx} g(x, u)`. -/
noncomputable def hessXX {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : Matrix (Fin n) (Fin n) ℝ :=
  eucHess (fun y ↦ g y u) x

/-- Definitional characterization of `Optimization.hessXX`. -/
theorem hessXX_def {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    hessXX g x u = eucHess (fun y ↦ g y u) x := by unfold hessXX; rfl

/-- Control-control Hessian block `∇²_{uu} g(x, u)`. -/
noncomputable def hessUU {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : Matrix (Fin s) (Fin s) ℝ :=
  eucHess (fun v ↦ g x v) u

/-- Definitional characterization of `Optimization.hessUU`. -/
theorem hessUU_def {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    hessUU g x u = eucHess (fun v ↦ g x v) u := by unfold hessUU; rfl

/-- Mixed state-control Hessian block `∇²_{xu} g(x, u)`. -/
noncomputable def hessXU {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : Matrix (Fin n) (Fin s) ℝ :=
  Matrix.of fun i : Fin n ↦ fun j : Fin s ↦
    fderiv ℝ (fun v ↦ gradX g x v i) u (EuclideanSpace.single j (1 : ℝ))

/-- Definitional characterization of `Optimization.hessXU`. -/
theorem hessXU_def {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    hessXU g x u = Matrix.of fun i : Fin n ↦ fun j : Fin s ↦
      fderiv ℝ (fun v ↦ gradX g x v i) u (EuclideanSpace.single j (1 : ℝ)) := by unfold hessXU; rfl

/-- Mixed control-state Hessian block `∇²_{ux} g(x, u)`. -/
noncomputable def hessUX {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : Matrix (Fin s) (Fin n) ℝ :=
  Matrix.of fun j : Fin s ↦ fun i : Fin n ↦
    fderiv ℝ (fun y ↦ gradU g y u j) x (EuclideanSpace.single i (1 : ℝ))

/-- Definitional characterization of `Optimization.hessUX`. -/
theorem hessUX_def {n s : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    hessUX g x u = Matrix.of fun j : Fin s ↦ fun i : Fin n ↦
      fderiv ℝ (fun y ↦ gradU g y u j) x (EuclideanSpace.single i (1 : ℝ)) := by unfold hessUX; rfl

/-- State Jacobian matrix `D_x F(x, u)` of
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def jacX {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r : Fin m ↦ fun i : Fin n ↦ gradX (fun y v ↦ F y v r) x u i

/-- Definitional characterization of `Optimization.jacX`. -/
theorem jacX_def {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    jacX F x u = Matrix.of fun r : Fin m ↦ fun i : Fin n ↦
      gradX (fun y v ↦ F y v r) x u i := by unfold jacX; rfl

/-- Control Jacobian matrix `D_u F(x, u)` of
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def jacU {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) : Matrix (Fin m) (Fin s) ℝ :=
  Matrix.of fun r : Fin m ↦ fun j : Fin s ↦ gradU (fun y v ↦ F y v r) x u j

/-- Definitional characterization of `Optimization.jacU`. -/
theorem jacU_def {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    jacU F x u = Matrix.of fun r : Fin m ↦ fun j : Fin s ↦
      gradU (fun y v ↦ F y v r) x u j := by unfold jacU; rfl

/-- Coordinatewise state-state Hessian `∇²_{xx} F^r(x, u)`. -/
noncomputable def hessXXCoord {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    Matrix (Fin n) (Fin n) ℝ := hessXX (fun y v ↦ F y v r) x u

/-- Definitional characterization of `Optimization.hessXXCoord`. -/
theorem hessXXCoord_def {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    hessXXCoord F x u r = hessXX (fun y v ↦ F y v r) x u := by unfold hessXXCoord; rfl

/-- Coordinatewise state-control Hessian `∇²_{xu} F^r(x, u)`. -/
noncomputable def hessXUCoord {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    Matrix (Fin n) (Fin s) ℝ := hessXU (fun y v ↦ F y v r) x u

/-- Definitional characterization of `Optimization.hessXUCoord`. -/
theorem hessXUCoord_def {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    hessXUCoord F x u r = hessXU (fun y v ↦ F y v r) x u := by unfold hessXUCoord; rfl

/-- Coordinatewise control-state Hessian `∇²_{ux} F^r(x, u)`. -/
noncomputable def hessUXCoord {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    Matrix (Fin s) (Fin n) ℝ := hessUX (fun y v ↦ F y v r) x u

/-- Definitional characterization of `Optimization.hessUXCoord`. -/
theorem hessUXCoord_def {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    hessUXCoord F x u r = hessUX (fun y v ↦ F y v r) x u := by unfold hessUXCoord; rfl

/-- Coordinatewise control-control Hessian `∇²_{uu} F^r(x, u)`. -/
noncomputable def hessUUCoord {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    Matrix (Fin s) (Fin s) ℝ := hessUU (fun y v ↦ F y v r) x u

/-- Definitional characterization of `Optimization.hessUUCoord`. -/
theorem hessUUCoord_def {m n s : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    hessUUCoord F x u r = hessUU (fun y v ↦ F y v r) x u := by unfold hessUUCoord; rfl

end CoordDerivs

/-! ### Private calculus bridges for `eucGrad`, `eucHess`, and partial derivatives -/

section PrivateDerivBridges

private lemma clm_real_apply_eq_inner {p : ℕ} (L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    L w = inner ℝ (WithLp.toLp 2 fun i : Fin p ↦ L (EuclideanSpace.single i (1 : ℝ))) w := by
  conv_lhs => rw [euc_eq_sum_single w]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]

private lemma fderiv_apply_eq_inner_eucGrad {p : ℕ}
    {φ : EuclideanSpace ℝ (Fin p) → ℝ} {z : EuclideanSpace ℝ (Fin p)}
    (w : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ φ z w = inner ℝ (eucGrad φ z) w :=
  clm_real_apply_eq_inner (fderiv ℝ φ z) w

private lemma isSymm_eucHess {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    {z : EuclideanSpace ℝ (Fin p)} (hφ : ContDiffAt ℝ 2 φ z) :
    (eucHess φ z).IsSymm := by
  ext i j
  exact hφ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j (1 : ℝ))
    (EuclideanSpace.single i (1 : ℝ))

private lemma snd_fderiv_apply_eq_inner_eucHess {p : ℕ}
    {φ : EuclideanSpace ℝ (Fin p) → ℝ} {z : EuclideanSpace ℝ (Fin p)}
    (u v : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (fderiv ℝ φ) z u v = inner ℝ u (WithLp.toLp 2 ((eucHess φ z) *ᵥ v.ofLp)) := by
  conv_lhs => rw [euc_eq_sum_single u, euc_eq_sum_single v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [euc_inner_toLp_mulVec, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eucHess_apply]
  ring

private lemma hasFDerivAt_eucGrad {p : ℕ}
    {φ : EuclideanSpace ℝ (Fin p) → ℝ} {z : EuclideanSpace ℝ (Fin p)}
    (hφ : ContDiffAt ℝ 2 φ z) :
    HasFDerivAt (eucGrad φ) (euclideanMatrixMulVecRightCLM (eucHess φ z)) z := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : ∀ i : Fin p, HasFDerivAt (fun y ↦ eucGrad φ y i)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ φ) z)) z := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp z
      hd2.hasFDerivAt
  have hpi := hasFDerivAt_pi.mpr hcomp
  let e_inv : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap
  have htot := e_inv.hasFDerivAt.comp z hpi
  have hclm : euclideanMatrixMulVecRightCLM (eucHess φ z) =
      e_inv.comp (ContinuousLinearMap.pi fun i : Fin p ↦
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ φ) z)) := by
    ext w i
    simp only [e_inv, ContinuousLinearMap.comp_apply, euclideanMatrixMulVecRightCLM_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, eucHess_apply]
    change ∑ j : Fin p, fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) * w.ofLp j =
      fderiv ℝ (fderiv ℝ φ) z w (EuclideanSpace.single i (1 : ℝ))
    conv_rhs => rw [euc_eq_sum_single w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))]
    ring
  rwa [hclm]

private lemma contDiffAt_pair_left {n s : ℕ}
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin s)} {m : WithTop ℕ∞}
    (hG : ContDiffAt ℝ m G (x, u)) :
    ContDiffAt ℝ m (fun y ↦ G (y, u)) x :=
  hG.comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_pair_right {n s : ℕ}
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin s)} {m : WithTop ℕ∞}
    (hG : ContDiffAt ℝ m G (x, u)) :
    ContDiffAt ℝ m (fun v ↦ G (x, v)) u :=
  hG.comp u (contDiffAt_const.prodMk contDiffAt_id)

private lemma pair_fderiv_eq {n s : ℕ}
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) → ℝ}
    {x dx : EuclideanSpace ℝ (Fin n)} {u du : EuclideanSpace ℝ (Fin s)}
    (hG : DifferentiableAt ℝ G (x, u)) :
    fderiv ℝ G (x, u) (dx, du) =
      inner ℝ (gradX (Function.curry G) x u) dx +
        inner ℝ (gradU (Function.curry G) x u) du := by
  have hx := hG.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x))
  have hu := hG.hasFDerivAt.comp u
    ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))
  have hsplit : (dx, du) = (dx, 0) + (0, du) := by ext <;> simp
  rw [hsplit, map_add]
  have h1 : fderiv ℝ G (x, u) (dx, 0) = inner ℝ (gradX (Function.curry G) x u) dx := by
    rw [gradX_def, ← fderiv_apply_eq_inner_eucGrad dx]
    have hx' : fderiv ℝ (fun y ↦ G (y, u)) x = _ := hx.fderiv
    change fderiv ℝ G (x, u) (dx, 0) = fderiv ℝ (fun y ↦ G (y, u)) x dx
    rw [hx']; simp
  have h2 : fderiv ℝ G (x, u) (0, du) = inner ℝ (gradU (Function.curry G) x u) du := by
    rw [gradU_def, ← fderiv_apply_eq_inner_eucGrad du]
    have hu' : fderiv ℝ (fun v ↦ G (x, v)) u = _ := hu.fderiv
    change fderiv ℝ G (x, u) (0, du) = fderiv ℝ (fun v ↦ G (x, v)) u du
    rw [hu']; simp
  rw [h1, h2]

private lemma fderiv_apply_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x u v : E} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y u) x v = fderiv ℝ (fderiv ℝ φ) x v u := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  exact congr_fun (congr_arg DFunLike.coe h) v

private lemma hessUX_eq_transpose_hessXU_of_contDiffAt {n s : ℕ}
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin s)}
    (hG : ContDiffAt ℝ 2 G (x, u)) :
    hessUX (Function.curry G) x u = (hessXU (Function.curry G) x u)ᵀ := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ G) (x, u) := hG.fderiv_right (m := 1) le_rfl
  have hGev : ∀ᶠ z in 𝓝 (x, u), ContDiffAt ℝ 2 G z := hG.eventually (n := 2) (by decide)
  ext j i
  simp only [hessUX_def, hessXU_def, Matrix.transpose_apply, Matrix.of_apply]
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single j (1 : ℝ)
  have hgx_ev : (fun v ↦ gradX (Function.curry G) x v i) =ᶠ[𝓝 u]
      fun v ↦ fderiv ℝ G (x, v) (ei, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hGev] with v hv
    have h1 := (hv.differentiableAt two_ne_zero).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x))
    have h1' : fderiv ℝ (fun y ↦ G (y, v)) x = _ := h1.fderiv
    change fderiv ℝ (fun y ↦ G (y, v)) x ei = fderiv ℝ G (x, v) (ei, 0)
    rw [h1']; simp
  have hgu_ev : (fun y ↦ gradU (Function.curry G) y u j) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ G (y, u) (0, ej) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hGev] with y hy
    have h1 := (hy.differentiableAt two_ne_zero).hasFDerivAt.comp u
      ((hasFDerivAt_const y u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))
    have h1' : fderiv ℝ (fun v ↦ G (y, v)) u = _ := h1.fderiv
    change fderiv ℝ (fun v ↦ G (y, v)) u ej = fderiv ℝ G (y, u) (0, ej)
    rw [h1']; simp
  have hdv := (ContinuousLinearMap.apply ℝ ℝ (ei, 0)).hasFDerivAt.comp u
    ((hD.differentiableAt one_ne_zero).hasFDerivAt.comp u
      ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)))
  have hdy := (ContinuousLinearMap.apply ℝ ℝ (0, ej)).hasFDerivAt.comp x
    ((hD.differentiableAt one_ne_zero).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x)))
  rw [hgx_ev.fderiv_eq, hgu_ev.fderiv_eq]
  have hdv' : fderiv ℝ (fun v ↦ fderiv ℝ G (x, v) (ei, 0)) u = _ := hdv.fderiv
  have hdy' : fderiv ℝ (fun y ↦ fderiv ℝ G (y, u) (0, ej)) x = _ := hdy.fderiv
  rw [hdv', hdy']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply]
  exact hG.isSymmSndFDerivAt (by simp) (ei, 0) (0, ej)

private lemma pair_snd_fderiv_eq {n s : ℕ}
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) → ℝ}
    {x dx : EuclideanSpace ℝ (Fin n)} {u du : EuclideanSpace ℝ (Fin s)}
    (hG : ContDiffAt ℝ 2 G (x, u)) :
    fderiv ℝ (fderiv ℝ G) (x, u) (dx, du) (dx, du) =
      inner ℝ dx (WithLp.toLp 2 ((hessXX (Function.curry G) x u) *ᵥ dx.ofLp)) +
        2 * inner ℝ dx (WithLp.toLp 2 ((hessXU (Function.curry G) x u) *ᵥ du.ofLp)) +
        inner ℝ du (WithLp.toLp 2 ((hessUU (Function.curry G) x u) *ᵥ du.ofLp)) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ G) (x, u) := hG.fderiv_right (m := 1) le_rfl
  have hD_diff : DifferentiableAt ℝ (fderiv ℝ G) (x, u) := hD.differentiableAt one_ne_zero
  have hGev : ∀ᶠ z in 𝓝 (x, u), ContDiffAt ℝ 2 G z := hG.eventually (n := 2) (by decide)
  have hsplit : (dx, du) = (dx, 0) + (0, du) := by ext <;> simp
  rw [hsplit, map_add]; simp only [add_apply, map_add]
  have hxx : fderiv ℝ (fderiv ℝ G) (x, u) (dx, 0) (dx, 0) =
      inner ℝ dx (WithLp.toLp 2 ((hessXX (Function.curry G) x u) *ᵥ dx.ofLp)) := by
    change fderiv ℝ (fderiv ℝ G) (x, u) (dx, 0) (dx, 0) =
      inner ℝ dx (WithLp.toLp 2 ((eucHess (fun y ↦ G (y, u)) x) *ᵥ dx.ofLp))
    rw [← snd_fderiv_apply_eq_inner_eucHess dx dx,
      ← fderiv_apply_fderiv_eq (contDiffAt_pair_left hG)]
    have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun w ↦ G (w, u)) y dx = fderiv ℝ G (y, u) (dx, 0) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hGev] with y hy
      have h1 := (hy.differentiableAt two_ne_zero).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const u y))
      have h1' : fderiv ℝ (fun w ↦ G (w, u)) y = _ := h1.fderiv
      rw [h1']; simp
    have hdf := (ContinuousLinearMap.apply ℝ ℝ (dx, 0)).hasFDerivAt.comp x
      (hD_diff.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x)))
    exact (congr_arg (fun L ↦ L dx) (hdf.congr_of_eventuallyEq hev).fderiv).symm
  have huu : fderiv ℝ (fderiv ℝ G) (x, u) (0, du) (0, du) =
      inner ℝ du (WithLp.toLp 2 ((hessUU (Function.curry G) x u) *ᵥ du.ofLp)) := by
    change fderiv ℝ (fderiv ℝ G) (x, u) (0, du) (0, du) =
      inner ℝ du (WithLp.toLp 2 ((eucHess (fun v ↦ G (x, v)) u) *ᵥ du.ofLp))
    rw [← snd_fderiv_apply_eq_inner_eucHess du du,
      ← fderiv_apply_fderiv_eq (contDiffAt_pair_right hG)]
    have hev : ∀ᶠ v in 𝓝 u, fderiv ℝ (fun w ↦ G (x, w)) v du = fderiv ℝ G (x, v) (0, du) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hGev] with v hv
      have h1 := (hv.differentiableAt two_ne_zero).hasFDerivAt.comp v
        ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
      have h1' : fderiv ℝ (fun w ↦ G (x, w)) v = _ := h1.fderiv
      rw [h1']; simp
    have hdf := (ContinuousLinearMap.apply ℝ ℝ (0, du)).hasFDerivAt.comp u
      (hD_diff.hasFDerivAt.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)))
    exact (congr_arg (fun L ↦ L du) (hdf.congr_of_eventuallyEq hev).fderiv).symm
  have hxu : fderiv ℝ (fderiv ℝ G) (x, u) (0, du) (dx, 0) =
      inner ℝ dx (WithLp.toLp 2 ((hessXU (Function.curry G) x u) *ᵥ du.ofLp)) := by
    conv_lhs => rw [euc_eq_sum_single dx, euc_eq_sum_single du]
    have hdx0 :
        (∑ i : Fin n, dx i • EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s))) =
          ∑ i : Fin n,
            dx i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s))) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    have h0du :
        ((0 : EuclideanSpace ℝ (Fin n)), ∑ j : Fin s, du j • EuclideanSpace.single j (1 : ℝ)) =
          ∑ j : Fin s,
            du j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [hdx0, h0du]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [euc_inner_toLp_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single j (1 : ℝ)
    have hgx_ev : (fun v ↦ gradX (Function.curry G) x v i) =ᶠ[𝓝 u]
        fun v ↦ fderiv ℝ G (x, v) (ei, 0) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hGev] with v hv
      have h1 := (hv.differentiableAt two_ne_zero).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x))
      have h1' : fderiv ℝ (fun y ↦ G (y, v)) x = _ := h1.fderiv
      change fderiv ℝ (fun y ↦ G (y, v)) x ei = fderiv ℝ G (x, v) (ei, 0)
      rw [h1']; simp
    have hdv := (ContinuousLinearMap.apply ℝ ℝ (ei, 0)).hasFDerivAt.comp u
      (hD_diff.hasFDerivAt.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)))
    have hdv' : fderiv ℝ (fun v ↦ fderiv ℝ G (x, v) (ei, 0)) u = _ := hdv.fderiv
    have hentry : hessXU (Function.curry G) x u i j =
        fderiv ℝ (fderiv ℝ G) (x, u) (0, ej) (ei, 0) := by
      simp only [hessXU_def, Matrix.of_apply, hgx_ev.fderiv_eq, hdv']; simp [ej]
    rw [hentry]; ring
  have hux : fderiv ℝ (fderiv ℝ G) (x, u) (dx, 0) (0, du) =
      fderiv ℝ (fderiv ℝ G) (x, u) (0, du) (dx, 0) :=
    hG.isSymmSndFDerivAt (by simp) (dx, 0) (0, du)
  rw [hxx, huu, hux, hxu]; ring

private lemma hasFDerivAt_quadraticValueModel_eval {n : ℕ} (M : QuadraticValueModel n)
    (hS : M.S.IsSymm) (xHat y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (M.eval xHat)
      (innerSL ℝ (-M.v + WithLp.toLp 2 (M.S *ᵥ (y - xHat).ofLp))) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let Δ := y - xHat
  let p := -M.v + WithLp.toLp 2 (M.S *ᵥ Δ.ofLp)
  have hdiff : ∀ h : EuclideanSpace ℝ (Fin n),
      M.eval xHat (y + h) - M.eval xHat y - inner ℝ p h =
        (1 / 2 : ℝ) * inner ℝ h (WithLp.toLp 2 (M.S *ᵥ h.ofLp)) := fun h ↦ by
    have hyh : y + h - xHat = Δ + h := by simp only [Δ]; abel
    rw [QuadraticValueModel.eval_def, QuadraticValueModel.eval_def, hyh]
    rw [inner_add_right, euc_inner_mulVec_add, inner_add_left, inner_add_left]
    rw [euc_inner_symm_mulVec_comm hS Δ h,
      real_inner_comm (WithLp.toLp 2 (M.S *ᵥ Δ.ofLp)) h]
    dsimp only [p]
    rw [inner_add_left, inner_neg_left]
    ring
  simp_rw [innerSL_apply_apply]
  have hfun : (fun h : EuclideanSpace ℝ (Fin n) ↦
      M.eval xHat (y + h) - M.eval xHat y - inner ℝ p h) =
      fun h ↦ (1 / 2 : ℝ) * inner ℝ h (WithLp.toLp 2 (M.S *ᵥ h.ofLp)) :=
    funext hdiff
  rw [hfun]
  let Lquad : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    euclideanMatrixMulVecRightCLM M.S
  have hbound : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖(1 / 2 : ℝ) * inner ℝ h (WithLp.toLp 2 (M.S *ᵥ h.ofLp))‖ ≤
        ((1 / 2 : ℝ) * ‖Lquad‖) * ‖h‖ ^ 2 := fun h ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hinner : |inner ℝ h (WithLp.toLp 2 (M.S *ᵥ h.ofLp))| ≤ ‖h‖ * ‖Lquad h‖ := by
      simpa [Lquad, euclideanMatrixMulVecRightCLM_apply] using abs_real_inner_le_norm h (Lquad h)
    calc (1 / 2 : ℝ) * |inner ℝ h (WithLp.toLp 2 (M.S *ᵥ h.ofLp))|
        ≤ (1 / 2 : ℝ) * (‖h‖ * ‖Lquad h‖) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (‖h‖ * (‖Lquad‖ * ‖h‖)) := by gcongr; exact Lquad.le_opNorm h
      _ = ((1 / 2 : ℝ) * ‖Lquad‖) * ‖h‖ ^ 2 := by ring
  have hlittle : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ 2) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖) :=
    (Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero
  exact (Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖Lquad‖)
    (Eventually.of_forall fun h ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
      exact hbound h)).trans_isLittleO hlittle.of_norm_right

private lemma contDiff_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (k : WithTop ℕ∞)
    (hf : ∀ i ∈ s, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_quadraticValueModel_eval {n : ℕ} (M : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (M.eval xHat) := by
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have heq : M.eval xHat = fun y : EuclideanSpace ℝ (Fin n) ↦
      M.V0 - ∑ i : Fin n, M.v i * proj i (y - xHat) +
        (1 / 2 : ℝ) * ∑ i : Fin n,
          proj i (y - xHat) * ∑ j : Fin n, M.S i j * proj j (y - xHat) := by
    ext y
    rw [QuadraticValueModel.eval_def, EuclideanSpace.inner_eq_star_dotProduct,
      euc_inner_toLp_mulVec]
    simp only [proj, star_trivial, dotProduct, PiLp.proj_apply, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  have hcoord : ∀ i : Fin n, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ proj i (y - xHat)) :=
    fun i ↦ ((proj i).contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)
  refine (contDiff_const.sub
    (contDiff_finset_sum Finset.univ (fun i y ↦ M.v i * proj i (y - xHat)) 2 fun i _ ↦
      contDiff_const.mul (hcoord i))).add ?_
  exact contDiff_const.mul
    (contDiff_finset_sum (E := EuclideanSpace ℝ (Fin n)) Finset.univ
      (fun i y ↦ proj i (y - xHat) * ∑ j : Fin n, M.S i j * proj j (y - xHat)) 2 fun i _ ↦
        (hcoord i).mul
          (contDiff_finset_sum Finset.univ (fun j y ↦ M.S i j * proj j (y - xHat)) 2 fun j _ ↦
            contDiff_const.mul (hcoord j)))

private lemma differentiableAt_euc_coord {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {F : Z → EuclideanSpace ℝ (Fin n)} {z : Z}
    (hF : DifferentiableAt ℝ F z) (m : Fin n) :
    DifferentiableAt ℝ (fun z' ↦ (F z').ofLp m) z := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) m
  exact proj.differentiableAt.comp z hF

private lemma contDiffAt_euc_coord {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {F : Z → EuclideanSpace ℝ (Fin n)} {z : Z} {k : WithTop ℕ∞}
    (hF : ContDiffAt ℝ k F z) (m : Fin n) :
    ContDiffAt ℝ k (fun z' ↦ (F z').ofLp m) z := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) m
  exact (proj.contDiff.of_le le_top).contDiffAt.comp z hF

private lemma fderiv_euc_coord_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {F : Z → EuclideanSpace ℝ (Fin n)} {z : Z}
    (hF : DifferentiableAt ℝ F z) (m : Fin n) (w : Z) :
    fderiv ℝ (fun z' ↦ (F z').ofLp m) z w = (fderiv ℝ F z w).ofLp m := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) m
  have h := (proj.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  exact congr_fun (congr_arg DFunLike.coe h) w

private lemma euc_inner_sum_smul_mulVec {p q r : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (C : Fin r → Matrix (Fin p) (Fin q) ℝ)
    (c : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (WithLp.toLp 2 ((A + B + ∑ m : Fin r, c m • C m) *ᵥ y.ofLp)) =
      inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) +
        inner ℝ x (WithLp.toLp 2 (B *ᵥ y.ofLp)) +
        ∑ m : Fin r, c m * inner ℝ x (WithLp.toLp 2 (C m *ᵥ y.ofLp)) := by
  have hsum_apply : ∀ i j, (∑ m : Fin r, c m • C m) i j = ∑ m : Fin r, c m * C m i j := by
    intro i j; simp [Matrix.sum_apply]
  simp only [euc_inner_toLp_mulVec, Matrix.add_apply, hsum_apply, Finset.mul_sum]
  have h1 : (∑ i : Fin p, ∑ j : Fin q,
      (x.ofLp i * (A i j + B i j) * y.ofLp j +
        ∑ m : Fin r, x.ofLp i * (c m * C m i j) * y.ofLp j)) =
      (∑ i : Fin p, ∑ j : Fin q, x.ofLp i * A i j * y.ofLp j) +
      (∑ i : Fin p, ∑ j : Fin q, x.ofLp i * B i j * y.ofLp j) +
      ∑ i : Fin p, ∑ j : Fin q, ∑ m : Fin r, x.ofLp i * (c m * C m i j) * y.ofLp j := by
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin p, ∑ j : Fin q, ∑ m : Fin r, x.ofLp i * (c m * C m i j) * y.ofLp j) =
      ∑ m : Fin r, ∑ i : Fin p, ∑ j : Fin q, c m * (x.ofLp i * C m i j * y.ofLp j) := by
    calc (∑ i : Fin p, ∑ j : Fin q, ∑ m : Fin r, x.ofLp i * (c m * C m i j) * y.ofLp j)
        = ∑ i : Fin p, ∑ m : Fin r, ∑ j : Fin q, x.ofLp i * (c m * C m i j) * y.ofLp j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ m : Fin r, ∑ i : Fin p, ∑ j : Fin q, c m * (x.ofLp i * C m i j * y.ofLp j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
  calc (∑ i : Fin p, ∑ j : Fin q,
        x.ofLp i * (A i j + B i j + ∑ m : Fin r, c m * C m i j) * y.ofLp j)
      = ∑ i : Fin p, ∑ j : Fin q,
          (x.ofLp i * (A i j + B i j) * y.ofLp j +
            ∑ m : Fin r, x.ofLp i * (c m * C m i j) * y.ofLp j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [h1, h2]

end PrivateDerivBridges

/-! ### Second-order expansion of the stage action-value composition -/

section SecondOrderExpansion

/-- Exact second-order action-value expansion of `ℓ_k(x, u) + V̂_{k+1}(f_k(x, u))` around
`(xHat, uHat)` allowing general dynamics residual `Δ = f_k(xHat, uHat) - xHatNext`. -/
noncomputable def ddpSecondOrderExpand {n s : ℕ}
    (f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (VNext : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (xHatNext : EuclideanSpace ℝ (Fin n)) : QuadraticActionValueModel n s :=
  let Δ := f_k xHat uHat - xHatNext
  let p := -VNext.v + WithLp.toLp 2 (VNext.S *ᵥ Δ.ofLp)
  let Fx := jacX f_k xHat uHat
  let Fu := jacU f_k xHat uHat
  (ℓ_k xHat uHat + VNext.eval xHatNext (f_k xHat uHat),
    gradX ℓ_k xHat uHat + WithLp.toLp 2 (Fxᵀ *ᵥ p.ofLp),
    gradU ℓ_k xHat uHat + WithLp.toLp 2 (Fuᵀ *ᵥ p.ofLp),
    hessXX ℓ_k xHat uHat + Fxᵀ * VNext.S * Fx +
      ∑ m : Fin n, p m • hessXXCoord f_k xHat uHat m,
    hessXU ℓ_k xHat uHat + Fxᵀ * VNext.S * Fu +
      ∑ m : Fin n, p m • hessXUCoord f_k xHat uHat m,
    hessUU ℓ_k xHat uHat + Fuᵀ * VNext.S * Fu +
      ∑ m : Fin n, p m • hessUUCoord f_k xHat uHat m)

/-- Definitional characterization of `Optimization.ddpSecondOrderExpand`. -/
theorem ddpSecondOrderExpand_def {n s : ℕ}
    (f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (VNext : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (xHatNext : EuclideanSpace ℝ (Fin n)) :
    ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext =
      let Δ := f_k xHat uHat - xHatNext
      let p := -VNext.v + WithLp.toLp 2 (VNext.S *ᵥ Δ.ofLp)
      let Fx := jacX f_k xHat uHat
      let Fu := jacU f_k xHat uHat
      (ℓ_k xHat uHat + VNext.eval xHatNext (f_k xHat uHat),
        gradX ℓ_k xHat uHat + WithLp.toLp 2 (Fxᵀ *ᵥ p.ofLp),
        gradU ℓ_k xHat uHat + WithLp.toLp 2 (Fuᵀ *ᵥ p.ofLp),
        hessXX ℓ_k xHat uHat + Fxᵀ * VNext.S * Fx +
          ∑ m : Fin n, p m • hessXXCoord f_k xHat uHat m,
        hessXU ℓ_k xHat uHat + Fxᵀ * VNext.S * Fu +
          ∑ m : Fin n, p m • hessXUCoord f_k xHat uHat m,
        hessUU ℓ_k xHat uHat + Fuᵀ * VNext.S * Fu +
          ∑ m : Fin n, p m • hessUUCoord f_k xHat uHat m) := by
  unfold ddpSecondOrderExpand
  rfl

/-- Symmetry of the state Hessian block `Qxx` of `ddpSecondOrderExpand` for `C^2` problem data and
symmetric `VNext.S`. -/
theorem isSymm_ddpSecondOrderExpand_Qxx {n s : ℕ}
    {f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n)}
    {ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    {VNext : QuadraticValueModel n}
    {xHat : EuclideanSpace ℝ (Fin n)} {uHat : EuclideanSpace ℝ (Fin s)}
    (xHatNext : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 (Function.uncurry f_k) (xHat, uHat))
    (hℓ : ContDiffAt ℝ 2 (Function.uncurry ℓ_k) (xHat, uHat))
    (hS : VNext.S.IsSymm) :
    (ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext).Qxx.IsSymm := by
  have hℓxx : (hessXX ℓ_k xHat uHat).IsSymm := isSymm_eucHess (contDiffAt_pair_left hℓ)
  have hfxx : ∀ m : Fin n, (hessXXCoord f_k xHat uHat m).IsSymm := fun m ↦
    isSymm_eucHess (contDiffAt_pair_left (contDiffAt_euc_coord hf m))
  let Fx := jacX f_k xHat uHat
  have hquad : (Fxᵀ * VNext.S * Fx).IsSymm := by
    calc (Fxᵀ * VNext.S * Fx)ᵀ = Fxᵀ * (VNext.Sᵀ * Fxᵀᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
      _ = Fxᵀ * VNext.S * Fx := by rw [hS, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsum : (∑ m : Fin n,
      (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k xHat uHat - xHatNext).ofLp)) m •
        hessXXCoord f_k xHat uHat m).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show hessXXCoord f_k xHat uHat m j i = (hessXXCoord f_k xHat uHat m)ᵀ i j from rfl,
      hfxx m]
  rw [ddpSecondOrderExpand_def]
  exact (hℓxx.add hquad).add hsum

/-- Symmetry of the control Hessian block `Quu` of `ddpSecondOrderExpand` for `C^2` problem data
and symmetric `VNext.S`. -/
theorem isSymm_ddpSecondOrderExpand_Quu {n s : ℕ}
    {f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n)}
    {ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    {VNext : QuadraticValueModel n}
    {xHat : EuclideanSpace ℝ (Fin n)} {uHat : EuclideanSpace ℝ (Fin s)}
    (xHatNext : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 (Function.uncurry f_k) (xHat, uHat))
    (hℓ : ContDiffAt ℝ 2 (Function.uncurry ℓ_k) (xHat, uHat))
    (hS : VNext.S.IsSymm) :
    (ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext).Quu.IsSymm := by
  have hℓuu : (hessUU ℓ_k xHat uHat).IsSymm := isSymm_eucHess (contDiffAt_pair_right hℓ)
  have hfuu : ∀ m : Fin n, (hessUUCoord f_k xHat uHat m).IsSymm := fun m ↦
    isSymm_eucHess (contDiffAt_pair_right (contDiffAt_euc_coord hf m))
  let Fu := jacU f_k xHat uHat
  have hquad : (Fuᵀ * VNext.S * Fu).IsSymm := by
    calc (Fuᵀ * VNext.S * Fu)ᵀ = Fuᵀ * (VNext.Sᵀ * Fuᵀᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
      _ = Fuᵀ * VNext.S * Fu := by rw [hS, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsum : (∑ m : Fin n,
      (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k xHat uHat - xHatNext).ofLp)) m •
        hessUUCoord f_k xHat uHat m).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show hessUUCoord f_k xHat uHat m j i = (hessUUCoord f_k xHat uHat m)ᵀ i j from rfl,
      hfuu m]
  rw [ddpSecondOrderExpand_def]
  exact (hℓuu.add hquad).add hsum

/-- Exact first-order Fréchet derivative match of `ddpSecondOrderExpand` with
`z ↦ ℓ_k z.1 z.2 + VNext.eval xHatNext (f_k z.1 z.2)` at `(xHat, uHat)`. -/
theorem ddpSecondOrderExpand_fderiv_eq {n s : ℕ}
    {f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n)}
    {ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (VNext : QuadraticValueModel n)
    {xHat : EuclideanSpace ℝ (Fin n)} {uHat : EuclideanSpace ℝ (Fin s)}
    (xHatNext : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ (Function.uncurry f_k) (xHat, uHat))
    (hℓ : DifferentiableAt ℝ (Function.uncurry ℓ_k) (xHat, uHat))
    (hS : VNext.S.IsSymm)
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin s)) :
    let M := ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      ℓ_k z.1 z.2 + VNext.eval xHatNext (f_k z.1 z.2)) (xHat, uHat) (dx, du) =
      inner ℝ M.Qx dx + inner ℝ M.Qu du := by
  dsimp only
  let p := -VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k xHat uHat - xHatNext).ofLp)
  have hV_deriv := hasFDerivAt_quadraticValueModel_eval VNext hS xHatNext (f_k xHat uHat)
  have hcomp := hV_deriv.comp (xHat, uHat) hf.hasFDerivAt
  have htot := hℓ.hasFDerivAt.add hcomp
  change fderiv ℝ (Function.uncurry ℓ_k + VNext.eval xHatNext ∘ Function.uncurry f_k)
    (xHat, uHat) (dx, du) = _
  rw [htot.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hℓ_part : fderiv ℝ (Function.uncurry ℓ_k) (xHat, uHat) (dx, du) =
      inner ℝ (gradX ℓ_k xHat uHat) dx + inner ℝ (gradU ℓ_k xHat uHat) du :=
    pair_fderiv_eq hℓ
  have hf_part : inner ℝ p (fderiv ℝ (Function.uncurry f_k) (xHat, uHat) (dx, du)) =
      inner ℝ (WithLp.toLp 2 ((jacX f_k xHat uHat)ᵀ *ᵥ p.ofLp)) dx +
        inner ℝ (WithLp.toLp 2 ((jacU f_k xHat uHat)ᵀ *ᵥ p.ofLp)) du := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hcoord : ∀ m : Fin n,
        (fderiv ℝ (Function.uncurry f_k) (xHat, uHat) (dx, du)).ofLp m =
          inner ℝ (gradX (fun y v ↦ (f_k y v).ofLp m) xHat uHat) dx +
            inner ℝ (gradU (fun y v ↦ (f_k y v).ofLp m) xHat uHat) du := fun m ↦ by
      rw [← fderiv_euc_coord_apply hf m (dx, du)]
      exact pair_fderiv_eq (G := fun z ↦ (f_k z.1 z.2).ofLp m)
        (differentiableAt_euc_coord hf m)
    have hsum_coord :
        ∑ m : Fin n,
          (fderiv ℝ (Function.uncurry f_k) (xHat, uHat) (dx, du)).ofLp m * p.ofLp m =
          (∑ m : Fin n, inner ℝ (gradX (fun y v ↦ (f_k y v).ofLp m) xHat uHat) dx * p.ofLp m) +
            (∑ m : Fin n,
              inner ℝ (gradU (fun y v ↦ (f_k y v).ofLp m) xHat uHat) du * p.ofLp m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hcoord m, add_mul]
    rw [hsum_coord, euc_inner_transpose_mulVec, euc_inner_transpose_mulVec,
      euc_inner_toLp_mulVec, euc_inner_toLp_mulVec]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul, jacX_def, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul, jacU_def, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hℓ_part, hf_part, ddpSecondOrderExpand_def]
  simp only [QuadraticActionValueModel.Qx_def, QuadraticActionValueModel.Qu_def, inner_add_left]
  ring

/-- Exact second-order Fréchet derivative match of `ddpSecondOrderExpand` with
`z ↦ ℓ_k z.1 z.2 + VNext.eval xHatNext (f_k z.1 z.2)` along `(dx, du)` at `(xHat, uHat)`. -/
theorem ddpSecondOrderExpand_snd_fderiv_eq {n s : ℕ}
    {f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n)}
    {ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (VNext : QuadraticValueModel n)
    {xHat : EuclideanSpace ℝ (Fin n)} {uHat : EuclideanSpace ℝ (Fin s)}
    (xHatNext : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 (Function.uncurry f_k) (xHat, uHat))
    (hℓ : ContDiffAt ℝ 2 (Function.uncurry ℓ_k) (xHat, uHat))
    (hS : VNext.S.IsSymm)
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin s)) :
    let M := ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      ℓ_k z.1 z.2 + VNext.eval xHatNext (f_k z.1 z.2))) (xHat, uHat) (dx, du) (dx, du) =
      inner ℝ dx (WithLp.toLp 2 (M.Qxx *ᵥ dx.ofLp)) +
        2 * inner ℝ dx (WithLp.toLp 2 (M.Qxu *ᵥ du.ofLp)) +
        inner ℝ du (WithLp.toLp 2 (M.Quu *ᵥ du.ofLp)) := by
  dsimp only
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)
  let zHat : Z := (xHat, uHat)
  let w : Z := (dx, du)
  let p := -VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k xHat uHat - xHatNext).ofLp)
  let Qcal : Z → ℝ := fun z ↦ ℓ_k z.1 z.2 + VNext.eval xHatNext (f_k z.1 z.2)
  have hQ_c2 : ContDiffAt ℝ 2 Qcal zHat :=
    hℓ.add ((contDiff_quadraticValueModel_eval VNext xHatNext).contDiffAt.comp zHat hf)
  have hchain_ev : (fun z : Z ↦ fderiv ℝ Qcal z w) =ᶠ[𝓝 zHat]
      fun z : Z ↦ fderiv ℝ (Function.uncurry ℓ_k) z w +
        ∑ m : Fin n,
          (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k z.1 z.2 - xHatNext).ofLp)).ofLp m *
            fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) z w := by
    have hf_ev : ∀ᶠ z in 𝓝 zHat, DifferentiableAt ℝ (Function.uncurry f_k) z :=
      (hf.eventually (n := 2) (by decide)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero
    have hℓ_ev : ∀ᶠ z in 𝓝 zHat, DifferentiableAt ℝ (Function.uncurry ℓ_k) z :=
      (hℓ.eventually (n := 2) (by decide)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero
    filter_upwards [hf_ev, hℓ_ev] with z hfz hℓz
    have hVz := hasFDerivAt_quadraticValueModel_eval VNext hS xHatNext (f_k z.1 z.2)
    have hcompz := hVz.comp z hfz.hasFDerivAt
    change fderiv ℝ (Function.uncurry ℓ_k + VNext.eval xHatNext ∘ Function.uncurry f_k) z w = _
    rw [(hℓz.hasFDerivAt.add hcompz).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := fderiv_euc_coord_apply hfz m w
    change fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) z w = _ at hm
    rw [hm]; ring
  have hQ_snd_expand : fderiv ℝ (fderiv ℝ Qcal) zHat w w =
      fderiv ℝ (fderiv ℝ (Function.uncurry ℓ_k)) zHat w w +
        inner ℝ (WithLp.toLp 2 (VNext.S *ᵥ (fderiv ℝ (Function.uncurry f_k) zHat w).ofLp))
          (fderiv ℝ (Function.uncurry f_k) zHat w) +
        ∑ m : Fin n, p m * fderiv ℝ (fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m)) zHat w w := by
    rw [← fderiv_apply_fderiv_eq hQ_c2, hchain_ev.fderiv_eq]
    have hDℓ : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry ℓ_k)) zHat :=
      (hℓ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hDfm : ∀ m : Fin n,
        DifferentiableAt ℝ (fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m)) zHat := fun m ↦
      ((contDiffAt_euc_coord hf m).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hℓw : HasFDerivAt (fun z : Z ↦ fderiv ℝ (Function.uncurry ℓ_k) z w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (Function.uncurry ℓ_k)) zHat))
        zHat :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp zHat hDℓ.hasFDerivAt
    have hfmw : ∀ m : Fin n, HasFDerivAt
        (fun z : Z ↦ fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) z w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp
          (fderiv ℝ (fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m)) zHat)) zHat := fun m ↦
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp zHat (hDfm m).hasFDerivAt
    have hpm : ∀ m : Fin n, HasFDerivAt
        (fun z : Z ↦
          (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k z.1 z.2 - xHatNext).ofLp)).ofLp m)
        ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) m).comp
          ((euclideanMatrixMulVecRightCLM VNext.S).comp
            (fderiv ℝ (Function.uncurry f_k) zHat))) zHat := fun m ↦ by
      let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) m
      have h1 := ((euclideanMatrixMulVecRightCLM VNext.S).hasFDerivAt.comp zHat
        ((hf.differentiableAt two_ne_zero).hasFDerivAt.sub_const xHatNext)).const_add (-VNext.v)
      have h2 := proj.hasFDerivAt.comp zHat h1
      have heq : (fun z : Z ↦
          proj (-VNext.v +
            euclideanMatrixMulVecRightCLM VNext.S (Function.uncurry f_k z - xHatNext))) =
          fun z : Z ↦
            (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k z.1 z.2 - xHatNext).ofLp)).ofLp m := by
        ext z; simp [proj, euclideanMatrixMulVecRightCLM_apply, Function.uncurry]
      exact heq ▸ h2
    have hsum_deriv := hℓw.add (HasFDerivAt.sum (u := Finset.univ) fun m _ ↦ (hpm m).mul (hfmw m))
    have hsum_eq :
        ((fun z : Z ↦ fderiv ℝ (Function.uncurry ℓ_k) z w) +
          ∑ m : Fin n,
            (fun z : Z ↦
              (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k z.1 z.2 - xHatNext).ofLp)).ofLp m) *
            (fun z : Z ↦ fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) z w)) =
        fun z : Z ↦ fderiv ℝ (Function.uncurry ℓ_k) z w +
          ∑ m : Fin n,
            (-VNext.v + WithLp.toLp 2 (VNext.S *ᵥ (f_k z.1 z.2 - xHatNext).ofLp)).ofLp m *
              fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) z w := by
      ext z; simp
    rw [← hsum_eq, hsum_deriv.fderiv]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply, PiLp.proj_apply,
      euclideanMatrixMulVecRightCLM_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hinner_f :
        ∑ m : Fin n,
          fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) zHat w *
            (VNext.S *ᵥ (fderiv ℝ (Function.uncurry f_k) zHat w).ofLp) m =
        inner ℝ (WithLp.toLp 2 (VNext.S *ᵥ (fderiv ℝ (Function.uncurry f_k) zHat w).ofLp))
          (fderiv ℝ (Function.uncurry f_k) zHat w) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := fderiv_euc_coord_apply (hf.differentiableAt two_ne_zero) m w
      change fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) zHat w = _ at hm
      rw [hm]
    rw [hinner_f]
    ring
  have hℓ_snd := pair_snd_fderiv_eq (dx := dx) (du := du) hℓ
  have hfm_snd : ∀ m : Fin n,
      fderiv ℝ (fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m)) zHat w w =
        inner ℝ dx (WithLp.toLp 2 ((hessXXCoord f_k xHat uHat m) *ᵥ dx.ofLp)) +
          2 * inner ℝ dx (WithLp.toLp 2 ((hessXUCoord f_k xHat uHat m) *ᵥ du.ofLp)) +
          inner ℝ du (WithLp.toLp 2 ((hessUUCoord f_k xHat uHat m) *ᵥ du.ofLp)) := fun m ↦
    pair_snd_fderiv_eq (contDiffAt_euc_coord hf m)
  have hjac_w : fderiv ℝ (Function.uncurry f_k) zHat w =
      WithLp.toLp 2 ((jacX f_k xHat uHat) *ᵥ dx.ofLp + (jacU f_k xHat uHat) *ᵥ du.ofLp) := by
    ext m
    have h1 := pair_fderiv_eq (G := fun z' ↦ (f_k z'.1 z'.2).ofLp m) (dx := dx) (du := du)
      (differentiableAt_euc_coord (hf.differentiableAt two_ne_zero) m)
    rw [← fderiv_euc_coord_apply (hf.differentiableAt two_ne_zero) m w]
    change (fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m) (xHat, uHat)) (dx, du) = _ at h1 ⊢
    rw [h1]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, jacX_def, jacU_def, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]; rfl
  let Fx := jacX f_k xHat uHat
  let Fu := jacU f_k xHat uHat
  have hquad_f :
      inner ℝ (WithLp.toLp 2 (VNext.S *ᵥ (fderiv ℝ (Function.uncurry f_k) zHat w).ofLp))
        (fderiv ℝ (Function.uncurry f_k) zHat w) =
      inner ℝ dx (WithLp.toLp 2 ((Fxᵀ * VNext.S * Fx) *ᵥ dx.ofLp)) +
        2 * inner ℝ dx (WithLp.toLp 2 ((Fxᵀ * VNext.S * Fu) *ᵥ du.ofLp)) +
        inner ℝ du (WithLp.toLp 2 ((Fuᵀ * VNext.S * Fu) *ᵥ du.ofLp)) := by
    rw [hjac_w]
    have hsum_v : WithLp.toLp 2 (Fx *ᵥ dx.ofLp + Fu *ᵥ du.ofLp) =
        WithLp.toLp 2 (Fx *ᵥ dx.ofLp) + WithLp.toLp 2 (Fu *ᵥ du.ofLp) := by ext i; simp
    have hS_add : WithLp.toLp 2
        (VNext.S *ᵥ (WithLp.toLp 2 (Fx *ᵥ dx.ofLp) + WithLp.toLp 2 (Fu *ᵥ du.ofLp)).ofLp) =
        WithLp.toLp 2 (VNext.S *ᵥ (WithLp.toLp 2 (Fx *ᵥ dx.ofLp)).ofLp) +
          WithLp.toLp 2 (VNext.S *ᵥ (WithLp.toLp 2 (Fu *ᵥ du.ofLp)).ofLp) := by
      ext i; simp [Matrix.mulVec_add]
    rw [hsum_v, hS_add, inner_add_left, inner_add_right, inner_add_right]
    have hcross : inner ℝ (WithLp.toLp 2 (VNext.S *ᵥ (WithLp.toLp 2 (Fx *ᵥ dx.ofLp)).ofLp))
        (WithLp.toLp 2 (Fu *ᵥ du.ofLp)) =
        inner ℝ (WithLp.toLp 2 (VNext.S *ᵥ (WithLp.toLp 2 (Fu *ᵥ du.ofLp)).ofLp))
          (WithLp.toLp 2 (Fx *ᵥ dx.ofLp)) := by
      rw [real_inner_comm, euc_inner_symm_mulVec_comm hS, real_inner_comm]
    have hquad_term : ∀ {p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
        (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q)),
        inner ℝ (WithLp.toLp 2 (VNext.S *ᵥ (WithLp.toLp 2 (B *ᵥ b.ofLp)).ofLp))
          (WithLp.toLp 2 (A *ᵥ a.ofLp)) =
          inner ℝ a (WithLp.toLp 2 ((Aᵀ * VNext.S * B) *ᵥ b.ofLp)) := fun A B a b ↦ by
      rw [real_inner_comm, Matrix.mul_assoc, euc_inner_mul_mulVec, Matrix.transpose_transpose,
        euc_inner_mul_mulVec, hS, euc_inner_symm_mulVec_comm hS]; exact real_inner_comm _ _
    rw [hcross, hquad_term Fx Fx dx dx, hquad_term Fx Fu dx du, hquad_term Fu Fu du du]; ring
  rw [hQ_snd_expand, hℓ_snd, hquad_f]
  have hsum_terms :
      ∑ m : Fin n, p m * fderiv ℝ (fderiv ℝ (fun z' : Z ↦ (f_k z'.1 z'.2).ofLp m)) zHat w w =
        (∑ m : Fin n, p m * inner ℝ dx (WithLp.toLp 2 ((hessXXCoord f_k xHat uHat m) *ᵥ dx.ofLp))) +
          2 * (∑ m : Fin n,
            p m * inner ℝ dx (WithLp.toLp 2 ((hessXUCoord f_k xHat uHat m) *ᵥ du.ofLp))) +
          (∑ m : Fin n,
            p m * inner ℝ du (WithLp.toLp 2 ((hessUUCoord f_k xHat uHat m) *ᵥ du.ofLp))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hfm_snd m]; ring
  rw [hsum_terms, ddpSecondOrderExpand_def]
  simp only [QuadraticActionValueModel.Qxx_def, QuadraticActionValueModel.Qxu_def,
    QuadraticActionValueModel.Quu_def, Function.curry_uncurry]
  rw [euc_inner_sum_smul_mulVec, euc_inner_sum_smul_mulVec, euc_inner_sum_smul_mulVec]; ring

end SecondOrderExpansion

end Optimization
