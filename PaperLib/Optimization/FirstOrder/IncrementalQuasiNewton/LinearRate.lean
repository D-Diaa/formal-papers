module

public import PaperLib.Optimization.FirstOrder.IncrementalQuasiNewton.Basic
public import PaperLib.Optimization.FirstOrder.IncrementalQuasiNewton.Contraction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Incremental Quasi-Newton (IQN): Cyclic Trajectory and Local R-Linear Rate

Cyclic trajectory infrastructure, operator-norm and error-identity estimates, and the repaired
local $R$-linear convergence theorem (Mokhtari–Eisen–Ribeiro Lemma 3) for Incremental
Quasi-Newton (IQN).

## Main declarations

* **Cyclic IQN index & trajectory**: `Optimization.cyclicIndex`, `Optimization.nextCyclicStep`,
  `Optimization.iqnCyclicSeq`, `Optimization.iqnIterate`, `Optimization.iqnMemPoint`,
  `Optimization.iqnMemGrad`, `Optimization.iqnStepDisp`, `Optimization.iqnCyclicSeq_v_eq_gradF`,
  `Optimization.iqnCyclicSeq_invariants`, `Optimization.iqnCyclicSeq_B_eq_of_le_le_nextCyclicStep`,
  `Optimization.iqnCyclicSeq_z_eq_of_le_le_nextCyclicStep`, `Optimization.iqnCyclicSeq_z_eq_ω`,
  `Optimization.iqnCyclicSeq_z_eq_ω_ge_cycle`, `Optimization.sum_grad_eq_zero_of_isLocalMin`.
* **Operator norm & IQN error-identity helpers**:
  `Optimization.norm_toEuclideanCLM_le_of_loewner`,
  `Optimization.norm_toEuclideanCLM_inv_le_of_loewner`,
  `Optimization.loewner_inv_of_loewner_up`,
  `Optimization.norm_toEuclideanCLM_inv_invSqrtMat_sq_le`,
  `Optimization.norm_toEuclideanCLM_sub_le_of_weightedFrobNorm`,
  `Optimization.iqn_step_error_identity`, `Optimization.iqn_step_error_norm_le`.
* **Local $R$-linear convergence**: `Optimization.iqnStateInv`, `Optimization.iqnLemma1At`,
  `Optimization.mokhtari_lemma3`.
-/

@[expose] public section

open Matrix

namespace Optimization

private lemma norm_sq_eq_dotProduct_conv {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]

private lemma abs_dotProduct_le_norm_mul {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    |u.ofLp ⬝ᵥ v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.ofLp v.ofLp
  have hsq : |u.ofLp ⬝ᵥ v.ofLp| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow, norm_sq_eq_dotProduct_conv u, norm_sq_eq_dotProduct_conv v]
    simpa only [dotProduct, ← sq] using hcs
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hsq

private lemma mulVec_dotProduct_mulVec_conv {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x y : ι → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-! ### 1. Cyclic IQN Index and Trajectory -/

section CyclicTrajectory

/-- Cyclic component index `k mod m` in `Fin m` for `0 < m`. -/
def cyclicIndex (m : ℕ) (hm : 0 < m) (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt k hm⟩

/-- Definitional unfolding of `Optimization.cyclicIndex`. -/
theorem cyclicIndex_def (m : ℕ) (hm : 0 < m) (k : ℕ) :
    cyclicIndex m hm k = ⟨k % m, Nat.mod_lt k hm⟩ := rfl

@[simp, grind =]
theorem cyclicIndex_val (m : ℕ) (hm : 0 < m) (k : ℕ) : (cyclicIndex m hm k).val = k % m := rfl

/-- Periodicity of `Optimization.cyclicIndex` under right addition of `c * m`. -/
theorem cyclicIndex_add_mul (m : ℕ) (hm : 0 < m) (k c : ℕ) :
    cyclicIndex m hm (k + c * m) = cyclicIndex m hm k := by
  ext; simp [Nat.add_mul_mod_self_right]

/-- Periodicity of `Optimization.cyclicIndex` under left addition of `c * m`. -/
theorem cyclicIndex_mul_add (m : ℕ) (hm : 0 < m) (c k : ℕ) :
    cyclicIndex m hm (c * m + k) = cyclicIndex m hm k := by
  ext; simp

/-- Exact value `cyclicIndex m hm (c * m + j.val) = j` for `j : Fin m`. -/
@[simp, grind =]
theorem cyclicIndex_mul_add_lt (m : ℕ) (hm : 0 < m) (c : ℕ) (j : Fin m) :
    cyclicIndex m hm (c * m + j.val) = j := by
  ext; simp [Nat.mod_eq_of_lt j.isLt]

/-- First step `s ≥ t` at which component `i : Fin m` is visited by `Optimization.cyclicIndex`. -/
def nextCyclicStep (m : ℕ) (t : ℕ) (i : Fin m) : ℕ :=
  t + (i.val + m - t % m) % m

/-- Definitional unfolding of `Optimization.nextCyclicStep`. -/
theorem nextCyclicStep_def (m : ℕ) (t : ℕ) (i : Fin m) :
    nextCyclicStep m t i = t + (i.val + m - t % m) % m := rfl

/-- `t ≤ nextCyclicStep m t i`. -/
theorem le_nextCyclicStep (m : ℕ) (t : ℕ) (i : Fin m) :
    t ≤ nextCyclicStep m t i := Nat.le_add_right t _

/-- `nextCyclicStep m t i < t + m`. -/
theorem nextCyclicStep_lt_add (m : ℕ) (t : ℕ) (i : Fin m) :
    nextCyclicStep m t i < t + m := Nat.add_lt_add_left (Nat.mod_lt _ i.pos) t

/-- `Optimization.nextCyclicStep` lands on component `i`. -/
@[simp, grind =]
theorem cyclicIndex_nextCyclicStep (m : ℕ) (hm : 0 < m) (t : ℕ) (i : Fin m) :
    cyclicIndex m hm (nextCyclicStep m t i) = i := by
  ext
  rw [cyclicIndex_val, nextCyclicStep_def, Nat.add_mod_mod, ← Nat.mod_add_mod]
  have ht : t % m ≤ i.val + m := (Nat.mod_lt t hm).le.trans (Nat.le_add_left m i.val)
  rw [Nat.add_sub_cancel' ht, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- No step strictly between `t` (inclusive) and `nextCyclicStep m t i` (exclusive) visits
component `i`. -/
theorem cyclicIndex_ne_of_le_lt_nextCyclicStep {m : ℕ} (hm : 0 < m) {t s : ℕ} {i : Fin m}
    (hts : t ≤ s) (hs : s < nextCyclicStep m t i) : cyclicIndex m hm s ≠ i := by
  intro heq
  have hval : (t + (s - t)) % m = i.val := by
    rw [Nat.add_sub_cancel' hts]; exact congrArg Fin.val heq
  have hd_lt : s - t < (i.val + m - t % m) % m := by rw [nextCyclicStep_def] at hs; omega
  have hd_m : s - t < m := hd_lt.trans (Nat.mod_lt _ hm)
  have htm : t % m < m := Nat.mod_lt t hm
  have hs1 : (t % m + (s - t)) % m = i.val := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd_m] at hval; exact hval
  have hcancel : (t % m + (s - t) + (m - t % m)) % m = (i.val + (m - t % m)) % m := by
    rw [Nat.add_mod (t % m + (s - t)), hs1, Nat.add_mod_mod]
  rw [show t % m + (s - t) + (m - t % m) = m + (s - t) by omega,
    show i.val + (m - t % m) = i.val + m - t % m by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt hd_m] at hcancel
  omega

section Sequence

variable {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cyclic IQN state trajectory starting from `ω₀` and initial component Hessians `B₀` using exact
component gradients `gradF`. Updates are skipped via `decide (s ≠ 0)` when `s = 0`. -/
noncomputable def iqnCyclicSeq (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) : ℕ → IQNState m ι
  | 0 => IQNState.init ω₀.ofLp (fun i ↦ (gradF i ω₀).ofLp) B₀
  | k + 1 =>
    let st := iqnCyclicSeq gradF ω₀ B₀ k
    let i_k := cyclicIndex m hm k
    let ω_next := WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g))
    let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
    st.step i_k (gradF i_k ω_next).ofLp (decide (s ≠ 0)) none

/-- Initial state of `Optimization.iqnCyclicSeq`. -/
@[simp, grind =]
theorem iqnCyclicSeq_zero (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) :
    iqnCyclicSeq hm gradF ω₀ B₀ 0 = IQNState.init ω₀.ofLp (fun i ↦ (gradF i ω₀).ofLp) B₀ := rfl

/-- Step recurrence of `Optimization.iqnCyclicSeq`. -/
theorem iqnCyclicSeq_succ (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) :
    iqnCyclicSeq hm gradF ω₀ B₀ (k + 1) =
      let st := iqnCyclicSeq hm gradF ω₀ B₀ k; let i_k := cyclicIndex m hm k
      let ω_next := WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g))
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      st.step i_k (gradF i_k ω_next).ofLp (decide (s ≠ 0)) none := rfl

/-- Euclidean-space iterate `ω_k` along `Optimization.iqnCyclicSeq`. -/
noncomputable def iqnIterate (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (iqnCyclicSeq hm gradF ω₀ B₀ k).ω

/-- Definitional unfolding of `Optimization.iqnIterate`. -/
theorem iqnIterate_def (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) :
    iqnIterate hm gradF ω₀ B₀ k = WithLp.toLp 2 (iqnCyclicSeq hm gradF ω₀ B₀ k).ω := rfl

/-- Euclidean-space stored memory iterate `z_{k, i}` along `Optimization.iqnCyclicSeq`. -/
noncomputable def iqnMemPoint (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) (i : Fin m) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((iqnCyclicSeq hm gradF ω₀ B₀ k).z i)

/-- Definitional unfolding of `Optimization.iqnMemPoint`. -/
theorem iqnMemPoint_def (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) (i : Fin m) :
    iqnMemPoint hm gradF ω₀ B₀ k i = WithLp.toLp 2 ((iqnCyclicSeq hm gradF ω₀ B₀ k).z i) := rfl

/-- Euclidean-space stored memory gradient `v_{k, i}` along `Optimization.iqnCyclicSeq`. -/
noncomputable def iqnMemGrad (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) (i : Fin m) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((iqnCyclicSeq hm gradF ω₀ B₀ k).v i)

/-- Definitional unfolding of `Optimization.iqnMemGrad`. -/
theorem iqnMemGrad_def (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) (i : Fin m) :
    iqnMemGrad hm gradF ω₀ B₀ k i = WithLp.toLp 2 ((iqnCyclicSeq hm gradF ω₀ B₀ k).v i) := rfl

/-- Step displacement `s_k = ω_{k + 1} - z_{k, i_k}` in `EuclideanSpace ℝ ι`. -/
noncomputable def iqnStepDisp (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) : EuclideanSpace ℝ ι :=
  iqnIterate hm gradF ω₀ B₀ (k + 1) - iqnMemPoint hm gradF ω₀ B₀ k (cyclicIndex m hm k)

/-- Definitional unfolding of `Optimization.iqnStepDisp`. -/
theorem iqnStepDisp_def (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) :
    iqnStepDisp hm gradF ω₀ B₀ k =
      iqnIterate hm gradF ω₀ B₀ (k + 1) - iqnMemPoint hm gradF ω₀ B₀ k (cyclicIndex m hm k) := rfl

@[simp, grind =]
theorem iqnCyclicSeq_ω_zero (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) :
    (iqnCyclicSeq hm gradF ω₀ B₀ 0).ω = ω₀.ofLp := rfl

theorem iqnCyclicSeq_ω_succ (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) :
    (iqnCyclicSeq hm gradF ω₀ B₀ (k + 1)).ω = (iqnCyclicSeq hm gradF ω₀ B₀ k).BsumInv *ᵥ
      ((iqnCyclicSeq hm gradF ω₀ B₀ k).u - (iqnCyclicSeq hm gradF ω₀ B₀ k).g) := rfl

@[simp, grind =]
theorem iqnIterate_zero (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) :
    iqnIterate hm gradF ω₀ B₀ 0 = ω₀ := rfl

@[simp, grind =]
theorem iqnCyclicSeq_z_zero (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (i : Fin m) :
    (iqnCyclicSeq hm gradF ω₀ B₀ 0).z i = ω₀.ofLp := rfl

@[simp, grind =]
theorem iqnCyclicSeq_z_succ_self (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) :
    (iqnCyclicSeq hm gradF ω₀ B₀ (k + 1)).z (cyclicIndex m hm k) =
      (iqnCyclicSeq hm gradF ω₀ B₀ (k + 1)).ω := by
  rw [iqnCyclicSeq_succ, IQNState.step_z, Function.update_self]; rfl

theorem iqnCyclicSeq_z_succ_ne (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) {i : Fin m}
    (hi : i ≠ cyclicIndex m hm k) :
    (iqnCyclicSeq hm gradF ω₀ B₀ (k + 1)).z i = (iqnCyclicSeq hm gradF ω₀ B₀ k).z i := by
  simp only [iqnCyclicSeq_succ, IQNState.step_z, Function.update_of_ne hi]

@[simp, grind =]
theorem iqnCyclicSeq_B_zero (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (i : Fin m) :
    (iqnCyclicSeq hm gradF ω₀ B₀ 0).B i = B₀ i := rfl

theorem iqnCyclicSeq_B_succ_ne (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) {i : Fin m}
    (hi : i ≠ cyclicIndex m hm k) :
    (iqnCyclicSeq hm gradF ω₀ B₀ (k + 1)).B i = (iqnCyclicSeq hm gradF ω₀ B₀ k).B i := by
  simp only [iqnCyclicSeq_succ, IQNState.step_B, Function.update_of_ne hi]

theorem iqnCyclicSeq_B_succ_self (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) :
    let st := iqnCyclicSeq hm gradF ω₀ B₀ k; let i_k := cyclicIndex m hm k
    let ω_next := WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g))
    let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
    (iqnCyclicSeq hm gradF ω₀ B₀ (k + 1)).B i_k =
      if s ≠ 0 then bfgsUpdate (st.B i_k) s ((gradF i_k ω_next).ofLp - st.v i_k)
      else st.B i_k := by
  classical
  simp only [iqnCyclicSeq_succ, IQNState.step_B, Function.update_self, Option.getD_none]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (of_decide_eq_true h1) h2
  · exact absurd (decide_eq_true h2) h1
  · rfl

/-- Along `Optimization.iqnCyclicSeq`, every stored gradient `v i` equals `gradF i` evaluated at
the stored memory point `z i`. -/
theorem iqnCyclicSeq_v_eq_gradF (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (k : ℕ) (i : Fin m) :
    (iqnCyclicSeq hm gradF ω₀ B₀ k).v i =
      (gradF i (WithLp.toLp 2 ((iqnCyclicSeq hm gradF ω₀ B₀ k).z i))).ofLp := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hi : i = cyclicIndex m hm k
    · subst hi; rw [iqnCyclicSeq_z_succ_self, iqnCyclicSeq_ω_succ, iqnCyclicSeq_succ,
        IQNState.step_v, Function.update_self]
    · rw [iqnCyclicSeq_z_succ_ne hm gradF ω₀ B₀ k hi, iqnCyclicSeq_succ, IQNState.step_v,
        Function.update_of_ne hi]
      exact ih

/-- Inductive preservation of all five `Optimization.IQNState` invariants along
`Optimization.iqnCyclicSeq`. -/
theorem iqnCyclicSeq_invariants (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) {B₀ : Fin m → Matrix ι ι ℝ}
    (hB₀ : ∀ i : Fin m, (B₀ i).PosDef)
    (hcurv : ∀ k : ℕ,
      let st := iqnCyclicSeq hm gradF ω₀ B₀ k; let i_k := cyclicIndex m hm k
      let ω_next := WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g))
      let s := st.BsumInv *ᵥ (st.u - st.g) - st.z i_k
      s ≠ 0 → 0 < (gradF i_k ω_next - gradF i_k (WithLp.toLp 2 (st.z i_k))).ofLp ⬝ᵥ s)
    (k : ℕ) :
    let st := iqnCyclicSeq hm gradF ω₀ B₀ k
    st.u = ∑ i : Fin m, st.B i *ᵥ st.z i ∧ st.g = ∑ i : Fin m, st.v i ∧
      (∀ i : Fin m, (st.B i).PosDef) ∧ st.BsumInv = (∑ i : Fin m, st.B i)⁻¹ ∧
      (∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) = iqnStepVector st.z st.v st.B := by
  induction k with
  | zero => exact IQNState.init_invariants ω₀.ofLp (fun i ↦ (gradF i ω₀).ofLp) hB₀
  | succ k ih =>
    rcases ih with ⟨hu, hg, hB, hinv, _⟩
    have hv := iqnCyclicSeq_v_eq_gradF hm gradF ω₀ B₀ k (cyclicIndex m hm k)
    rw [iqnCyclicSeq_succ]
    refine IQNState.step_invariants hu hg hB hinv (cyclicIndex m hm k) _ _ none fun hd ↦ ?_
    exact ⟨of_decide_eq_true hd,
      by simpa only [Option.getD_none, hv, ← WithLp.ofLp_sub] using hcurv k (of_decide_eq_true hd)⟩

/-- Memory freeze of `z i` between `t` and `nextCyclicStep m t i` (inclusive). -/
theorem iqnCyclicSeq_z_eq_of_le_le_nextCyclicStep
    (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ)
    {t s : ℕ} {i : Fin m} (hts : t ≤ s) (hs : s ≤ nextCyclicStep m t i) :
    (iqnCyclicSeq hm gradF ω₀ B₀ s).z i = (iqnCyclicSeq hm gradF ω₀ B₀ t).z i := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hts' ih =>
    have hlt := Nat.lt_of_succ_le hs
    rw [iqnCyclicSeq_z_succ_ne hm gradF ω₀ B₀ s
      (cyclicIndex_ne_of_le_lt_nextCyclicStep hm hts' hlt).symm]
    exact ih hlt.le

/-- Memory freeze of `B i` between `t` and `nextCyclicStep m t i` (inclusive). -/
theorem iqnCyclicSeq_B_eq_of_le_le_nextCyclicStep
    (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ)
    {t s : ℕ} {i : Fin m} (hts : t ≤ s) (hs : s ≤ nextCyclicStep m t i) :
    (iqnCyclicSeq hm gradF ω₀ B₀ s).B i = (iqnCyclicSeq hm gradF ω₀ B₀ t).B i := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hts' ih =>
    have hlt := Nat.lt_of_succ_le hs
    rw [iqnCyclicSeq_B_succ_ne hm gradF ω₀ B₀ s
      (cyclicIndex_ne_of_le_lt_nextCyclicStep hm hts' hlt).symm]
    exact ih hlt.le

/-- Every stored memory iterate `(iqnCyclicSeq ... t).z i` coincides with `(iqnCyclicSeq ... u).ω`
for some recent iterate index `u ≤ t` with `t < u + m`. -/
theorem iqnCyclicSeq_z_eq_ω (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) (t : ℕ) (i : Fin m) :
    ∃ u : ℕ, u ≤ t ∧ t < u + m ∧
      (iqnCyclicSeq hm gradF ω₀ B₀ t).z i = (iqnCyclicSeq hm gradF ω₀ B₀ u).ω ∧
      (t ≤ i.val → u = 0) ∧ (i.val < t → 1 ≤ u ∧ (u - 1) % m = i.val) := by
  induction t with
  | zero => exact ⟨0, le_rfl, by omega, rfl, fun _ ↦ rfl, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    by_cases hi : cyclicIndex m hm t = i
    · refine ⟨t + 1, le_rfl, by omega, by rw [← hi, iqnCyclicSeq_z_succ_self], ?_, ?_⟩
      · intro hle
        have : t % m = i.val := congrArg Fin.val hi
        have : t % m = t := Nat.mod_eq_of_lt (by omega)
        omega
      · exact fun _ ↦ ⟨Nat.succ_pos _, congrArg Fin.val hi⟩
    · obtain ⟨u, hut, htu, heq, hle0, hlt1⟩ := ih
      have hne : t ≠ i.val := fun h ↦ hi (Fin.ext (by simp [h, Nat.mod_eq_of_lt i.isLt]))
      refine ⟨u, hut.trans (Nat.le_succ _), ?_,
        (iqnCyclicSeq_z_succ_ne hm gradF ω₀ B₀ t (Ne.symm hi)).trans heq,
        fun hle ↦ hle0 (by omega), fun hlt ↦ hlt1 (by omega)⟩
      by_cases hti : t ≤ i.val
      · rw [hle0 hti, zero_add]; omega
      · obtain ⟨_, humod⟩ := hlt1 (by omega)
        by_contra hge
        apply hi; ext
        rw [cyclicIndex_val, show t = (u - 1) + m by omega, Nat.add_mod_right, humod]

/-- After step `c * m + m - 1`, every stored memory iterate `z_{t, i}` equals some `ω_u` with
`c * m ≤ u ≤ t` and `t < u + m`. -/
theorem iqnCyclicSeq_z_eq_ω_ge_cycle (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) {t c : ℕ}
    (ht : c * m + m - 1 ≤ t) (i : Fin m) :
    ∃ u : ℕ, c * m ≤ u ∧ u ≤ t ∧ t < u + m ∧
      (iqnCyclicSeq hm gradF ω₀ B₀ t).z i = (iqnCyclicSeq hm gradF ω₀ B₀ u).ω := by
  obtain ⟨u, hut, htu, heq, _, _⟩ := iqnCyclicSeq_z_eq_ω hm gradF ω₀ B₀ t i
  exact ⟨u, by omega, hut, htu, heq⟩

/-- For `t ≥ m`, the currently visited component satisfies `z_{t, i_t} = ω_{t - m + 1}`. -/
theorem iqnCyclicSeq_z_cyclicIndex_eq_ω (gradF : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ) {t : ℕ} (ht : m ≤ t) :
    (iqnCyclicSeq hm gradF ω₀ B₀ t).z (cyclicIndex m hm t) =
      (iqnCyclicSeq hm gradF ω₀ B₀ (t - m + 1)).ω := by
  obtain ⟨u, _, _, heq, _, hlt⟩ := iqnCyclicSeq_z_eq_ω hm gradF ω₀ B₀ t (cyclicIndex m hm t)
  obtain ⟨_, humod⟩ := hlt (lt_of_lt_of_le (Nat.mod_lt t hm) ht)
  set d := (u - 1) - (t - m)
  have hd_m : d < m := by omega
  have hmod : ((t - m) + d) % m = (t - m) % m := by
    rw [show t - m + d = u - 1 by omega, humod, cyclicIndex_val]
    nth_rw 1 [(Nat.sub_add_cancel ht).symm]; rw [Nat.add_mod_right]
  have hr_m : (t - m) % m < m := Nat.mod_lt _ hm
  have hmod1 : ((t - m) % m + d) % m = (t - m) % m := by
    rwa [Nat.add_mod (t - m) d m, Nat.mod_eq_of_lt hd_m] at hmod
  have hcancel : ((t - m) % m + d + (m - (t - m) % m)) % m =
      ((t - m) % m + (m - (t - m) % m)) % m := by
    rw [Nat.add_mod ((t - m) % m + d), hmod1, Nat.add_mod_mod]
  rw [show (t - m) % m + d + (m - (t - m) % m) = m + d by omega,
    show (t - m) % m + (m - (t - m) % m) = m by omega,
    Nat.mod_self, Nat.add_mod_left, Nat.mod_eq_of_lt hd_m] at hcancel
  rwa [show u = t - m + 1 by omega] at heq

end Sequence

/-- **Stationarity bridge**: if `0 < m`, each component `f i` has gradient `gradF i ω_star` at
`ω_star`, and `ω_star` is a local minimizer of `(1 / m) * ∑ i, f i`, then
`∑ i : Fin m, gradF i ω_star = 0`. -/
theorem sum_grad_eq_zero_of_isLocalMin {m : ℕ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Fin m → E → ℝ} {gradF : Fin m → E → E} {ω_star : E}
    (hgrad : ∀ i : Fin m, HasGradientAt (f i) (gradF i ω_star) ω_star)
    (hmin : IsLocalMin (fun x ↦ (1 / (m : ℝ)) * ∑ i : Fin m, f i x) ω_star) :
    ∑ i : Fin m, gradF i ω_star = 0 := by
  have hsum : HasGradientAt (fun x ↦ ∑ i : Fin m, f i x) (∑ i : Fin m, gradF i ω_star) ω_star := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    simpa only [Finset.sum_fn] using
      HasFDerivAt.sum fun i _ ↦ (hasGradientAt_iff_hasFDerivAt.mp (hgrad i))
  have hscaled : HasGradientAt (fun x ↦ (1 / (m : ℝ)) * ∑ i : Fin m, f i x)
      ((1 / (m : ℝ)) • ∑ i : Fin m, gradF i ω_star) ω_star := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hsum).const_mul (1 / (m : ℝ))
  have hzero : (1 / (m : ℝ)) • ∑ i : Fin m, gradF i ω_star = 0 :=
    (InnerProductSpace.toDual ℝ E).injective (by
      rw [map_zero, ← (hasGradientAt_iff_hasFDerivAt.mp hscaled).fderiv]; exact hmin.fderiv_eq_zero)
  exact (smul_eq_zero_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))).mp hzero

end CyclicTrajectory

/-! ### 2. Operator Norm Bounds and IQN Step Error Identity -/

section MatrixAndErrorHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `H` is positive definite and `v ⬝ᵥ (H *ᵥ v) ≤ L₁ * (v ⬝ᵥ v)` (`0 ≤ L₁`), then
`‖Matrix.toEuclideanCLM H‖ ≤ L₁`. -/
theorem norm_toEuclideanCLM_le_of_loewner {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (hup : ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L₁ * (v ⬝ᵥ v)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ ≤ L₁ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL₁ fun x ↦ ?_
  set y : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) H x
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; exact mul_nonneg hL₁ (norm_nonneg x)
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    have hcs := sq_dotProduct_mulVec_le_of_posDef hH y.ofLp x.ofLp
    rw [show y.ofLp ⬝ᵥ (H *ᵥ x.ofLp) = ‖y‖ ^ 2 by
      rw [norm_sq_eq_dotProduct_conv y, show y.ofLp = H *ᵥ x.ofLp from rfl]] at hcs
    have hy_up : y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) ≤ L₁ * ‖y‖ ^ 2 := by
      rw [norm_sq_eq_dotProduct_conv y]; exact hup y.ofLp
    have hx_up : x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) ≤ L₁ * ‖x‖ ^ 2 := by
      rw [norm_sq_eq_dotProduct_conv x]; exact hup x.ofLp
    have hx_nn : 0 ≤ x.ofLp ⬝ᵥ (H *ᵥ x.ofLp) := by
      simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg x.ofLp
    have hsq_le : ‖y‖ ^ 2 ≤ L₁ * ‖y‖ * ‖x‖ := (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
      (hcs.trans ((mul_le_mul hy_up hx_up hx_nn (mul_nonneg hL₁ (sq_nonneg ‖y‖))).trans_eq
        (by ring)))
    exact le_of_mul_le_mul_right (by linarith [sq ‖y‖] : ‖y‖ * ‖y‖ ≤ L₁ * ‖x‖ * ‖y‖) hy_pos

/-- If `A` is positive definite and `c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)` (`0 < c`), then
`‖Matrix.toEuclideanCLM A⁻¹‖ ≤ 1 / c`. -/
theorem norm_toEuclideanCLM_inv_le_of_loewner {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ 1 / c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr hc.le) fun x ↦ ?_
  set y : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; exact mul_nonneg (one_div_nonneg.mpr hc.le) (norm_nonneg x)
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    have hAy : A *ᵥ y.ofLp = x.ofLp := by
      rw [show y.ofLp = A⁻¹ *ᵥ x.ofLp from rfl, mulVec_mulVec,
        mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
    have hlo_y := hlo y.ofLp
    rw [← norm_sq_eq_dotProduct_conv y, hAy] at hlo_y
    have hyx := (le_abs_self _).trans (abs_dotProduct_le_norm_mul y x)
    have hcy : c * ‖y‖ ≤ ‖x‖ :=
      le_of_mul_le_mul_right (by linarith [sq ‖y‖] : c * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖) hy_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]; exact hcy

/-- Loewner inversion: if `H` is positive definite and `v ⬝ᵥ (H *ᵥ v) ≤ L₁ * (v ⬝ᵥ v)` (`0 < L₁`),
then `(1 / L₁) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H⁻¹ *ᵥ w)` for all `w : ι → ℝ`. -/
theorem loewner_inv_of_loewner_up {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {L₁ : ℝ} (hL₁ : 0 < L₁) (hup : ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (w : ι → ℝ) : (1 / L₁) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H⁻¹ *ᵥ w) := by
  set M := invSqrtMat H
  have hM_sym := isSymm_invSqrtMat H
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_invSqrtMat hH).det_pos.ne'
  have hMinv_sym : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hM_sym.eq]
  set u := M *ᵥ w
  have huu : u ⬝ᵥ u = w ⬝ᵥ (H⁻¹ *ᵥ w) := by
    rw [show u = M *ᵥ w from rfl, mulVec_dotProduct_mulVec_conv, hM_sym.eq, mulVec_mulVec,
      invSqrtMat_mul_self hH]
  have hww : w ⬝ᵥ w = u ⬝ᵥ (H *ᵥ u) := by
    conv_lhs => rw [show w = M⁻¹ *ᵥ u by
      rw [show u = M *ᵥ w from rfl, mulVec_mulVec, nonsing_inv_mul M hM_unit, one_mulVec]]
    rw [mulVec_dotProduct_mulVec_conv, hMinv_sym.eq, mulVec_mulVec, inv_invSqrtMat_mul_self hH]
  rw [hww, ← huu, one_div, inv_mul_le_iff₀ hL₁]; exact hup u

/-- Operator-norm square bound `‖Matrix.toEuclideanCLM (invSqrtMat H)⁻¹‖^2 ≤ L₁` when
`H.PosDef` and `H ⪯ L₁ I` (`0 ≤ L₁`). -/
theorem norm_toEuclideanCLM_inv_invSqrtMat_sq_le {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (hup : ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L₁ * (v ⬝ᵥ v)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (invSqrtMat H)⁻¹‖ ^ 2 ≤ L₁ := by
  set M := invSqrtMat H
  have hMinv_sym : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, (isSymm_invSqrtMat H).eq]
  have hbd : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ ≤ Real.sqrt L₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt hL₁, norm_sq_eq_dotProduct_conv, norm_sq_eq_dotProduct_conv,
      Matrix.ofLp_toEuclideanCLM, mulVec_dotProduct_mulVec_conv, hMinv_sym.eq, mulVec_mulVec,
      inv_invSqrtMat_mul_self hH]
    exact hup x.ofLp
  exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (Real.sq_sqrt hL₁)

/-- Weighted-Frobenius to Euclidean operator-norm bound: if `H_star.PosDef` and
`v ⬝ᵥ (H_star *ᵥ v) ≤ L₁ * (v ⬝ᵥ v)` (`0 ≤ L₁`), then
`‖Matrix.toEuclideanCLM (B - H_star)‖ ≤ L₁ * weightedFrobNorm (invSqrtMat H_star) (B - H_star)`. -/
theorem norm_toEuclideanCLM_sub_le_of_weightedFrobNorm {H_star : Matrix ι ι ℝ} (hH : H_star.PosDef)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (hup : ∀ v : ι → ℝ, v ⬝ᵥ (H_star *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (B : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B - H_star)‖ ≤
      L₁ * weightedFrobNorm (invSqrtMat H_star) (B - H_star) := by
  set M := invSqrtMat H_star
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_invSqrtMat hH).det_pos.ne'
  have hconj : B - H_star = M⁻¹ * (M * (B - H_star) * M) * M⁻¹ := by
    calc B - H_star = (M⁻¹ * M) * (B - H_star) * (M * M⁻¹) := by
          rw [nonsing_inv_mul M hM_unit, mul_nonsing_inv M hM_unit, Matrix.one_mul, Matrix.mul_one]
      _ = M⁻¹ * (M * (B - H_star) * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hconj, map_mul, map_mul]
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  set C := Matrix.toEuclideanCLM (𝕜 := ℝ) (M * (B - H_star) * M)
  have hmul : ‖A * C * A‖ ≤ ‖A‖ ^ 2 * ‖C‖ := by
    have h1 := (ContinuousLinearMap.opNorm_comp_le (A * C) A).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le A C) (norm_nonneg A))
    rwa [mul_assoc, mul_comm ‖C‖, ← mul_assoc, ← sq] at h1
  exact hmul.trans (mul_le_mul (norm_toEuclideanCLM_inv_invSqrtMat_sq_le hH hL₁ hup)
    (l2_opNorm_toEuclideanCLM_le_frobNorm _) (norm_nonneg _) hL₁)

/-- Exact Euclidean error identity for a single IQN iterate step around stationary point
`ω_star` (`∑ i, fGrad i ω_star = 0`). -/
theorem iqn_step_error_identity {m : ℕ} (hm : 0 < m)
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} (hstat : ∑ i : Fin m, fGrad i ω_star = 0)
    (st : IQNState m ι) (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i)
    (hg : st.g = ∑ i : Fin m, st.v i) (hB_pd : ∀ i : Fin m, (st.B i).PosDef)
    (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (hv : ∀ i : Fin m, st.v i = (fGrad i (WithLp.toLp 2 (st.z i))).ofLp) :
    let ω_next := WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g))
    let zE := fun i : Fin m ↦ WithLp.toLp 2 (st.z i)
    Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i : Fin m, st.B i) (ω_next - ω_star) =
      ∑ i : Fin m, Matrix.toEuclideanCLM (𝕜 := ℝ) (st.B i - fHess i ω_star) (zE i - ω_star) +
        ∑ i : Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star) (zE i - ω_star) -
          (fGrad i (zE i) - fGrad i ω_star)) := by
  intro ω_next zE
  set Bsum := ∑ i : Fin m, st.B i
  have hBsum_unit : IsUnit Bsum.det :=
    isUnit_iff_ne_zero.mpr (posDef_sum_of_posDef hm hB_pd).det_pos.ne'
  have hBsum_ω : Bsum *ᵥ ω_next.ofLp = st.u - st.g := by
    change Bsum *ᵥ (st.BsumInv *ᵥ (st.u - st.g)) = st.u - st.g
    rw [hinv, mulVec_mulVec, mul_nonsing_inv Bsum hBsum_unit, one_mulVec]
  apply WithLp.ofLp_injective 2
  rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_sub, mulVec_sub, hBsum_ω, hu, hg,
    show Bsum *ᵥ ω_star.ofLp = ∑ i : Fin m, st.B i *ᵥ ω_star.ofLp by simp only [Bsum, sum_mulVec]]
  have hstat_ofLp : ∑ i : Fin m, (fGrad i ω_star).ofLp = 0 := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_zero] using congrArg WithLp.ofLp hstat
  simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_sub]
  have hterm : ∀ i : Fin m, (st.B i - fHess i ω_star) *ᵥ (st.z i - ω_star.ofLp) +
      (fHess i ω_star *ᵥ (st.z i - ω_star.ofLp) -
        ((fGrad i (zE i)).ofLp - (fGrad i ω_star).ofLp)) =
      (st.B i *ᵥ st.z i - st.B i *ᵥ ω_star.ofLp) -
        ((fGrad i (zE i)).ofLp - (fGrad i ω_star).ofLp) := fun i ↦ by
    rw [sub_mulVec, mulVec_sub]; abel
  have hgrad_sum : ∑ i : Fin m, st.v i =
      ∑ i : Fin m, ((fGrad i (zE i)).ofLp - (fGrad i ω_star).ofLp) := by
    rw [Finset.sum_sub_distrib, hstat_ofLp, sub_zero]
    exact Finset.sum_congr rfl fun i _ ↦ hv i
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hgrad_sum]
  abel

/-- Single-step Euclidean norm bound under weighted-Frobenius matrix-error and
spectral lower-bound hypotheses at iterate `st`. -/
theorem iqn_step_error_norm_le {m : ℕ} (hm : 0 < m)
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₁ L₂ δ₀ : ℝ}
    (hμ : 0 < μ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hδ₀_lt : δ₀ < 1)
    (hstat : ∑ i : Fin m, fGrad i ω_star = 0)
    (hderiv : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ ι,
      HasFDerivAt (fGrad i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x)) x)
    (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hH_up : ∀ i : Fin m, ∀ v : ι → ℝ, v ⬝ᵥ ((fHess i ω_star) *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (hHess_lip : ∀ i : Fin m, ∀ x y : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x - fHess i y)‖ ≤ L₂ * ‖x - y‖)
    (st : IQNState m ι) (hu : st.u = ∑ i : Fin m, st.B i *ᵥ st.z i)
    (hg : st.g = ∑ i : Fin m, st.v i) (hB_pd : ∀ i : Fin m, (st.B i).PosDef)
    (hinv : st.BsumInv = (∑ i : Fin m, st.B i)⁻¹)
    (hv : ∀ i : Fin m, st.v i = (fGrad i (WithLp.toLp 2 (st.z i))).ofLp)
    (hfrob : ∀ i : Fin m, weightedFrobNorm (invSqrtMat (fHess i ω_star))
      (st.B i - fHess i ω_star) ≤ δ₀)
    (hlo_B : ∀ i : Fin m, ∀ v : ι → ℝ, (1 - δ₀) * μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (st.B i *ᵥ v))
    {Z : ℝ} (hZ : ∀ i : Fin m, ‖WithLp.toLp 2 (st.z i) - ω_star‖ ≤ Z) :
    ‖WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g)) - ω_star‖ ≤
      ((L₁ * δ₀ + L₂ * Z) / ((1 - δ₀) * μ)) * Z := by
  set ω_next := WithLp.toLp 2 (st.BsumInv *ᵥ (st.u - st.g))
  set Bsum : Matrix ι ι ℝ := ∑ i : Fin m, st.B i
  have hBsum_pd := posDef_sum_of_posDef hm hB_pd
  have hBsum_unit : IsUnit Bsum.det := isUnit_iff_ne_zero.mpr hBsum_pd.det_pos.ne'
  have hc_pos : 0 < (m : ℝ) * ((1 - δ₀) * μ) :=
    mul_pos (Nat.cast_pos.mpr hm) (mul_pos (sub_pos.mpr hδ₀_lt) hμ)
  have hBsumInv_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹‖ ≤ 1 / ((m : ℝ) * ((1 - δ₀) * μ)) :=
    norm_toEuclideanCLM_inv_le_of_loewner hBsum_pd hc_pos fun v ↦ by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hlo_B i v
      simpa [Bsum, Finset.sum_const, nsmul_eq_mul, sum_mulVec, dotProduct_sum, mul_assoc] using hs
  have hid := iqn_step_error_identity (fHess := fHess) hm hstat st hu hg hB_pd hinv hv
  dsimp only at hid
  set S1 := ∑ i : Fin m, Matrix.toEuclideanCLM (𝕜 := ℝ) (st.B i - fHess i ω_star)
      (WithLp.toLp 2 (st.z i) - ω_star)
  set S2 := ∑ i : Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star)
      (WithLp.toLp 2 (st.z i) - ω_star) -
      (fGrad i (WithLp.toLp 2 (st.z i)) - fGrad i ω_star))
  have hsolved : ω_next - ω_star = Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹ (S1 + S2) := by
    rw [← hid, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      nonsing_inv_mul Bsum hBsum_unit, map_one]; rfl
  have hs1 : ‖S1‖ ≤ (m : ℝ) * (L₁ * δ₀ * Z) := (norm_sum_le _ _).trans <| by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul
        ((norm_toEuclideanCLM_sub_le_of_weightedFrobNorm (hH_pd i) hL₁ (hH_up i) _).trans
          (mul_le_mul_of_nonneg_left (hfrob i) hL₁))
        (hZ i) (norm_nonneg _) (mul_nonneg hL₁ (le_trans (weightedFrobNorm_nonneg _ _) (hfrob i)))
  have hterm2 : ∀ i : Fin m,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star) (WithLp.toLp 2 (st.z i) - ω_star) -
        (fGrad i (WithLp.toLp 2 (st.z i)) - fGrad i ω_star)‖ ≤ L₂ * Z ^ 2 := fun i ↦ by
    have ht := norm_grad_sub_hess_mul_le (hderiv i) (hHess_lip i) ω_star
      (WithLp.toLp 2 (st.z i)) ω_star
    rw [norm_sub_rev]; simp only [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at ht
    exact ht.trans ((le_of_eq (by ring : L₂ * ‖WithLp.toLp 2 (st.z i) - ω_star‖ *
        ‖WithLp.toLp 2 (st.z i) - ω_star‖ = L₂ * ‖WithLp.toLp 2 (st.z i) - ω_star‖ ^ 2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ i) 2) hL₂))
  have hs2 : ‖S2‖ ≤ (m : ℝ) * (L₂ * Z ^ 2) := (norm_sum_le _ _).trans <| by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm2 i
  rw [hsolved]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹ (S1 + S2)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹‖ * ‖S1 + S2‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 / ((m : ℝ) * ((1 - δ₀) * μ))) * ((m : ℝ) * ((L₁ * δ₀ + L₂ * Z) * Z)) :=
        mul_le_mul hBsumInv_norm ((norm_add_le S1 S2).trans (by linarith [add_le_add hs1 hs2]))
          (norm_nonneg _) (one_div_nonneg.mpr hc_pos.le)
    _ = ((L₁ * δ₀ + L₂ * Z) / ((1 - δ₀) * μ)) * Z := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp [hm_ne]

end MatrixAndErrorHelpers

/-! ### 3. Repaired Mokhtari–Eisen–Ribeiro Lemma 3: Local R-Linear Convergence -/

section Lemma3

/-- Bundle of the five algebraic/positivity invariants of `Optimization.IQNState` at a step. -/
def iqnStateInv {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (st : IQNState m ι) : Prop :=
  st.u = ∑ i : Fin m, st.B i *ᵥ st.z i ∧ st.g = ∑ i : Fin m, st.v i ∧
  (∀ i : Fin m, (st.B i).PosDef) ∧ st.BsumInv = (∑ i : Fin m, st.B i)⁻¹ ∧
  (∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) = iqnStepVector st.z st.v st.B

/-- Definitional unfolding of `Optimization.iqnStateInv`. -/
theorem iqnStateInv_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (st : IQNState m ι) :
    iqnStateInv st ↔
      st.u = ∑ i : Fin m, st.B i *ᵥ st.z i ∧ st.g = ∑ i : Fin m, st.v i ∧
      (∀ i : Fin m, (st.B i).PosDef) ∧ st.BsumInv = (∑ i : Fin m, st.B i)⁻¹ ∧
      (∑ i : Fin m, st.B i)⁻¹ *ᵥ (st.u - st.g) = iqnStepVector st.z st.v st.B := Iff.rfl

/-- Stepwise Mokhtari Lemma 1 curvature and weighted Frobenius contraction predicate at step `t`. -/
def iqnLemma1At {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (ω_star : EuclideanSpace ℝ ι) (μ L₂ δ₀ : ℝ)
    (seq : ℕ → IQNState m ι) (t : ℕ) : Prop :=
  let i_t := cyclicIndex m hm t
  let ω_next := WithLp.toLp 2 ((seq t).BsumInv *ᵥ ((seq t).u - (seq t).g))
  let z_t := WithLp.toLp 2 ((seq t).z i_t)
  let s : EuclideanSpace ℝ ι := ω_next - z_t
  let y : EuclideanSpace ℝ ι := fGrad i_t ω_next - fGrad i_t z_t
  let H_t := fHess i_t ω_star; let B_t := (seq t).B i_t
  let θ : ℝ :=
    if B_t = H_t then 0
    else Real.sqrt (((B_t - H_t) *ᵥ s.ofLp) ⬝ᵥ (H_t⁻¹ *ᵥ ((B_t - H_t) *ᵥ s.ofLp))) /
      (weightedFrobNorm (invSqrtMat H_t) (B_t - H_t) * Real.sqrt (s.ofLp ⬝ᵥ (H_t *ᵥ s.ofLp)))
  s.ofLp ≠ 0 →
    0 < y.ofLp ⬝ᵥ s.ofLp ∧
    weightedFrobNorm (invSqrtMat H_t) (bfgsUpdate B_t s.ofLp y.ofLp - H_t) ≤
      Real.sqrt (1 - ((1 - δ₀) / 4) * θ ^ 2) * weightedFrobNorm (invSqrtMat H_t) (B_t - H_t) +
        (5 * L₂ / μ) * max ‖ω_next - ω_star‖ ‖z_t - ω_star‖

private lemma cyclic_geom_sum_le {m : ℕ} (hm : 0 < m) (i : Fin m) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, (if cyclicIndex m hm t = i then r ^ (t / m) else (0 : ℝ)) ≤
      1 / (1 - r) := by
  have hblock : ∀ C : ℕ,
      ∑ t ∈ Finset.range (C * m), (if cyclicIndex m hm t = i then r ^ (t / m) else (0 : ℝ)) =
        ∑ c ∈ Finset.range C, r ^ c := fun C ↦ by
    induction C with
    | zero => simp
    | succ C ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
      have huniq : ∑ q ∈ Finset.range m,
          (if cyclicIndex m hm (C * m + q) = i then r ^ ((C * m + q) / m) else (0 : ℝ)) =
          ∑ q ∈ Finset.range m, (if q = i.val then r ^ C else (0 : ℝ)) :=
        Finset.sum_congr rfl fun q hq ↦ by
          have hqm := Finset.mem_range.mp hq
          have hdiv : (C * m + q) / m = C := by
            rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hqm, add_zero]
          have heq : cyclicIndex m hm (C * m + q) = i ↔ q = i.val := by
            rw [Fin.ext_iff, cyclicIndex_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqm]
          simp only [heq, hdiv]
      rw [huniq, Finset.sum_ite_eq']; simp [i.isLt]
  have hle_block :
      ∑ t ∈ Finset.range n, (if cyclicIndex m hm t = i then r ^ (t / m) else (0 : ℝ)) ≤
        ∑ t ∈ Finset.range ((n / m + 1) * m),
          (if cyclicIndex m hm t = i then r ^ (t / m) else (0 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_range.mpr (by
      have hlt := Nat.lt_mul_div_succ n hm; rw [mul_comm] at hlt
      exact (Finset.mem_range.mp ht).trans hlt)) fun _ _ _ ↦ by split_ifs <;> positivity
  have hgeom : ∀ C : ℕ, (1 - r) * ∑ c ∈ Finset.range C, r ^ c = 1 - r ^ C := fun C ↦ by
    induction C with
    | zero => simp
    | succ C ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hsum_le : ∑ c ∈ Finset.range (n / m + 1), r ^ c ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm, hgeom]; linarith [pow_nonneg hr0 (n / m + 1)]
  exact hle_block.trans ((hblock (n / m + 1)).le.trans hsum_le)

private lemma iqnCyclicSeq_frob_telescope {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω₀ ω_star : EuclideanSpace ℝ ι} {B₀ : Fin m → Matrix ι ι ℝ}
    {μ L₂ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    (hstep : ∀ t < n,
      let seq := iqnCyclicSeq hm fGrad ω₀ B₀; let i_t := cyclicIndex m hm t
      let s := WithLp.toLp 2 ((seq t).BsumInv *ᵥ ((seq t).u - (seq t).g)) -
        WithLp.toLp 2 ((seq t).z i_t)
      s.ofLp ≠ 0 →
        weightedFrobNorm (invSqrtMat (fHess i_t ω_star)) ((seq (t + 1)).B i_t - fHess i_t ω_star) ≤
          weightedFrobNorm (invSqrtMat (fHess i_t ω_star)) ((seq t).B i_t - fHess i_t ω_star) +
            (5 * L₂ / μ) * (r ^ (t / m) * ‖ω₀ - ω_star‖))
    (hcoef_nn : 0 ≤ 5 * L₂ / μ) (i : Fin m) :
    weightedFrobNorm (invSqrtMat (fHess i ω_star))
        ((iqnCyclicSeq hm fGrad ω₀ B₀ n).B i - fHess i ω_star) ≤
      weightedFrobNorm (invSqrtMat (fHess i ω_star)) (B₀ i - fHess i ω_star) +
        (5 * L₂ / μ) * ‖ω₀ - ω_star‖ * (1 / (1 - r)) := by
  have hsum : ∀ k ≤ n,
      weightedFrobNorm (invSqrtMat (fHess i ω_star))
          ((iqnCyclicSeq hm fGrad ω₀ B₀ k).B i - fHess i ω_star) ≤
        weightedFrobNorm (invSqrtMat (fHess i ω_star)) (B₀ i - fHess i ω_star) +
          ∑ t ∈ Finset.range k,
            if cyclicIndex m hm t = i then (5 * L₂ / μ) * (r ^ (t / m) * ‖ω₀ - ω_star‖)
            else 0 := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have ihk := ih ((Nat.le_succ k).trans hk)
      rw [Finset.sum_range_succ]
      by_cases hi : cyclicIndex m hm k = i
      · subst hi
        by_cases hs : ((iqnCyclicSeq hm fGrad ω₀ B₀ k).BsumInv *ᵥ
            ((iqnCyclicSeq hm fGrad ω₀ B₀ k).u - (iqnCyclicSeq hm fGrad ω₀ B₀ k).g) -
            (iqnCyclicSeq hm fGrad ω₀ B₀ k).z (cyclicIndex m hm k)) ≠ 0
        · have hst := hstep k hk (by simpa only [WithLp.ofLp_sub] using hs)
          simp only [↓reduceIte]; linarith
        · push Not at hs
          have hBeq : (iqnCyclicSeq hm fGrad ω₀ B₀ (k + 1)).B (cyclicIndex m hm k) =
              (iqnCyclicSeq hm fGrad ω₀ B₀ k).B (cyclicIndex m hm k) := by
            rw [iqnCyclicSeq_B_succ_self]; split_ifs with hs'
            · exact absurd hs' (not_not.mpr hs)
            · rfl
          rw [hBeq]; simp only [↓reduceIte]
          linarith [mul_nonneg hcoef_nn (mul_nonneg (pow_nonneg hr0 (k / m))
            (norm_nonneg (ω₀ - ω_star)))]
      · rw [iqnCyclicSeq_B_succ_ne hm fGrad ω₀ B₀ k (Ne.symm hi)]; split_ifs; linarith
  have hfin := hsum n le_rfl
  have hfactor : ∑ t ∈ Finset.range n, (if cyclicIndex m hm t = i then
      (5 * L₂ / μ) * (r ^ (t / m) * ‖ω₀ - ω_star‖) else 0) = (5 * L₂ / μ) * ‖ω₀ - ω_star‖ *
      ∑ t ∈ Finset.range n, (if cyclicIndex m hm t = i then r ^ (t / m) else (0 : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
  rw [hfactor] at hfin
  linarith [mul_le_mul_of_nonneg_left (cyclic_geom_sum_le hm i hr0 hr1 n)
    (mul_nonneg hcoef_nn (norm_nonneg (ω₀ - ω_star)))]

/-- **Repaired Mokhtari–Eisen–Ribeiro Lemma 3**: local $R$-linear convergence of cyclic IQN,
uniform positive-definiteness and weighted Frobenius stability, uniform operator-norm bounds, and
stepwise curvature / Mokhtari Lemma 1 preservation for all `k ≥ 1`. -/
theorem mokhtari_lemma3 {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₁ L₂ : ℝ}
    (hμ : 0 < μ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hstat : ∑ i : Fin m, fGrad i ω_star = 0)
    (hderiv : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ ι,
      HasFDerivAt (fGrad i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x)) x)
    (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hH_lo : ∀ i : Fin m, ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((fHess i ω_star) *ᵥ v))
    (hH_up : ∀ i : Fin m, ∀ v : ι → ℝ, v ⬝ᵥ ((fHess i ω_star) *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (hHess_lip : ∀ i : Fin m, ∀ x y : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x - fHess i y)‖ ≤ L₂ * ‖x - y‖)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ∃ δ > 0, ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1,
      δ₀ ≤ μ / (4 * L₁) ∧ 2 * L₁ * δ₀ / μ ≤ 1 / 2 ∧ δ = δ₀ / 2 ∧
      ∀ (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ),
        ‖ω₀ - ω_star‖ < ε →
        (∀ i : Fin m, (B₀ i).IsSymm ∧
          weightedFrobNorm (invSqrtMat (fHess i ω_star)) (B₀ i - fHess i ω_star) < δ) →
        let seq := iqnCyclicSeq hm fGrad ω₀ B₀
        (∀ k : ℕ, 1 ≤ k →
          ‖WithLp.toLp 2 (seq k).ω - ω_star‖ ≤ r ^ ((k - 1) / m + 2) * ‖ω₀ - ω_star‖) ∧
        (∀ k : ℕ, ∀ i : Fin m,
          ((seq k).B i).PosDef ∧
          weightedFrobNorm (invSqrtMat (fHess i ω_star)) ((seq k).B i - fHess i ω_star) ≤ δ₀ ∧
          ∀ v : ι → ℝ, (1 - δ₀) * μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((seq k).B i *ᵥ v)) ∧
        (∃ C₁ C₂ : ℝ, ∀ k : ℕ, ∀ i : Fin m,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i)‖ ≤ C₁ ∧
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i)⁻¹‖ ≤ C₂) ∧
        (∀ k : ℕ,
          (seq k).u = ∑ i : Fin m, (seq k).B i *ᵥ (seq k).z i ∧
          (seq k).g = ∑ i : Fin m, (seq k).v i ∧
          (∀ i : Fin m, ((seq k).B i).PosDef) ∧
          (seq k).BsumInv = (∑ i : Fin m, (seq k).B i)⁻¹ ∧
          (∑ i : Fin m, (seq k).B i)⁻¹ *ᵥ ((seq k).u - (seq k).g) =
            iqnStepVector (seq k).z (seq k).v (seq k).B) ∧
        (∀ k : ℕ,
          let i_k := cyclicIndex m hm k
          let ω_next := WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g))
          let z_k := WithLp.toLp 2 ((seq k).z i_k)
          let s : EuclideanSpace ℝ ι := ω_next - z_k
          let y : EuclideanSpace ℝ ι := fGrad i_k ω_next - fGrad i_k z_k
          let H_k := fHess i_k ω_star; let B_k := (seq k).B i_k
          let θ : ℝ :=
            if B_k = H_k then 0
            else Real.sqrt (((B_k - H_k) *ᵥ s.ofLp) ⬝ᵥ (H_k⁻¹ *ᵥ ((B_k - H_k) *ᵥ s.ofLp))) /
              (weightedFrobNorm (invSqrtMat H_k) (B_k - H_k) *
                Real.sqrt (s.ofLp ⬝ᵥ (H_k *ᵥ s.ofLp)))
          s.ofLp ≠ 0 →
            0 < y.ofLp ⬝ᵥ s.ofLp ∧
            weightedFrobNorm (invSqrtMat H_k) (bfgsUpdate B_k s.ofLp y.ofLp - H_k) ≤
              Real.sqrt (1 - ((1 - δ₀) / 4) * θ ^ 2) *
                weightedFrobNorm (invSqrtMat H_k) (B_k - H_k) +
              (5 * L₂ / μ) * max ‖ω_next - ω_star‖ ‖z_k - ω_star‖) := by
  classical
  rcases hr with ⟨hr0, hr1⟩
  let δ₀ : ℝ := min (1 / 2 : ℝ) (r ^ 2 * μ / (4 * L₁))
  let δ : ℝ := δ₀ / 2
  let ε : ℝ := min (r ^ 2 * μ / (4 * L₂)) ((μ * (1 - r) * δ₀) / (10 * L₂))
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos (mul_pos hr2_pos hμ) (by positivity))
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_lt_one : δ₀ < 1 := lt_of_le_of_lt hδ₀_le_half (by norm_num)
  have hδ₀_le_ratio : δ₀ ≤ r ^ 2 * μ / (4 * L₁) := min_le_right _ _
  have hδ₀_le_mu : δ₀ ≤ μ / (4 * L₁) := hδ₀_le_ratio.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hμ.le hr2_lt.le) (by positivity))
  have h2L1_le : 2 * L₁ * δ₀ / μ ≤ 1 / 2 := by
    rw [div_le_iff₀ hμ]; linarith [(le_div_iff₀ (by positivity : 0 < 4 * L₁)).mp hδ₀_le_mu]
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hε_pos : 0 < ε := lt_min (div_pos (mul_pos hr2_pos hμ) (by positivity))
    (div_pos (mul_pos (mul_pos hμ (sub_pos.mpr hr1)) hδ₀_pos) (by positivity))
  have h1δ₀_ge : (1 / 2 : ℝ) ≤ 1 - δ₀ := by linarith
  have h1δ₀_pos : 0 < 1 - δ₀ := by linarith
  have h1δ₀_le : 1 - δ₀ ≤ 1 := sub_le_self 1 hδ₀_pos.le
  have hstep_fac : (L₁ * δ₀ + L₂ * ε) / ((1 - δ₀) * μ) ≤ r ^ 2 := by
    have hL1d : L₁ * δ₀ ≤ r ^ 2 * μ / 4 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * L₁)).mp hδ₀_le_ratio]
    have hL2e : L₂ * ε ≤ r ^ 2 * μ / 4 := by
      have he1 : ε ≤ r ^ 2 * μ / (4 * L₂) := min_le_left _ _
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * L₂)).mp he1]
    rw [div_le_iff₀ (mul_pos h1δ₀_pos hμ)]
    have hdenom := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1δ₀_ge hr2_pos.le) hμ.le
    linarith
  have hε_curv : ε < μ / (3 * L₂) := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_mul_of_pos_right (by linarith : 3 * r ^ 2 < 4) (mul_pos hμ hL₂)]
  have htel_bd : (5 * L₂ / μ) * ε * (1 / (1 - r)) ≤ δ := by
    have he2 : ε ≤ (μ * (1 - r) * δ₀) / (10 * L₂) := min_le_right _ _
    have hmul : L₂ * ε ≤ μ * (1 - r) * δ₀ / 10 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 10 * L₂)).mp he2]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1 : (5 * L₂ / μ) * ε * (1 / (1 - r)) = (5 * (L₂ * ε)) / (μ * (1 - r)) := by
      field_simp [hμ.ne', h1r.ne']
    have h2 : (5 * (μ * (1 - r) * δ₀ / 10)) / (μ * (1 - r)) = δ := by
      have hm1 := (mul_pos hμ h1r).ne'; dsimp only [δ]; field_simp [hm1]; ring
    rw [h1, ← h2]; exact div_le_div_of_nonneg_right (by linarith) (mul_pos hμ h1r).le
  refine ⟨ε, hε_pos, δ, hδ_pos, δ₀, ⟨hδ₀_pos, hδ₀_lt_one⟩, hδ₀_le_mu, h2L1_le, rfl, ?_⟩
  intro ω₀ B₀ hω₀ hB₀ seq
  let Inv : ℕ → Prop := fun k ↦
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      ‖WithLp.toLp 2 (seq j).ω - ω_star‖ ≤ r ^ ((j - 1) / m + 2) * ‖ω₀ - ω_star‖) ∧
    (∀ t ≤ k, iqnStateInv (seq t)) ∧
    (∀ t ≤ k, ∀ i : Fin m, ((seq t).B i).IsSymm ∧
      weightedFrobNorm (invSqrtMat (fHess i ω_star)) ((seq t).B i - fHess i ω_star) ≤ δ₀ ∧
      (∀ v : ι → ℝ, (1 - δ₀) * μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((seq t).B i *ᵥ v))) ∧
    (∀ t < k, iqnLemma1At hm fGrad fHess ω_star μ L₂ δ₀ seq t)
  have hInv : ∀ k : ℕ, Inv k := fun k ↦ by
    induction k with
    | zero =>
      have hδ_lt : δ < δ₀ := by dsimp only [δ]; linarith
      have hB₀_pd : ∀ i : Fin m, (B₀ i).PosDef := fun i ↦
        (posDef_of_weightedFrobNorm_sub_lt_one (hH_pd i) (hB₀ i).1 (hB₀ i).2.le
          (lt_trans hδ_lt hδ₀_lt_one)).1
      refine ⟨fun j hj1 hj0 ↦ by omega, fun t ht ↦ ?_, fun t ht i ↦ ?_,
        fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩
      · obtain rfl : t = 0 := Nat.le_zero.mp ht
        exact IQNState.init_invariants ω₀.ofLp (fun i ↦ (fGrad i ω₀).ofLp) hB₀_pd
      · obtain rfl : t = 0 := Nat.le_zero.mp ht
        have hf0 := (hB₀ i).2.le.trans hδ_lt.le
        have hlo := (posDef_of_weightedFrobNorm_sub_lt_one (hH_pd i) (hB₀ i).1 hf0 hδ₀_lt_one).2
        refine ⟨(hB₀ i).1, hf0, fun v ↦ ?_⟩
        dsimp only [seq]; rw [iqnCyclicSeq_B_zero]
        calc (1 - δ₀) * μ * (v ⬝ᵥ v) = (1 - δ₀) * (μ * (v ⬝ᵥ v)) := by ring
          _ ≤ (1 - δ₀) * (v ⬝ᵥ (fHess i ω_star *ᵥ v)) :=
              mul_le_mul_of_nonneg_left (hH_lo i v) h1δ₀_pos.le
          _ ≤ v ⬝ᵥ (B₀ i *ᵥ v) := hlo v
    | succ k ih =>
      rcases ih with ⟨hω_ih, hinv_ih, hB_ih, hL1_ih⟩
      have hz_bound : ∀ t ≤ k, ∀ i : Fin m,
          ‖WithLp.toLp 2 ((seq t).z i) - ω_star‖ ≤
            (if t / m = 0 then 1 else r ^ (t / m + 1)) * ‖ω₀ - ω_star‖ := fun t ht i ↦ by
        obtain ⟨u, huk, htu, heq, _, _⟩ := iqnCyclicSeq_z_eq_ω hm fGrad ω₀ B₀ t i
        have hu_le : u ≤ k := huk.trans ht
        rw [heq]
        by_cases htm : t / m = 0
        · simp only [htm, ↓reduceIte, one_mul]
          by_cases hu0 : u = 0
          · subst hu0; exact le_rfl
          · exact (hω_ih u (Nat.pos_of_ne_zero hu0) hu_le).trans
              (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le))
        · simp only [htm, ↓reduceIte]
          have htm_pos : 1 ≤ t / m := Nat.pos_of_ne_zero htm
          have h1 : (t / m) * m ≤ t := Nat.div_mul_le_self t m
          have hsub : (t / m - 1) * m + m = (t / m) * m := by
            calc (t / m - 1) * m + m = (t / m - 1 + 1) * m := by ring
              _ = (t / m) * m := by rw [Nat.sub_add_cancel htm_pos]
          have hu_ge : (t / m - 1) * m + 1 ≤ u := by omega
          have hdiv_ge : t / m - 1 ≤ (u - 1) / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
          exact (hω_ih u (by omega) hu_le).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (norm_nonneg _))
      have hz_k := hz_bound k le_rfl
      have hZk_le : (if k / m = 0 then 1 else r ^ (k / m + 1)) * ‖ω₀ - ω_star‖ ≤ ‖ω₀ - ω_star‖ := by
        split_ifs
        · rw [one_mul]
        · exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le)
      have hZk_lt := hZk_le.trans_lt hω₀
      rcases hinv_ih k le_rfl with ⟨huk, hgk, hBpd_k, hinvk, _⟩
      have hstep_k := iqn_step_error_norm_le hm hμ hL₁.le hL₂.le hδ₀_lt_one hstat hderiv hH_pd
        hH_up hHess_lip (seq k) huk hgk hBpd_k hinvk
        (fun i ↦ iqnCyclicSeq_v_eq_gradF hm fGrad ω₀ B₀ k i)
        (fun i ↦ (hB_ih k le_rfl i).2.1) (fun i ↦ (hB_ih k le_rfl i).2.2) hz_k
      have hω_k1 : ‖WithLp.toLp 2 (seq (k + 1)).ω - ω_star‖ ≤
          r ^ (((k + 1) - 1) / m + 2) * ‖ω₀ - ω_star‖ := by
        have hfac_k : (L₁ * δ₀ + L₂ * ((if k / m = 0 then 1 else r ^ (k / m + 1)) *
            ‖ω₀ - ω_star‖)) / ((1 - δ₀) * μ) ≤ r ^ 2 := le_trans (by gcongr) hstep_fac
        have hZ_nn : 0 ≤ (if k / m = 0 then 1 else r ^ (k / m + 1)) * ‖ω₀ - ω_star‖ := by
          split_ifs <;> positivity
        have h1 := hstep_k.trans (mul_le_mul_of_nonneg_right hfac_k hZ_nn)
        rw [Nat.add_sub_cancel]
        by_cases hkm0 : k / m = 0
        · simp only [hkm0, ↓reduceIte, one_mul, zero_add] at h1 ⊢; exact h1
        · simp only [hkm0, ↓reduceIte] at h1
          have hpow : r ^ 2 * r ^ (k / m + 1) ≤ r ^ (k / m + 2) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
          exact h1.trans (by linarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (ω₀ - ω_star))])
      have hω_succ : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
          ‖WithLp.toLp 2 (seq j).ω - ω_star‖ ≤ r ^ ((j - 1) / m + 2) * ‖ω₀ - ω_star‖ :=
        fun j hj1 hjk ↦ (eq_or_lt_of_le hjk).elim (fun he ↦ he ▸ hω_k1)
          fun hlt ↦ hω_ih j hj1 (Nat.lt_succ_iff.mp hlt)
      have hL1_k : iqnLemma1At hm fGrad fHess ω_star μ L₂ δ₀ seq k := fun hs_ofLp ↦ by
        set i_k := cyclicIndex m hm k
        set ω_next := WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g))
        set z_k := WithLp.toLp 2 ((seq k).z i_k)
        have hω_lt : ‖ω_next - ω_star‖ < ε := hω_k1.trans_lt
          (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le)) hω₀)
        exact weightedFrobNorm_bfgsUpdate_sub_le (hH_pd i_k) hμ (hH_lo i_k) (hBpd_k i_k)
          h1δ₀_pos h1δ₀_le
          (posDef_of_weightedFrobNorm_sub_lt_one (hH_pd i_k) (hB_ih k le_rfl i_k).1
            (hB_ih k le_rfl i_k).2.1 hδ₀_lt_one).2
          (fun h0 ↦ hs_ofLp (congrArg WithLp.ofLp h0)) hL₂
          (norm_grad_sub_hess_mul_le (hderiv i_k) (hHess_lip i_k) z_k ω_next ω_star)
          ((max_lt hω_lt ((hz_k i_k).trans_lt hZk_lt)).trans hε_curv)
      have hL1_succ : ∀ t < k + 1, iqnLemma1At hm fGrad fHess ω_star μ L₂ δ₀ seq t :=
        fun t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (hL1_ih t) fun he ↦ he ▸ hL1_k
      have hinv_k1 : iqnStateInv (seq (k + 1)) := by
        have hv_k := iqnCyclicSeq_v_eq_gradF hm fGrad ω₀ B₀ k (cyclicIndex m hm k)
        change iqnStateInv ((seq k).step (cyclicIndex m hm k) _ _ none)
        refine IQNState.step_invariants huk hgk hBpd_k hinvk (cyclicIndex m hm k) _ _ none
          fun hd ↦ ?_
        have hs := of_decide_eq_true hd
        have hs' : (WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) -
            WithLp.toLp 2 ((seq k).z (cyclicIndex m hm k))).ofLp ≠ 0 := by
          simpa only [WithLp.ofLp_sub] using hs
        have hpos := (hL1_k hs').1
        change (fGrad (cyclicIndex m hm k) _ - fGrad (cyclicIndex m hm k) _).ofLp ⬝ᵥ _ > 0 at hpos
        rw [WithLp.ofLp_sub] at hpos; dsimp only [seq] at hv_k; rw [← hv_k] at hpos
        exact ⟨hs, by simpa only [Option.getD_none, WithLp.ofLp_sub] using hpos⟩
      have hB_symm_k1 : ∀ i : Fin m, ((seq (k + 1)).B i).IsSymm := fun i ↦ by
        by_cases hi : i = cyclicIndex m hm k
        · subst hi; rw [iqnCyclicSeq_B_succ_self]; split_ifs
          · exact isSymm_bfgsUpdate (hB_ih k le_rfl (cyclicIndex m hm k)).1 _ _
          · exact (hB_ih k le_rfl (cyclicIndex m hm k)).1
        · rw [iqnCyclicSeq_B_succ_ne hm fGrad ω₀ B₀ k hi]; exact (hB_ih k le_rfl i).1
      have hstep_tel : ∀ t < k + 1,
          let i_t := cyclicIndex m hm t
          let s := WithLp.toLp 2 ((seq t).BsumInv *ᵥ ((seq t).u - (seq t).g)) -
            WithLp.toLp 2 ((seq t).z i_t)
          s.ofLp ≠ 0 →
            weightedFrobNorm (invSqrtMat (fHess i_t ω_star))
                ((seq (t + 1)).B i_t - fHess i_t ω_star) ≤
              weightedFrobNorm (invSqrtMat (fHess i_t ω_star))
                ((seq t).B i_t - fHess i_t ω_star) +
                (5 * L₂ / μ) * (r ^ (t / m) * ‖ω₀ - ω_star‖) := by
        intro t ht i_t s hs
        set ω_next := WithLp.toLp 2 ((seq t).BsumInv *ᵥ ((seq t).u - (seq t).g))
        set z_t := WithLp.toLp 2 ((seq t).z i_t)
        have htl1 := (hL1_succ t ht hs).2
        have hBeq : (seq (t + 1)).B i_t =
            bfgsUpdate ((seq t).B i_t) s.ofLp ((fGrad i_t ω_next - fGrad i_t z_t).ofLp) := by
          dsimp only [seq, i_t, ω_next, z_t, s]; rw [iqnCyclicSeq_B_succ_self]
          have hs0 : (iqnCyclicSeq hm fGrad ω₀ B₀ t).BsumInv *ᵥ
              ((iqnCyclicSeq hm fGrad ω₀ B₀ t).u - (iqnCyclicSeq hm fGrad ω₀ B₀ t).g) -
              (iqnCyclicSeq hm fGrad ω₀ B₀ t).z (cyclicIndex m hm t) ≠ 0 := by
            simpa only [s, ω_next, z_t, WithLp.ofLp_sub] using hs
          split_ifs; rw [iqnCyclicSeq_v_eq_gradF, WithLp.ofLp_sub]; rfl
        have hsqrt_one : ∀ x : ℝ, Real.sqrt (1 - ((1 - δ₀) / 4) * x ^ 2) *
            weightedFrobNorm (invSqrtMat (fHess i_t ω_star)) ((seq t).B i_t - fHess i_t ω_star) ≤
            weightedFrobNorm (invSqrtMat (fHess i_t ω_star)) ((seq t).B i_t - fHess i_t ω_star) :=
          fun x ↦ by
            have hx := mul_nonneg (div_nonneg h1δ₀_pos.le (by norm_num : (0 : ℝ) ≤ 4))
              (sq_nonneg x)
            exact mul_le_of_le_one_left (weightedFrobNorm_nonneg _ _)
              (Real.sqrt_le_one.mpr (by linarith))
        have h1 : weightedFrobNorm (invSqrtMat (fHess i_t ω_star))
              ((seq (t + 1)).B i_t - fHess i_t ω_star) ≤
            weightedFrobNorm (invSqrtMat (fHess i_t ω_star)) ((seq t).B i_t - fHess i_t ω_star) +
              (5 * L₂ / μ) * max ‖ω_next - ω_star‖ ‖z_t - ω_star‖ := by
          rw [hBeq]; dsimp only [i_t, ω_next, z_t] at htl1 ⊢
          exact htl1.trans (by rw [add_le_add_iff_right]; exact hsqrt_one _)
        have hω_t1 : ‖ω_next - ω_star‖ ≤ r ^ (t / m) * ‖ω₀ - ω_star‖ := by
          change ‖WithLp.toLp 2 (seq (t + 1)).ω - ω_star‖ ≤ _
          refine (hω_succ (t + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt ht)).trans ?_
          rw [Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_add_right (t / m) 2)) (norm_nonneg _)
        have hz_t_le : ‖z_t - ω_star‖ ≤ r ^ (t / m) * ‖ω₀ - ω_star‖ := by
          refine (hz_bound t (Nat.lt_succ_iff.mp ht) i_t).trans ?_
          by_cases htm : t / m = 0
          · simp only [htm, ↓reduceIte, pow_zero]; rfl
          · simp only [htm, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_add_right (t / m) 1)) (norm_nonneg _)
        have hmul2 := mul_le_mul_of_nonneg_left (max_le hω_t1 hz_t_le)
          (by positivity : 0 ≤ 5 * L₂ / μ)
        linarith
      have hfrob_k1 : ∀ i : Fin m,
          weightedFrobNorm (invSqrtMat (fHess i ω_star)) ((seq (k + 1)).B i - fHess i ω_star) ≤
            δ₀ := fun i ↦ by
        have htel := iqnCyclicSeq_frob_telescope hm hr0.le hr1 (k + 1) hstep_tel (by positivity) i
        have hω_tel : 5 * L₂ / μ * ‖ω₀ - ω_star‖ * (1 / (1 - r)) ≤
            5 * L₂ / μ * ε * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω₀.le (by positivity))
            (one_div_nonneg.mpr (sub_pos.mpr hr1).le)
        have h2d : δ + δ = δ₀ := by dsimp only [δ]; ring
        linarith [(hB₀ i).2.le]
      refine ⟨hω_succ, fun t ht ↦ (eq_or_lt_of_le ht).elim (fun he ↦ he ▸ hinv_k1)
        fun hlt ↦ hinv_ih t (Nat.lt_succ_iff.mp hlt), fun t ht i ↦ ?_, hL1_succ⟩
      rcases eq_or_lt_of_le ht with rfl | hlt
      · have hlo := (posDef_of_weightedFrobNorm_sub_lt_one (hH_pd i) (hB_symm_k1 i)
          (hfrob_k1 i) hδ₀_lt_one).2
        refine ⟨hB_symm_k1 i, hfrob_k1 i, fun v ↦ ?_⟩
        calc (1 - δ₀) * μ * (v ⬝ᵥ v) = (1 - δ₀) * (μ * (v ⬝ᵥ v)) := by ring
          _ ≤ (1 - δ₀) * (v ⬝ᵥ (fHess i ω_star *ᵥ v)) :=
              mul_le_mul_of_nonneg_left (hH_lo i v) h1δ₀_pos.le
          _ ≤ v ⬝ᵥ ((seq (k + 1)).B i *ᵥ v) := by linarith [hlo v]
      · exact hB_ih t (Nat.lt_succ_iff.mp hlt) i
  have hC : ∃ C₁ C₂ : ℝ, ∀ k : ℕ, ∀ i : Fin m,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i)‖ ≤ C₁ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i)⁻¹‖ ≤ C₂ := by
    refine ⟨L₁ * (1 + δ₀), 1 / ((1 - δ₀) * μ), fun k i ↦ ⟨?_, ?_⟩⟩
    · have h1 := norm_toEuclideanCLM_le_of_loewner (hH_pd i) hL₁.le (hH_up i)
      have h2 := (norm_toEuclideanCLM_sub_le_of_weightedFrobNorm (hH_pd i) hL₁.le (hH_up i)
        ((seq k).B i)).trans (mul_le_mul_of_nonneg_left ((hInv k).2.2.1 k le_rfl i).2.1 hL₁.le)
      rw [show (seq k).B i = fHess i ω_star + ((seq k).B i - fHess i ω_star) by abel, map_add]
      exact (norm_add_le _ _).trans (by linarith)
    · exact norm_toEuclideanCLM_inv_le_of_loewner ((hInv k).2.1 k le_rfl |>.2.2.1 i)
        (mul_pos h1δ₀_pos hμ) ((hInv k).2.2.1 k le_rfl i).2.2
  exact ⟨fun k hk ↦ (hInv k).1 k hk le_rfl,
    fun k i ↦ ⟨((hInv k).2.1 k le_rfl).2.2.1 i, ((hInv k).2.2.1 k le_rfl i).2.1,
      ((hInv k).2.2.1 k le_rfl i).2.2⟩,
    hC, fun k ↦ (hInv k).2.1 k le_rfl, fun k ↦ (hInv (k + 1)).2.2.2 k (Nat.lt_succ_self k)⟩

end Lemma3

end Optimization
