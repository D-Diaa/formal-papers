module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Convergence of Mixed Cyclic Block-Coordinate Descent

Abstract global linear convergence theory for mixed cyclic block-coordinate descent combining
exact block minimization steps ($\mathcal{E}$) and gradient steps ($\mathcal{G}$) on a finite
product of real Hilbert spaces $\mathcal{H} = \prod_{k \in \mathrm{Fin}\,N} \mathcal{H}_k$
(`PiLp 2 H`) restricted to a closed convex subset $K \subseteq \mathcal{H}$, under a
Polyak–Łojasiewicz (PŁ) condition on $K$ and blockwise strong convexity on the exact blocks
(Beck–Tetruashvili, 2013; Xu–Yin, 2013; Razaviyayn–Hong–Luo, 2013;
Carlier–Dupuy–Galichon–Sun, 2023; Gallouët–Natale–Todeschi, 2025).

## Main declarations

- **Assumptions, iterates, and convergence parameters**:
  `Optimization.CyclicBlockDescentAssumptions`, `Optimization.CyclicBlockDescentIterates`,
  `Optimization.cyclicBlockDescentAlpha`, `Optimization.cyclicBlockDescentAlpha_def`,
  `Optimization.cyclicBlockDescentConst`, `Optimization.cyclicBlockDescentConst_def`,
  `Optimization.cyclicBlockDescentRate`, `Optimization.cyclicBlockDescentRate_def`.
- **Basic parameter and feasibility properties**:
  `Optimization.cyclicBlockDescentAlpha_pos`, `Optimization.cyclicBlockDescentAlpha_le_left`,
  `Optimization.cyclicBlockDescentAlpha_le_right`, `Optimization.cyclicBlockDescentConst_nonneg`,
  `Optimization.cyclicBlockDescentConst_pos`, `Optimization.cyclicBlockDescentRate_pos`,
  `Optimization.cyclicBlockDescentRate_lt_one`, `Optimization.cyclicBlockDescentRate_nonneg`,
  `Optimization.cyclicBlockDescentRate_le_one`,
  `Optimization.CyclicBlockDescentIterates.mem_K_all`,
  `Optimization.CyclicBlockDescentIterates.energy_nonneg`.
- **Cycle increment decomposition and one-step sufficient decrease**:
  `Optimization.CyclicBlockDescentIterates.norm_sq_cycle_diff_eq`,
  `Optimization.CyclicBlockDescentIterates.norm_cycle_diff_tail_le`,
  `Optimization.CyclicBlockDescentIterates.sufficient_decrease`.
- **Post-cycle gradient norm bound**:
  `Optimization.CyclicBlockDescentIterates.grad_norm_sq_le`.
- **Linear convergence theorems**:
  `Optimization.cyclicBlockDescent_objective_linear_convergence`,
  `Optimization.cyclicBlockDescent_objective_geom_bound`,
  `Optimization.cyclicBlockDescent_iterate_linear_convergence`.
- **Non-vacuity witnesses**:
  `Optimization.exists_cyclicBlockDescent_mixed_witness`,
  `Optimization.exists_cyclicBlockDescent_exact_witness`.
-/

public section

namespace Optimization

open scoped RealInnerProductSpace

section Definitions

universe u

/-- Structural assumptions `(A1)`–`(A5)` for mixed cyclic block-coordinate descent on a closed
convex subset `K` of a finite `L²`-product of real Hilbert spaces `PiLp 2 H`:
- `(A1)` `F '' K` is bounded below (`bddBelow`),
- `(A2)` `grad` is `L`-Lipschitz on `K` (`grad_lip`),
- `(A3)` `F` satisfies the first-order convexity inequality at `ξ ∈ K` and `ξ' ∈ dom`
  (`subgrad_ineq`),
- `(A4)` `F` satisfies the Polyak–Łojasiewicz inequality on `K` with constant `σ > 0` (`pl_ineq`),
- `(A5)` `F` is `m`-strongly convex along every exact-minimization block `k ∈ exactBlocks`
  within `K` (`block_strong_convex`). -/
structure CyclicBlockDescentAssumptions {N : ℕ} (H : Fin N → Type u)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)] where
  /-- Feasible domain `K ⊆ ∏ k, H k`. -/
  K : Set (PiLp 2 H)
  /-- `K` is closed in the product Hilbert topology. -/
  hK_closed : IsClosed K
  /-- `K` is convex over `ℝ`. -/
  hK_conv : Convex ℝ K
  /-- `K` is nonempty. -/
  hK_nonempty : K.Nonempty
  /-- Effective domain `dom ⊆ ∏ k, H k` on which `F` is finite (defaulting to `Set.univ`). -/
  dom : Set (PiLp 2 H) := Set.univ
  /-- The feasible subset `K` lies in the effective domain `dom`. -/
  hK_dom : K ⊆ dom
  /-- Real-valued objective function on `PiLp 2 H`. -/
  F : PiLp 2 H → ℝ
  /-- Subgradient / gradient map `∇F : PiLp 2 H → PiLp 2 H`. -/
  grad : PiLp 2 H → PiLp 2 H
  /-- Indices of blocks updated by exact coordinate minimization. -/
  exactBlocks : Set (Fin N)
  /-- Global Lipschitz constant of `grad` on `K`. -/
  L : ℝ
  /-- Blockwise strong convexity modulus on `exactBlocks`. -/
  m : ℝ
  /-- Polyak–Łojasiewicz constant on `K`. -/
  σ : ℝ
  /-- Nonnegativity of `L`. -/
  hL : 0 ≤ L
  /-- Strict positivity of `m`. -/
  hm : 0 < m
  /-- Strict positivity of `σ`. -/
  hσ : 0 < σ
  /-- `(A1)` The image `F '' K` is bounded below. -/
  bddBelow : BddBelow (F '' K)
  /-- `(A2)` `grad` is `L`-Lipschitz on `K`. -/
  grad_lip : ∀ ξ ∈ K, ∀ ξ' ∈ K, ‖grad ξ' - grad ξ‖ ≤ L * ‖ξ' - ξ‖
  /-- `(A3)` Supporting-hyperplane lower bound for every `ξ ∈ K` and `ξ' ∈ dom`. -/
  subgrad_ineq : ∀ ξ ∈ K, ∀ ξ' ∈ dom, F ξ' ≥ F ξ + inner ℝ (grad ξ) (ξ' - ξ)
  /-- `(A4)` Polyak–Łojasiewicz inequality on `K`. -/
  pl_ineq : ∀ ξ ∈ K, F ξ - sInf (F '' K) ≤ (1 / (2 * σ)) * ‖grad ξ‖ ^ 2
  /-- `(A5)` Blockwise `m`-strong convexity on `K` for every `k ∈ exactBlocks`. -/
  block_strong_convex : ∀ k ∈ exactBlocks, ∀ ξ ∈ K, ∀ ξ' ∈ K,
    (∀ j ≠ k, ξ' j = ξ j) →
    F ξ' ≥ F ξ + inner ℝ (grad ξ) (ξ' - ξ) + (m / 2) * ‖ξ' - ξ‖ ^ 2

/-- Partial iterates `(I1)`–`(I3)` of a mixed cyclic block-coordinate descent scheme on `PiLp 2 H`,
where `step n j` represents the partial iterate after updating the first `j` blocks in cycle `n`,
partitioned into exact blocks `A.exactBlocks` and gradient blocks `gradBlocks` with step size
`τ > 0`. -/
structure CyclicBlockDescentIterates {N : ℕ} {H : Fin N → Type u}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    (A : CyclicBlockDescentAssumptions H) where
  /-- Partial iterates `ξ^{n + j/N}` for cycle `n : ℕ` and stage `j : Fin (N + 1)`. -/
  step : ℕ → Fin (N + 1) → PiLp 2 H
  /-- Gradient step size `τ > 0`. -/
  τ : ℝ
  /-- Strict positivity of `τ`. -/
  hτ : 0 < τ
  /-- Indices of blocks updated by gradient steps. -/
  gradBlocks : Set (Fin N)
  /-- `A.exactBlocks` and `gradBlocks` cover `Fin N`. -/
  h_part : A.exactBlocks ∪ gradBlocks = Set.univ
  /-- `A.exactBlocks` and `gradBlocks` are disjoint. -/
  h_disj : Disjoint A.exactBlocks gradBlocks
  /-- Cycle continuity: start of cycle `n + 1` equals end of cycle `n`. -/
  step_zero : ∀ n, step (n + 1) 0 = step n (Fin.last N)
  /-- `(I1)` Every pre-update partial iterate lies in `A.K`. -/
  mem_K : ∀ n, ∀ k : Fin N, step n k.castSucc ∈ A.K
  /-- `(I2)` Support condition: step `k` modifies only block `k`. -/
  step_diff_block : ∀ n, ∀ k : Fin N, ∀ j ≠ k, step n k.succ j = step n k.castSucc j
  /-- `(I2)` Gradient update rule on `gradBlocks`. -/
  grad_step_eq : ∀ n, ∀ k ∈ gradBlocks,
    step n k.succ k = step n k.castSucc k - τ • (A.grad (step n k.castSucc) k)
  /-- `(I2)` First-order optimality condition on `A.exactBlocks`. -/
  exact_step_eq : ∀ n, ∀ k ∈ A.exactBlocks, A.grad (step n k.succ) k = 0
  /-- `(I3)` Segmentwise `τ⁻¹`-Lipschitz condition along gradient-block updates. -/
  seg_lip : ∀ n, ∀ k ∈ gradBlocks, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    let ξs := (1 - s) • step n k.castSucc + s • step n k.succ
    ‖A.grad ξs k - A.grad (step n k.castSucc) k‖ ≤ τ⁻¹ * ‖ξs - step n k.castSucc‖

/-- Effective curvature parameter `α = min m τ⁻¹` governing one-cycle sufficient decrease. -/
@[expose]
noncomputable def cyclicBlockDescentAlpha (m τ : ℝ) : ℝ :=
  min m τ⁻¹

/-- Definitional unfolding of `Optimization.cyclicBlockDescentAlpha`. -/
theorem cyclicBlockDescentAlpha_def (m τ : ℝ) :
    cyclicBlockDescentAlpha m τ = min m τ⁻¹ :=
  rfl

/-- Gradient-growth constant `C = (τ⁻¹ + L * √N) ^ 2` bounding post-cycle gradient norm squared. -/
@[expose]
noncomputable def cyclicBlockDescentConst (N : ℕ) (L τ : ℝ) : ℝ :=
  (τ⁻¹ + L * Real.sqrt N) ^ 2

/-- Definitional unfolding of `Optimization.cyclicBlockDescentConst`. -/
theorem cyclicBlockDescentConst_def (N : ℕ) (L τ : ℝ) :
    cyclicBlockDescentConst N L τ = (τ⁻¹ + L * Real.sqrt N) ^ 2 :=
  rfl

/-- One-cycle linear contraction factor `q = C / (C + σ * α)` in `(0, 1)`. -/
@[expose]
noncomputable def cyclicBlockDescentRate (N : ℕ) (L m σ τ : ℝ) : ℝ :=
  cyclicBlockDescentConst N L τ /
    (cyclicBlockDescentConst N L τ + σ * cyclicBlockDescentAlpha m τ)

/-- Definitional unfolding of `Optimization.cyclicBlockDescentRate`. -/
theorem cyclicBlockDescentRate_def (N : ℕ) (L m σ τ : ℝ) :
    cyclicBlockDescentRate N L m σ τ =
      cyclicBlockDescentConst N L τ /
        (cyclicBlockDescentConst N L τ + σ * cyclicBlockDescentAlpha m τ) :=
  rfl

end Definitions

section ParameterProperties

/-- Strict positivity of `cyclicBlockDescentAlpha m τ` when `0 < m` and `0 < τ`. -/
theorem cyclicBlockDescentAlpha_pos {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    0 < cyclicBlockDescentAlpha m τ := by
  rw [cyclicBlockDescentAlpha_def]
  exact lt_min hm (inv_pos.mpr hτ)

/-- `cyclicBlockDescentAlpha m τ ≤ m`. -/
theorem cyclicBlockDescentAlpha_le_left (m τ : ℝ) :
    cyclicBlockDescentAlpha m τ ≤ m := by
  rw [cyclicBlockDescentAlpha_def]
  exact min_le_left m τ⁻¹

/-- `cyclicBlockDescentAlpha m τ ≤ τ⁻¹`. -/
theorem cyclicBlockDescentAlpha_le_right (m τ : ℝ) :
    cyclicBlockDescentAlpha m τ ≤ τ⁻¹ := by
  rw [cyclicBlockDescentAlpha_def]
  exact min_le_right m τ⁻¹

/-- Nonnegativity of `cyclicBlockDescentConst N L τ`. -/
theorem cyclicBlockDescentConst_nonneg (N : ℕ) (L τ : ℝ) :
    0 ≤ cyclicBlockDescentConst N L τ := by
  rw [cyclicBlockDescentConst_def]
  exact sq_nonneg _

/-- Strict positivity of `cyclicBlockDescentConst N L τ` for `0 ≤ L` and `0 < τ`. -/
theorem cyclicBlockDescentConst_pos (N : ℕ) {L τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) :
    0 < cyclicBlockDescentConst N L τ := by
  rw [cyclicBlockDescentConst_def]
  have h1 : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h2 : 0 ≤ L * Real.sqrt N := mul_nonneg hL (Real.sqrt_nonneg _)
  exact sq_pos_of_pos (by linarith)

/-- Strict positivity of `cyclicBlockDescentRate N L m σ τ` for `0 ≤ L`, `0 < m`, `0 < σ`,
`0 < τ`. -/
theorem cyclicBlockDescentRate_pos (N : ℕ) {L m σ τ : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < cyclicBlockDescentRate N L m σ τ := by
  rw [cyclicBlockDescentRate_def]
  have hC : 0 < cyclicBlockDescentConst N L τ := cyclicBlockDescentConst_pos N hL hτ
  have hα : 0 < cyclicBlockDescentAlpha m τ := cyclicBlockDescentAlpha_pos hm hτ
  exact div_pos hC (by positivity)

/-- `cyclicBlockDescentRate N L m σ τ < 1` for `0 ≤ L`, `0 < m`, `0 < σ`, `0 < τ`. -/
theorem cyclicBlockDescentRate_lt_one (N : ℕ) {L m σ τ : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ) :
    cyclicBlockDescentRate N L m σ τ < 1 := by
  rw [cyclicBlockDescentRate_def]
  have hC : 0 < cyclicBlockDescentConst N L τ := cyclicBlockDescentConst_pos N hL hτ
  have hα : 0 < cyclicBlockDescentAlpha m τ := cyclicBlockDescentAlpha_pos hm hτ
  rw [div_lt_one (by positivity)]
  linarith [mul_pos hσ hα]

/-- Nonnegativity of `cyclicBlockDescentRate N L m σ τ`. -/
theorem cyclicBlockDescentRate_nonneg (N : ℕ) {L m σ τ : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 ≤ cyclicBlockDescentRate N L m σ τ :=
  (cyclicBlockDescentRate_pos N hL hm hσ hτ).le

/-- `cyclicBlockDescentRate N L m σ τ ≤ 1`. -/
theorem cyclicBlockDescentRate_le_one (N : ℕ) {L m σ τ : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ) :
    cyclicBlockDescentRate N L m σ τ ≤ 1 :=
  (cyclicBlockDescentRate_lt_one N hL hm hσ hτ).le

end ParameterProperties

section ConvergenceTheory

universe u

variable {N : ℕ} {H : Fin N → Type u}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  {A : CyclicBlockDescentAssumptions H} (iter : CyclicBlockDescentIterates A)

/-- For `[NeZero N]`, every partial iterate `iter.step n j` (`j : Fin (N + 1)`) lies in `A.K`. -/
theorem CyclicBlockDescentIterates.mem_K_all [NeZero N] (n : ℕ) (j : Fin (N + 1)) :
    iter.step n j ∈ A.K := by
  refine Fin.lastCases ?_ (fun k ↦ iter.mem_K n k) j
  have h0 : (0 : Fin N).castSucc = (0 : Fin (N + 1)) := by
    ext
    rfl
  rw [← iter.step_zero n, ← h0]
  exact iter.mem_K (n + 1) 0

/-- Nonnegativity of the objective optimality gap `A.F (iter.step n 0) - sInf (A.F '' A.K)`. -/
theorem CyclicBlockDescentIterates.energy_nonneg [NeZero N] (n : ℕ) :
    0 ≤ A.F (iter.step n 0) - sInf (A.F '' A.K) := by
  have hmem : A.F (iter.step n 0) ∈ A.F '' A.K :=
    Set.mem_image_of_mem A.F (iter.mem_K_all n 0)
  linarith [csInf_le A.bddBelow hmem]

/-- Coordinate invariance after block `k` has been updated within cycle `n`. -/
private lemma step_coord_eq_of_gt (n : ℕ) (k : Fin N) :
    ∀ d : ℕ, ∀ (hd : k.val + 1 + d ≤ N),
      iter.step n ⟨k.val + 1 + d, Nat.lt_succ_of_le hd⟩ k = iter.step n k.succ k
  | 0, _ => rfl
  | d + 1, hd => by
    have hd' : k.val + 1 + d ≤ N := Nat.le_of_succ_le hd
    let idx : Fin N := ⟨k.val + 1 + d, Nat.lt_of_succ_le hd⟩
    have hne : k ≠ idx := by
      intro heq
      have hval : k.val = k.val + 1 + d := congrArg Fin.val heq
      omega
    have hsucc : (⟨k.val + 1 + (d + 1), Nat.lt_succ_of_le hd⟩ : Fin (N + 1)) = idx.succ := by
      ext
      simp [idx, Nat.add_assoc]
    have hcast : (⟨k.val + 1 + d, Nat.lt_succ_of_le hd'⟩ : Fin (N + 1)) = idx.castSucc := by
      ext
      simp [idx]
    rw [hsucc, iter.step_diff_block n idx k hne, ← hcast]
    exact step_coord_eq_of_gt n k d hd'

/-- Coordinate invariance before block `k` is updated within cycle `n`. -/
private lemma step_coord_eq_of_le (n : ℕ) (k : Fin N) :
    ∀ r : ℕ, ∀ (hr : r ≤ k.val),
      iter.step n ⟨r, Nat.lt_succ_of_le (hr.trans (Nat.le_of_lt k.isLt))⟩ k = iter.step n 0 k
  | 0, _ => rfl
  | r + 1, hr => by
    have hr' : r ≤ k.val := Nat.le_of_succ_le hr
    let idx : Fin N := ⟨r, Nat.lt_of_le_of_lt hr' k.isLt⟩
    have hne : k ≠ idx := by
      intro heq
      have hval : k.val = r := congrArg Fin.val heq
      omega
    have hsucc :
        (⟨r + 1, Nat.lt_succ_of_le (hr.trans (Nat.le_of_lt k.isLt))⟩ : Fin (N + 1)) =
          idx.succ := by
      ext
      simp [idx]
    have hcast :
        (⟨r, Nat.lt_succ_of_le (hr'.trans (Nat.le_of_lt k.isLt))⟩ : Fin (N + 1)) =
          idx.castSucc := by
      ext
      simp [idx]
    rw [hsucc, iter.step_diff_block n idx k hne, ← hcast]
    exact step_coord_eq_of_le n k r hr'

/-- At the end of cycle `n`, block `k` of `iter.step n (Fin.last N)` equals
`iter.step n k.succ k`. -/
private lemma step_last_coord (n : ℕ) (k : Fin N) :
    iter.step n (Fin.last N) k = iter.step n k.succ k := by
  have hN : k.val + 1 + (N - (k.val + 1)) = N := Nat.add_sub_of_le k.isLt
  have hlast : (Fin.last N : Fin (N + 1)) =
      ⟨k.val + 1 + (N - (k.val + 1)), Nat.lt_succ_of_le (le_of_eq hN)⟩ := by
    ext
    simp [hN]
  rw [hlast]
  exact step_coord_eq_of_gt iter n k (N - (k.val + 1)) (le_of_eq hN)

/-- At the start of cycle `n`, block `k` of `iter.step n 0` equals `iter.step n k.castSucc k`. -/
private lemma step_zero_coord (n : ℕ) (k : Fin N) :
    iter.step n 0 k = iter.step n k.castSucc k := by
  have hcast : k.castSucc = ⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ := by
    ext
    rfl
  rw [hcast]
  exact (step_coord_eq_of_le iter n k k.val le_rfl).symm

/-- Each single-block step `iter.step n k.succ - iter.step n k.castSucc` has squared norm equal to
`‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2`. -/
private lemma norm_sq_block_step (n : ℕ) (k : Fin N) :
    ‖iter.step n k.succ - iter.step n k.castSucc‖ ^ 2 =
      ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun hk ↦ False.elim (hk (Finset.mem_univ k)))
  simp [PiLp.sub_apply, iter.step_diff_block n k j hj]

/-- Squared cycle step decomposition:
`‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2` equals the sum of squared coordinate increments. -/
theorem CyclicBlockDescentIterates.norm_sq_cycle_diff_eq (n : ℕ) :
    ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 =
      ∑ k : Fin N, ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 := by
  rw [iter.step_zero n, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.sub_apply, step_last_coord iter n k, step_zero_coord iter n k]

/-- Partial-cycle tail norm bound: for every stage `j : Fin (N + 1)`,
`‖iter.step (n + 1) 0 - iter.step n j‖ ≤ ‖iter.step (n + 1) 0 - iter.step n 0‖`. -/
theorem CyclicBlockDescentIterates.norm_cycle_diff_tail_le (n : ℕ) (j : Fin (N + 1)) :
    ‖iter.step (n + 1) 0 - iter.step n j‖ ≤ ‖iter.step (n + 1) 0 - iter.step n 0‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), iter.step_zero n,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply, step_last_coord iter n k]
  by_cases hjk : j.val ≤ k.val
  · have hj_eq : iter.step n j k = iter.step n 0 k := by
      have hj_mk : j = ⟨j.val, j.isLt⟩ := by
        ext
        rfl
      rw [hj_mk]
      exact step_coord_eq_of_le iter n k j.val hjk
    rw [hj_eq]
  · have hkj : k.val + 1 ≤ j.val := Nat.lt_of_not_ge hjk
    have hj_eq : iter.step n j k = iter.step n k.succ k := by
      let d := j.val - (k.val + 1)
      have hd : k.val + 1 + d ≤ N := by
        have : k.val + 1 + d = j.val := Nat.add_sub_of_le hkj
        omega
      have hj_mk : j = ⟨k.val + 1 + d, Nat.lt_succ_of_le hd⟩ := by
        ext
        simp [d, Nat.add_sub_of_le hkj]
      rw [hj_mk]
      exact step_coord_eq_of_gt iter n k d hd
    rw [hj_eq, sub_self, norm_zero, sq (0 : ℝ), mul_zero]
    exact sq_nonneg ‖iter.step n k.succ k - iter.step n 0 k‖

/-- One-dimensional fundamental theorem of calculus for a convex function with continuous
supporting-hyperplane derivative on `[0, 1]`. -/
private lemma convex_segment_sub_eq_integral
    {g γ : ℝ → ℝ}
    (hconv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g t ≥ g s + (t - s) * γ s)
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1)) :
    g 1 - g 0 = ∫ s in (0 : ℝ)..1, γ s := by
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (γ s) (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    rw [hasDerivWithinAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff,
      tendsto_zero_iff_norm_tendsto_zero]
    have htend : Filter.Tendsto (fun t ↦ |γ t - γ s|)
        (nhdsWithin s (Set.Icc (0 : ℝ) 1 \ {s})) (nhds 0) := by
      have hc : Filter.Tendsto γ (nhdsWithin s (Set.Icc (0 : ℝ) 1 \ {s})) (nhds (γ s)) :=
        (hγ_cont s hs).mono_left (nhdsWithin_mono s Set.sdiff_subset)
      have hc_sub : Filter.Tendsto (fun t ↦ γ t - γ s)
          (nhdsWithin s (Set.Icc (0 : ℝ) 1 \ {s})) (nhds (γ s - γ s)) :=
        hc.sub tendsto_const_nhds
      rw [sub_self] at hc_sub
      simpa using hc_sub.abs
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    obtain ⟨htIcc, hts⟩ := ht
    have h1 : g t ≥ g s + (t - s) * γ s := hconv s hs t htIcc
    have h2 : g s ≥ g t + (s - t) * γ t := hconv t htIcc s hs
    rw [slope_def_field, Real.norm_eq_abs, abs_sub_le_iff]
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · have hneg : t - s < 0 := sub_neg.mpr hlt
      have hlo : γ t ≤ (g t - g s) / (t - s) := by
        rw [le_div_iff_of_neg hneg]
        linarith
      have hhi : (g t - g s) / (t - s) ≤ γ s := by
        rw [div_le_iff_of_neg hneg]
        linarith
      constructor <;> linarith [le_abs_self (γ t - γ s), neg_le_abs (γ t - γ s)]
    · have hpos : 0 < t - s := sub_pos.mpr hgt
      have hlo : γ s ≤ (g t - g s) / (t - s) := by
        rw [le_div_iff₀ hpos]
        linarith
      have hhi : (g t - g s) / (t - s) ≤ γ t := by
        rw [div_le_iff₀ hpos]
        linarith
      constructor <;> linarith [le_abs_self (γ t - γ s), neg_le_abs (γ t - γ s)]
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hderiv s hs).continuousWithinAt
  have hderiv_right : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (γ s) (Set.Ioi s) s := by
    intro s hs
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin s (Set.Ioi s) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hs.2)
        (fun x hx ↦ ⟨hs.1.le.trans hx.1.le, hx.2.le⟩)
    exact (hderiv s ⟨hs.1.le, hs.2.le⟩).mono_of_mem_nhdsWithin hmem
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hg_cont hderiv_right
    (hγ_cont.intervalIntegrable_of_Icc zero_le_one)).symm

/-- Sufficient decrease for a single gradient-block step `k ∈ iter.gradBlocks`. -/
private lemma block_sufficient_decrease_grad [NeZero N] (n : ℕ) (k : Fin N)
    (hk : k ∈ iter.gradBlocks) :
    (cyclicBlockDescentAlpha A.m iter.τ / 2) *
        ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 ≤
      A.F (iter.step n k.castSucc) - A.F (iter.step n k.succ) := by
  let ξ₀ := iter.step n k.castSucc
  let ξ₁ := iter.step n k.succ
  let Δ := ξ₁ k - ξ₀ k
  let ξs : ℝ → PiLp 2 H := fun s ↦ (1 - s) • ξ₀ + s • ξ₁
  have hξ₀_K : ξ₀ ∈ A.K := iter.mem_K n k
  have hξ₁_K : ξ₁ ∈ A.K := iter.mem_K_all n k.succ
  have hξs_K : ∀ s ∈ Set.Icc (0 : ℝ) 1, ξs s ∈ A.K := by
    intro s hs
    exact A.hK_conv hξ₀_K hξ₁_K (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hξs_sub : ∀ s : ℝ, ξs s - ξ₀ = s • (ξ₁ - ξ₀) := by
    intro s
    simp only [ξs]
    module
  have hξs_diff : ∀ s t : ℝ, ξs t - ξs s = (t - s) • (ξ₁ - ξ₀) := by
    intro s t
    simp only [ξs]
    module
  let g : ℝ → ℝ := fun s ↦ A.F (ξs s)
  let γ : ℝ → ℝ := fun s ↦ inner ℝ (A.grad (ξs s)) (ξ₁ - ξ₀)
  have hconv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g t ≥ g s + (t - s) * γ s := by
    intro s hs t ht
    have hsub := A.subgrad_ineq (ξs s) (hξs_K s hs) (ξs t) (A.hK_dom (hξs_K t ht))
    rw [hξs_diff s t, inner_smul_right] at hsub
    exact hsub
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    have hgrad_cont : ContinuousOn (fun s ↦ A.grad (ξs s)) (Set.Icc (0 : ℝ) 1) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      let B := max A.L 1 * ‖ξ₁ - ξ₀‖
      have hB_nonneg : 0 ≤ B := by
        dsimp [B]
        positivity
      have hB : 0 < B + 1 := by linarith
      refine ⟨ε / (B + 1), div_pos hε hB, fun t ht hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      have h1 : ‖A.grad (ξs t) - A.grad (ξs s)‖ ≤ B * |t - s| := by
        have hL_le : A.L ≤ max A.L 1 := le_max_left _ _
        calc ‖A.grad (ξs t) - A.grad (ξs s)‖
            ≤ A.L * ‖ξs t - ξs s‖ := A.grad_lip (ξs s) (hξs_K s hs) (ξs t) (hξs_K t ht)
          _ = A.L * (|t - s| * ‖ξ₁ - ξ₀‖) := by rw [hξs_diff s t, norm_smul, Real.norm_eq_abs]
          _ = (A.L * ‖ξ₁ - ξ₀‖) * |t - s| := by ring
          _ ≤ (max A.L 1 * ‖ξ₁ - ξ₀‖) * |t - s| := by gcongr
          _ = B * |t - s| := rfl
      have h2 : B * |t - s| ≤ (B + 1) * |t - s| := by
        nlinarith [abs_nonneg (t - s)]
      have h3 : (B + 1) * |t - s| < (B + 1) * (ε / (B + 1)) :=
        mul_lt_mul_of_pos_left hdist hB
      have h4 : (B + 1) * (ε / (B + 1)) = ε := mul_div_cancel₀ ε hB.ne'
      linarith
    exact hgrad_cont.inner continuousOn_const
  have hftc : g 1 - g 0 = ∫ s in (0 : ℝ)..1, γ s :=
    convex_segment_sub_eq_integral hconv hγ_cont
  have hg0 : g 0 = A.F ξ₀ := by
    simp [g, ξs]
  have hg1 : g 1 = A.F ξ₁ := by
    simp [g, ξs]
  have hΔ_eq : Δ = (-iter.τ) • (A.grad ξ₀ k) := by
    simp [Δ, ξ₁, ξ₀, iter.grad_step_eq n k hk, sub_eq_add_neg, neg_smul]
  have hγ0 : γ 0 = -iter.τ⁻¹ * ‖Δ‖ ^ 2 := by
    have hξs0 : ξs 0 = ξ₀ := by simp [ξs]
    simp only [γ, hξs0, PiLp.inner_apply]
    have hsum : ∑ j : Fin N, inner ℝ (A.grad ξ₀ j) ((ξ₁ - ξ₀) j) =
        inner ℝ (A.grad ξ₀ k) Δ := by
      refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ k)))
      simp [ξ₁, ξ₀, PiLp.sub_apply, iter.step_diff_block n k j hj]
    rw [hsum, hΔ_eq, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos iter.hτ]
    have hτ_ne : iter.τ ≠ 0 := iter.hτ.ne'
    field_simp
  have hnorm_step : ‖ξ₁ - ξ₀‖ = ‖Δ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact norm_sq_block_step iter n k
  have hγ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s - γ 0 ≤ iter.τ⁻¹ * ‖Δ‖ ^ 2 * s := by
    intro s hs
    have hξs0 : ξs 0 = ξ₀ := by simp [ξs]
    have hdiff_inner : γ s - γ 0 = inner ℝ (A.grad (ξs s) - A.grad ξ₀) (ξ₁ - ξ₀) := by
      simp only [γ, hξs0, inner_sub_left]
    rw [hdiff_inner, PiLp.inner_apply]
    have hsum : ∑ j : Fin N, inner ℝ ((A.grad (ξs s) - A.grad ξ₀) j) ((ξ₁ - ξ₀) j) =
        inner ℝ (A.grad (ξs s) k - A.grad ξ₀ k) Δ := by
      refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ k)))
      simp [ξ₁, ξ₀, PiLp.sub_apply, iter.step_diff_block n k j hj]
    rw [hsum]
    have hlip := iter.seg_lip n k hk s hs
    have hξs_norm : ‖ξs s - ξ₀‖ = s * ‖Δ‖ := by
      rw [hξs_sub s, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hnorm_step]
    calc inner ℝ (A.grad (ξs s) k - A.grad ξ₀ k) Δ
        ≤ ‖A.grad (ξs s) k - A.grad ξ₀ k‖ * ‖Δ‖ := real_inner_le_norm _ _
      _ ≤ (iter.τ⁻¹ * ‖ξs s - ξ₀‖) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg Δ)
      _ = iter.τ⁻¹ * ‖Δ‖ ^ 2 * s := by
          rw [hξs_norm]
          ring
  have hint_γ : IntervalIntegrable γ MeasureTheory.volume 0 1 :=
    hγ_cont.intervalIntegrable_of_Icc zero_le_one
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ γ 0 + iter.τ⁻¹ * ‖Δ‖ ^ 2 * s)
      MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_le : ∫ s in (0 : ℝ)..1, γ s ≤
      ∫ s in (0 : ℝ)..1, (γ 0 + iter.τ⁻¹ * ‖Δ‖ ^ 2 * s) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_γ hint_rhs fun s hs ↦ ?_
    linarith [hγ_bound s hs]
  have hint_eval : ∫ s in (0 : ℝ)..1, (γ 0 + iter.τ⁻¹ * ‖Δ‖ ^ 2 * s) =
      γ 0 + iter.τ⁻¹ * ‖Δ‖ ^ 2 * (1 / 2) := by
    have hadd : ∫ s in (0 : ℝ)..1, (γ 0 + iter.τ⁻¹ * ‖Δ‖ ^ 2 * s) =
        (∫ _ in (0 : ℝ)..1, γ 0) +
          ∫ s in (0 : ℝ)..1, (iter.τ⁻¹ * ‖Δ‖ ^ 2) * s :=
      intervalIntegral.integral_add
        (continuous_const.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    have hmul : ∫ s in (0 : ℝ)..1, (iter.τ⁻¹ * ‖Δ‖ ^ 2) * s =
        (iter.τ⁻¹ * ‖Δ‖ ^ 2) * ∫ s in (0 : ℝ)..1, s :=
      intervalIntegral.integral_const_mul (iter.τ⁻¹ * ‖Δ‖ ^ 2) (fun s : ℝ ↦ s)
    have hid : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
        have hdiv := ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 : ℝ)
        convert hdiv using 1 <;> [ext t; skip] <;> simp
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 1)
      norm_num at hint
      exact hint
    rw [hadd, hmul, hid, intervalIntegral.integral_const]
    norm_num
  have hdec_tau : (iter.τ⁻¹ / 2) * ‖Δ‖ ^ 2 ≤ A.F ξ₀ - A.F ξ₁ := by
    linarith [hftc, hg0, hg1, hγ0, hint_le, hint_eval]
  have hα_le : cyclicBlockDescentAlpha A.m iter.τ ≤ iter.τ⁻¹ :=
    cyclicBlockDescentAlpha_le_right A.m iter.τ
  dsimp only [ξ₀, ξ₁, Δ] at hdec_tau
  have hscale : (cyclicBlockDescentAlpha A.m iter.τ / 2) *
        ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 ≤
      (iter.τ⁻¹ / 2) * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 := by
    gcongr
  exact hscale.trans hdec_tau

/-- Sufficient decrease for a single exact-minimization block step `k ∈ A.exactBlocks`. -/
private lemma block_sufficient_decrease_exact [NeZero N] (n : ℕ) (k : Fin N)
    (hk : k ∈ A.exactBlocks) :
    (cyclicBlockDescentAlpha A.m iter.τ / 2) *
        ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 ≤
      A.F (iter.step n k.castSucc) - A.F (iter.step n k.succ) := by
  let ξ₀ := iter.step n k.castSucc
  let ξ₁ := iter.step n k.succ
  have hsc := A.block_strong_convex k hk ξ₁ (iter.mem_K_all n k.succ) ξ₀ (iter.mem_K n k)
    (fun j hj ↦ (iter.step_diff_block n k j hj).symm)
  have hinner : inner ℝ (A.grad ξ₁) (ξ₀ - ξ₁) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp [ξ₁, iter.exact_step_eq n j hk]
    · simp [ξ₀, ξ₁, PiLp.sub_apply, iter.step_diff_block n k j hjk]
  have hnorm_symm : ‖ξ₀ - ξ₁‖ ^ 2 = ‖ξ₁ k - ξ₀ k‖ ^ 2 := by
    rw [norm_sub_rev, norm_sq_block_step iter n k]
  have hα_le : cyclicBlockDescentAlpha A.m iter.τ ≤ A.m :=
    cyclicBlockDescentAlpha_le_left A.m iter.τ
  dsimp only [ξ₀, ξ₁] at hsc hinner hnorm_symm
  have hmain : (A.m / 2) * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 ≤
      A.F (iter.step n k.castSucc) - A.F (iter.step n k.succ) := by
    rw [hinner, hnorm_symm] at hsc
    linarith
  have hscale : (cyclicBlockDescentAlpha A.m iter.τ / 2) *
        ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 ≤
      (A.m / 2) * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 := by
    gcongr
  exact hscale.trans hmain

/-- One-cycle sufficient decrease:
`(α / 2) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2`
is bounded above by `A.F (iter.step n 0) - A.F (iter.step (n + 1) 0)`. -/
theorem CyclicBlockDescentIterates.sufficient_decrease [NeZero N] (n : ℕ) :
    (cyclicBlockDescentAlpha A.m iter.τ / 2) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 ≤
      A.F (iter.step n 0) - A.F (iter.step (n + 1) 0) := by
  rw [iter.norm_sq_cycle_diff_eq n, Finset.mul_sum]
  have hblock : ∀ k : Fin N,
      (cyclicBlockDescentAlpha A.m iter.τ / 2) *
          ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2 ≤
        A.F (iter.step n k.castSucc) - A.F (iter.step n k.succ) := by
    intro k
    have hk_univ : k ∈ A.exactBlocks ∪ iter.gradBlocks := by
      rw [iter.h_part]
      exact Set.mem_univ k
    rcases hk_univ with hkE | hkG
    · exact block_sufficient_decrease_exact iter n k hkE
    · exact block_sufficient_decrease_grad iter n k hkG
  let φ : ℕ → ℝ := fun i ↦
    if hi : i ≤ N then A.F (iter.step n ⟨i, Nat.lt_succ_of_le hi⟩) else 0
  have hterm : ∀ k : Fin N,
      A.F (iter.step n k.castSucc) - A.F (iter.step n k.succ) = φ k.val - φ (k.val + 1) := by
    intro k
    have hlhs1 : φ k.val = A.F (iter.step n k.castSucc) := by
      dsimp only [φ]
      split_ifs with h
      · rfl
      · exact False.elim (h (Nat.le_of_lt k.isLt))
    have hlhs2 : φ (k.val + 1) = A.F (iter.step n k.succ) := by
      dsimp only [φ]
      split_ifs with h
      · rfl
      · exact False.elim (h k.isLt)
    rw [hlhs1, hlhs2]
  calc ∑ k : Fin N,
        (cyclicBlockDescentAlpha A.m iter.τ / 2) *
          ‖iter.step n k.succ k - iter.step n k.castSucc k‖ ^ 2
      ≤ ∑ k : Fin N, (A.F (iter.step n k.castSucc) - A.F (iter.step n k.succ)) :=
        Finset.sum_le_sum fun k _ ↦ hblock k
    _ = ∑ k : Fin N, (φ k.val - φ (k.val + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ i ∈ Finset.range N, (φ i - φ (i + 1)) :=
        Fin.sum_univ_eq_sum_range (fun i ↦ φ i - φ (i + 1)) N
    _ = φ 0 - φ N := Finset.sum_range_sub' φ N
    _ = A.F (iter.step n 0) - A.F (iter.step n (Fin.last N)) := by
        have h0 : φ 0 = A.F (iter.step n 0) := by
          dsimp only [φ]
          split_ifs with h
          · rfl
          · exact False.elim (h (Nat.zero_le N))
        have hN : φ N = A.F (iter.step n (Fin.last N)) := by
          dsimp only [φ]
          split_ifs with h
          · rfl
          · exact False.elim (h le_rfl)
        rw [h0, hN]
    _ = A.F (iter.step n 0) - A.F (iter.step (n + 1) 0) := by
        rw [iter.step_zero n]

/-- Coordinatewise gradient norm bound after cycle `n`. -/
private lemma coord_grad_norm_le [NeZero N] (n : ℕ) (k : Fin N) :
    ‖A.grad (iter.step (n + 1) 0) k‖ ≤
      iter.τ⁻¹ * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ +
        A.L * ‖iter.step (n + 1) 0 - iter.step n 0‖ := by
  have hk_univ : k ∈ A.exactBlocks ∪ iter.gradBlocks := by
    rw [iter.h_part]
    exact Set.mem_univ k
  rcases hk_univ with hkE | hkG
  · have hzero : A.grad (iter.step n k.succ) k = 0 := iter.exact_step_eq n k hkE
    have hcoord : ‖A.grad (iter.step (n + 1) 0) k‖ ≤
        ‖A.grad (iter.step (n + 1) 0) - A.grad (iter.step n k.succ)‖ := by
      have hsub : (A.grad (iter.step (n + 1) 0) - A.grad (iter.step n k.succ)) k =
          A.grad (iter.step (n + 1) 0) k := by
        simp [PiLp.sub_apply, hzero]
      rw [← hsub]
      exact PiLp.norm_apply_le (A.grad (iter.step (n + 1) 0) - A.grad (iter.step n k.succ)) k
    have hlip := A.grad_lip (iter.step n k.succ) (iter.mem_K_all n k.succ)
      (iter.step (n + 1) 0) (iter.mem_K_all (n + 1) 0)
    have htail := iter.norm_cycle_diff_tail_le n k.succ
    have hL_tail : A.L * ‖iter.step (n + 1) 0 - iter.step n k.succ‖ ≤
        A.L * ‖iter.step (n + 1) 0 - iter.step n 0‖ :=
      mul_le_mul_of_nonneg_left htail A.hL
    have hnonneg : 0 ≤ iter.τ⁻¹ * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ :=
      mul_nonneg (inv_nonneg.mpr iter.hτ.le) (norm_nonneg _)
    linarith
  · have hstep_eq : iter.step n k.succ k - iter.step n k.castSucc k =
        (-iter.τ) • (A.grad (iter.step n k.castSucc) k) := by
      simp [iter.grad_step_eq n k hkG, sub_eq_add_neg, neg_smul]
    have hgrad_prev : ‖A.grad (iter.step n k.castSucc) k‖ =
        iter.τ⁻¹ * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ := by
      rw [hstep_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos iter.hτ,
        inv_mul_cancel_left₀ iter.hτ.ne']
    have hcoord : ‖A.grad (iter.step (n + 1) 0) k - A.grad (iter.step n k.castSucc) k‖ ≤
        ‖A.grad (iter.step (n + 1) 0) - A.grad (iter.step n k.castSucc)‖ :=
      PiLp.norm_apply_le (A.grad (iter.step (n + 1) 0) - A.grad (iter.step n k.castSucc)) k
    have hlip := A.grad_lip (iter.step n k.castSucc) (iter.mem_K n k)
      (iter.step (n + 1) 0) (iter.mem_K_all (n + 1) 0)
    have htail := iter.norm_cycle_diff_tail_le n k.castSucc
    have hL_tail : A.L * ‖iter.step (n + 1) 0 - iter.step n k.castSucc‖ ≤
        A.L * ‖iter.step (n + 1) 0 - iter.step n 0‖ :=
      mul_le_mul_of_nonneg_left htail A.hL
    have htri : ‖A.grad (iter.step (n + 1) 0) k‖ ≤
        ‖A.grad (iter.step n k.castSucc) k‖ +
          ‖A.grad (iter.step (n + 1) 0) k - A.grad (iter.step n k.castSucc) k‖ := by
      simpa [add_comm] using norm_le_insert' (A.grad (iter.step (n + 1) 0) k)
        (A.grad (iter.step n k.castSucc) k)
    linarith

/-- Post-cycle gradient norm bound:
`‖A.grad (iter.step (n + 1) 0)‖ ^ 2 ≤ C * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2`. -/
theorem CyclicBlockDescentIterates.grad_norm_sq_le [NeZero N] (n : ℕ) :
    ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 ≤
      cyclicBlockDescentConst N A.L iter.τ * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun k ↦ iter.τ⁻¹ * ‖iter.step n k.succ k - iter.step n k.castSucc k‖
  let v : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun _ ↦ A.L * ‖iter.step (n + 1) 0 - iter.step n 0‖
  have hu_norm : ‖u‖ = iter.τ⁻¹ * ‖iter.step (n + 1) 0 - iter.step n 0‖ := by
    have hnonneg : 0 ≤ iter.τ⁻¹ * ‖iter.step (n + 1) 0 - iter.step n 0‖ :=
      mul_nonneg (inv_nonneg.mpr iter.hτ.le) (norm_nonneg _)
    rw [← sq_eq_sq₀ (norm_nonneg u) hnonneg, EuclideanSpace.real_norm_sq_eq, mul_pow,
      iter.norm_sq_cycle_diff_eq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [u, mul_pow]
  have hv_norm : ‖v‖ = A.L * Real.sqrt N * ‖iter.step (n + 1) 0 - iter.step n 0‖ := by
    have hnonneg : 0 ≤ A.L * Real.sqrt N * ‖iter.step (n + 1) 0 - iter.step n 0‖ :=
      mul_nonneg (mul_nonneg A.hL (Real.sqrt_nonneg _)) (norm_nonneg _)
    rw [← sq_eq_sq₀ (norm_nonneg v) hnonneg, EuclideanSpace.real_norm_sq_eq]
    simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, mul_pow]
    have hsqrt : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    calc (N : ℝ) * (A.L ^ 2 * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2)
        = (A.L ^ 2 * (N : ℝ)) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 := by ring
      _ = (A.L ^ 2 * (Real.sqrt N) ^ 2) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 := by
          rw [hsqrt]
      _ = (A.L * Real.sqrt N) ^ 2 * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 := by ring
  have hsum_le : ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := coord_grad_norm_le iter n k
    have huv : (u + v) k =
        iter.τ⁻¹ * ‖iter.step n k.succ k - iter.step n k.castSucc k‖ +
          A.L * ‖iter.step (n + 1) 0 - iter.step n 0‖ := rfl
    rw [huv]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg ((norm_nonneg _).trans hk)])
  have htri_sq : ‖u + v‖ ^ 2 ≤
      cyclicBlockDescentConst N A.L iter.τ * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 := by
    have htri : ‖u + v‖ ≤
        (iter.τ⁻¹ + A.L * Real.sqrt N) * ‖iter.step (n + 1) 0 - iter.step n 0‖ := by
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ = (iter.τ⁻¹ + A.L * Real.sqrt N) * ‖iter.step (n + 1) 0 - iter.step n 0‖ := by
            rw [hu_norm, hv_norm]
            ring
    rw [cyclicBlockDescentConst_def, ← mul_pow]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg ((norm_nonneg _).trans htri)])
  exact hsum_le.trans htri_sq

/-- Linear convergence of the objective gap `E n := A.F (iter.step n 0) - sInf (A.F '' A.K)`:
for `[NeZero N]` and every `n : ℕ`, `0 ≤ E n` and `E (n + 1) ≤ q * E n` where
`q = cyclicBlockDescentRate N A.L A.m A.σ iter.τ`. -/
theorem cyclicBlockDescent_objective_linear_convergence [NeZero N] (n : ℕ) :
    let E : ℕ → ℝ := fun k ↦ A.F (iter.step k 0) - sInf (A.F '' A.K)
    let q : ℝ := cyclicBlockDescentRate N A.L A.m A.σ iter.τ
    0 ≤ E n ∧ E (n + 1) ≤ q * E n := by
  dsimp only
  refine ⟨iter.energy_nonneg n, ?_⟩
  let E : ℕ → ℝ := fun k ↦ A.F (iter.step k 0) - sInf (A.F '' A.K)
  let C := cyclicBlockDescentConst N A.L iter.τ
  let α := cyclicBlockDescentAlpha A.m iter.τ
  have hα : 0 < α := cyclicBlockDescentAlpha_pos A.hm iter.hτ
  have hC : 0 < C := cyclicBlockDescentConst_pos N A.hL iter.hτ
  have hpl : E (n + 1) ≤ (1 / (2 * A.σ)) * ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 :=
    A.pl_ineq (iter.step (n + 1) 0) (iter.mem_K_all (n + 1) 0)
  have hgrad : ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 ≤
      C * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 :=
    iter.grad_norm_sq_le n
  have hdec : (α / 2) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 ≤ E n - E (n + 1) := by
    have h := iter.sufficient_decrease n
    dsimp only [E]
    linarith
  have hstep1 : 2 * A.σ * E (n + 1) ≤ C * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 := by
    have h1 : 2 * A.σ * E (n + 1) ≤ ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hpl (mul_nonneg zero_le_two A.hσ.le)
      have hcancel : 2 * A.σ * ((1 / (2 * A.σ)) * ‖A.grad (iter.step (n + 1) 0)‖ ^ 2) =
          ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 := by
        have hσ_ne : A.σ ≠ 0 := A.hσ.ne'
        field_simp
      linarith
    exact h1.trans hgrad
  have hstep2 : A.σ * α * E (n + 1) ≤ C * (E n - E (n + 1)) := by
    have h1 : α * (2 * A.σ * E (n + 1)) ≤ α * (C * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hstep1 hα.le
    have h2 : 2 * C * ((α / 2) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2) ≤
        2 * C * (E n - E (n + 1)) :=
      mul_le_mul_of_nonneg_left hdec (mul_nonneg zero_le_two hC.le)
    linarith
  have hden : 0 < C + A.σ * α := add_pos hC (mul_pos A.hσ hα)
  rw [cyclicBlockDescentRate_def, div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- Geometric objective gap decay `E n ≤ q ^ n * E 0` for all `n : ℕ`. -/
theorem cyclicBlockDescent_objective_geom_bound [NeZero N] (n : ℕ) :
    let E : ℕ → ℝ := fun k ↦ A.F (iter.step k 0) - sInf (A.F '' A.K)
    let q : ℝ := cyclicBlockDescentRate N A.L A.m A.σ iter.τ
    E n ≤ q ^ n * E 0 := by
  dsimp only
  have hq_nonneg : 0 ≤ cyclicBlockDescentRate N A.L A.m A.σ iter.τ :=
    cyclicBlockDescentRate_nonneg N A.hL A.hm A.hσ iter.hτ
  exact le_geom (u := fun k ↦ A.F (iter.step k 0) - sInf (A.F '' A.K)) hq_nonneg n
    fun k _ ↦ (cyclicBlockDescent_objective_linear_convergence iter k).2

/-- Linear convergence of the iterates `iter.step n 0` to a minimizer `ξInf ∈ A.K` over `A.dom`
satisfying `A.grad ξInf = 0`: when `[NeZero N]` and `[∀ k, CompleteSpace (H k)]`, there exists
`ξInf ∈ A.K` such that `∀ η ∈ A.dom, A.F ξInf ≤ A.F η`, `A.grad ξInf = 0`, and
`‖iter.step n 0 - ξInf‖ ≤ (Real.sqrt (2 * E 0 / α) / (1 - Real.sqrt q)) * (Real.sqrt q) ^ n`
for all `n : ℕ`. -/
theorem cyclicBlockDescent_iterate_linear_convergence [NeZero N]
    [∀ k, CompleteSpace (H k)] :
    let E : ℕ → ℝ := fun k ↦ A.F (iter.step k 0) - sInf (A.F '' A.K)
    let α : ℝ := cyclicBlockDescentAlpha A.m iter.τ
    let q : ℝ := cyclicBlockDescentRate N A.L A.m A.σ iter.τ
    ∃ ξInf ∈ A.K, (∀ η ∈ A.dom, A.F ξInf ≤ A.F η) ∧ A.grad ξInf = 0 ∧
      ∀ n : ℕ, ‖iter.step n 0 - ξInf‖ ≤
        (Real.sqrt (2 * E 0 / α) / (1 - Real.sqrt q)) * (Real.sqrt q) ^ n := by
  dsimp only
  let E : ℕ → ℝ := fun k ↦ A.F (iter.step k 0) - sInf (A.F '' A.K)
  let α : ℝ := cyclicBlockDescentAlpha A.m iter.τ
  let C : ℝ := cyclicBlockDescentConst N A.L iter.τ
  let q : ℝ := cyclicBlockDescentRate N A.L A.m A.σ iter.τ
  have hα : 0 < α := cyclicBlockDescentAlpha_pos A.hm iter.hτ
  have hC : 0 < C := cyclicBlockDescentConst_pos N A.hL iter.hτ
  have hq_pos : 0 < q := cyclicBlockDescentRate_pos N A.hL A.hm A.hσ iter.hτ
  have hq_lt : q < 1 := cyclicBlockDescentRate_lt_one N A.hL A.hm A.hσ iter.hτ
  have hE0 : 0 ≤ E 0 := iter.energy_nonneg 0
  have hsqrt_q_lt : Real.sqrt q < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hq_lt)
  have hstep_geom : ∀ n : ℕ,
      dist (iter.step n 0) (iter.step (n + 1) 0) ≤
        Real.sqrt (2 * E 0 / α) * (Real.sqrt q) ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 ≤
        (Real.sqrt (2 * E 0 / α) * (Real.sqrt q) ^ n) ^ 2 := by
      have hdec : (α / 2) * ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 ≤ E n - E (n + 1) := by
        have h := iter.sufficient_decrease n
        dsimp only [E]
        linarith
      have hEn1 : 0 ≤ E (n + 1) := iter.energy_nonneg (n + 1)
      have hEn_geom : E n ≤ q ^ n * E 0 := cyclicBlockDescent_objective_geom_bound iter n
      have hbound : ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 ≤ (2 * E 0 / α) * q ^ n := by
        have hmul : ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2 ≤ 2 * E n / α := by
          rw [le_div_iff₀ hα]
          linarith
        calc ‖iter.step (n + 1) 0 - iter.step n 0‖ ^ 2
            ≤ 2 * E n / α := hmul
          _ ≤ 2 * (q ^ n * E 0) / α := by
              gcongr
          _ = (2 * E 0 / α) * q ^ n := by ring
      have h0_pos : 0 ≤ 2 * E 0 / α := div_nonneg (mul_nonneg zero_le_two hE0) hα.le
      rw [mul_pow, Real.sq_sqrt h0_pos, ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt hq_pos.le]
      exact hbound
    have h0_nonneg : 0 ≤ Real.sqrt (2 * E 0 / α) * (Real.sqrt q) ^ n :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
    exact (sq_le_sq₀ (norm_nonneg _) h0_nonneg).mp hsq
  have hcauchy : CauchySeq (fun n ↦ iter.step n 0) :=
    cauchySeq_of_le_geometric (Real.sqrt q) (Real.sqrt (2 * E 0 / α)) hsqrt_q_lt hstep_geom
  obtain ⟨ξInf, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hξInf_mem : ξInf ∈ A.K :=
    A.hK_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ iter.mem_K_all n 0)
  have hrate : ∀ n : ℕ, ‖iter.step n 0 - ξInf‖ ≤
      (Real.sqrt (2 * E 0 / α) / (1 - Real.sqrt q)) * (Real.sqrt q) ^ n := by
    intro n
    rw [← dist_eq_norm]
    have hdist := dist_le_of_le_geometric_of_tendsto (Real.sqrt q) (Real.sqrt (2 * E 0 / α))
      hsqrt_q_lt hstep_geom hlim n
    have hring : Real.sqrt (2 * E 0 / α) * Real.sqrt q ^ n / (1 - Real.sqrt q) =
        (Real.sqrt (2 * E 0 / α) / (1 - Real.sqrt q)) * Real.sqrt q ^ n := by
      ring
    linarith
  have hgrad_zero : A.grad ξInf = 0 := by
    have hdiff_zero : Filter.Tendsto (fun n ↦ iter.step (n + 1) 0 - iter.step n 0)
        Filter.atTop (nhds 0) := by
      simpa using (hlim.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim
    have hgrad_step_zero : Filter.Tendsto (fun n ↦ A.grad (iter.step (n + 1) 0))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Filter.Tendsto (fun n ↦ Real.sqrt C * ‖iter.step (n + 1) 0 - iter.step n 0‖)
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
      have hsq : ‖A.grad (iter.step (n + 1) 0)‖ ^ 2 ≤
          (Real.sqrt C * ‖iter.step (n + 1) 0 - iter.step n 0‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC.le]
        exact iter.grad_norm_sq_le n
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hgrad_lim : Filter.Tendsto (fun n ↦ A.grad (iter.step (n + 1) 0))
        Filter.atTop (nhds (A.grad ξInf)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim1 : Filter.Tendsto (fun n ↦ iter.step (n + 1) 0) Filter.atTop (nhds ξInf) :=
        hlim.comp (Filter.tendsto_add_atTop_nat 1)
      have hdom : Filter.Tendsto (fun n ↦ A.L * ‖iter.step (n + 1) 0 - ξInf‖)
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hlim1)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
      exact A.grad_lip ξInf hξInf_mem (iter.step (n + 1) 0) (iter.mem_K_all (n + 1) 0)
    exact tendsto_nhds_unique hgrad_lim hgrad_step_zero
  refine ⟨ξInf, hξInf_mem, fun η hη ↦ ?_, hgrad_zero, hrate⟩
  have hsub := A.subgrad_ineq ξInf hξInf_mem η hη
  rw [hgrad_zero, inner_zero_left] at hsub
  linarith

end ConvergenceTheory

section Witnesses

/-- Concrete mixed-step witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` restricted to the closed convex
nonnegative quadrant `K = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}`, with quadratic objective
`F x = (1 / 2) * ‖x‖ ^ 2`, exact block `0`, gradient block `1` with step size `τ = 1 / 2`, and
initial point `(2, 4)`. -/
theorem exists_cyclicBlockDescent_mixed_witness :
    ∃ (A : CyclicBlockDescentAssumptions (fun _ : Fin 2 ↦ ℝ))
      (iter : CyclicBlockDescentIterates A),
      A.exactBlocks = {0} ∧
      iter.gradBlocks = {1} ∧
      iter.τ = 1 / 2 ∧
      A.F (iter.step 0 0) - sInf (A.F '' A.K) = 10 ∧
      cyclicBlockDescentRate 2 A.L A.m A.σ iter.τ =
        (2 + Real.sqrt 2) ^ 2 / ((2 + Real.sqrt 2) ^ 2 + 1) := by
  let K : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hK_closed : IsClosed K := by
    have h0 : IsClosed {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) | 0 ≤ x 0} :=
      isClosed_le continuous_const
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) 0).continuous
    have h1 : IsClosed {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) | 0 ≤ x 1} :=
      isClosed_le continuous_const
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) (𝕜 := ℝ) 1).continuous
    exact h0.inter h1
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  let x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![2, 4]
  have hx₀_K : x₀ ∈ K := by
    constructor <;> norm_num [x₀]
  let F : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hF_nonneg : ∀ x : PiLp 2 (fun _ : Fin 2 ↦ ℝ), 0 ≤ F x :=
    fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hF_zero : F 0 = 0 := by simp [F]
  have h0_K : (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∈ K := ⟨le_rfl, le_rfl⟩
  have hsInf : sInf (F '' K) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [← hF_zero]
      exact csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hF_nonneg x⟩ ⟨0, h0_K, rfl⟩
    · exact le_csInf ⟨F 0, 0, h0_K, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; exact hF_nonneg x)
  have hF_id : ∀ x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ),
      F y = F x + inner ℝ x (y - x) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro x y
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    have hnorm : ‖x + (y - x)‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 :=
      norm_add_sq_real x (y - x)
    calc F y = (1 / 2 : ℝ) * ‖x + (y - x)‖ ^ 2 := by rw [← hy]
      _ = (1 / 2 : ℝ) * (‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2) := by rw [hnorm]
      _ = F x + inner ℝ x (y - x) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
          dsimp [F]
          ring
  let A : CyclicBlockDescentAssumptions (fun _ : Fin 2 ↦ ℝ) := {
    K := K
    hK_closed := hK_closed
    hK_conv := hK_conv
    hK_nonempty := ⟨0, h0_K⟩
    hK_dom := Set.subset_univ _
    F := F
    grad := id
    exactBlocks := {0}
    L := 1
    m := 1
    σ := 1
    hL := zero_le_one
    hm := zero_lt_one
    hσ := zero_lt_one
    bddBelow := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hF_nonneg x⟩
    grad_lip := fun x _ y _ ↦ by simp
    subgrad_ineq := fun x _ y _ ↦ by
      rw [hF_id x y]
      simp only [id_eq]
      linarith [sq_nonneg ‖y - x‖]
    pl_ineq := fun x _ ↦ by
      rw [hsInf]
      simp [F]
    block_strong_convex := fun _ _ x _ y _ _ ↦ by
      rw [hF_id x y]
      simp only [id_eq]
      linarith
  }
  let step : ℕ → Fin 3 → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun n j ↦
    if j = 0 then
      if n = 0 then x₀ else WithLp.toLp 2 ![0, 4 * (1 / 2 : ℝ) ^ n]
    else if j = 1 then
      WithLp.toLp 2 ![0, 4 * (1 / 2 : ℝ) ^ n]
    else
      WithLp.toLp 2 ![0, 4 * (1 / 2 : ℝ) ^ (n + 1)]
  let iter : CyclicBlockDescentIterates A := {
    step := step
    τ := 1 / 2
    hτ := by norm_num
    gradBlocks := {1}
    h_part := by
      ext j
      fin_cases j <;> simp [A]
    h_disj := by
      rw [Set.disjoint_singleton]
      decide
    step_zero := fun n ↦ by
      simp [step, Fin.last]
    mem_K := fun n k ↦ by
      fin_cases k
      · by_cases hn : n = 0
        · subst hn
          simpa [step] using hx₀_K
        · constructor <;> simp [step, hn]
      · constructor <;> simp [step]
    step_diff_block := fun n k j hjk ↦ by
      fin_cases k <;> fin_cases j <;> simp at hjk
      · by_cases hn : n = 0
        · subst hn
          simp [step, x₀]
        · simp [step, hn]
      · simp [step]
    grad_step_eq := fun n k hk ↦ by
      rw [Set.mem_singleton_iff] at hk
      subst hk
      simp [step, A, pow_succ]
      ring
    exact_step_eq := fun n k hk ↦ by
      have hk0 : k = 0 := by
        simpa [A] using hk
      subst hk0
      have hsucc0 : (0 : Fin 2).succ = (1 : Fin 3) := by decide
      have hstep1 : step n (0 : Fin 2).succ = WithLp.toLp 2 ![0, 4 * (1 / 2 : ℝ) ^ n] := by
        rw [hsucc0]
        simp [step]
      rw [hstep1]
      simp [A]
    seg_lip := fun n k hk s _ ↦ by
      rw [Set.mem_singleton_iff] at hk
      subst hk
      let d := ((1 - s) • step n (1 : Fin 2).castSucc + s • step n (1 : Fin 2).succ) -
        step n (1 : Fin 2).castSucc
      have hcoord : ‖d 1‖ ≤ ‖d‖ := PiLp.norm_apply_le d 1
      have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      simp only [A, id_eq, hinv]
      dsimp only [d] at hcoord
      simp only [PiLp.sub_apply] at hcoord
      linarith [norm_nonneg d]
  }
  refine ⟨A, iter, rfl, rfl, rfl, ?_, ?_⟩
  · have hx₀_norm : ‖x₀‖ ^ 2 = 20 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [x₀]
      norm_num
    have hstep0 : iter.step 0 0 = x₀ := by simp [iter, step]
    have hFK : A.F '' A.K = F '' K := rfl
    rw [hstep0, hFK, hsInf]
    simp [A, F, hx₀_norm]
    norm_num
  · rw [cyclicBlockDescentRate_def, cyclicBlockDescentConst_def, cyclicBlockDescentAlpha_def]
    have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    have hmin : min (1 : ℝ) 2 = 1 := min_eq_left (by norm_num)
    simp only [A, iter, hinv, hmin]
    norm_num

/-- Concrete pure exact-minimization witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` over `Set.univ`
with quadratic objective `F x = (1 / 2) * ‖x‖ ^ 2`, `exactBlocks = Set.univ`, `gradBlocks = ∅`,
and initial point `(3, -5)`, converging to `(0, 0)` after one full cycle. -/
theorem exists_cyclicBlockDescent_exact_witness :
    ∃ (A : CyclicBlockDescentAssumptions (fun _ : Fin 2 ↦ ℝ))
      (iter : CyclicBlockDescentIterates A),
      A.exactBlocks = Set.univ ∧
      iter.gradBlocks = ∅ ∧
      A.F (iter.step 0 0) - sInf (A.F '' A.K) = 17 ∧
      A.F (iter.step 1 0) - sInf (A.F '' A.K) = 0 := by
  let x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![3, -5]
  let F : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hF_nonneg : ∀ x : PiLp 2 (fun _ : Fin 2 ↦ ℝ), 0 ≤ F x :=
    fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hF_zero : F 0 = 0 := by simp [F]
  have hsInf : sInf (F '' Set.univ) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [← hF_zero]
      exact csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hF_nonneg x⟩ ⟨0, Set.mem_univ 0, rfl⟩
    · exact le_csInf ⟨F 0, 0, Set.mem_univ 0, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; exact hF_nonneg x)
  have hF_id : ∀ x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ),
      F y = F x + inner ℝ x (y - x) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro x y
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    have hnorm : ‖x + (y - x)‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 :=
      norm_add_sq_real x (y - x)
    calc F y = (1 / 2 : ℝ) * ‖x + (y - x)‖ ^ 2 := by rw [← hy]
      _ = (1 / 2 : ℝ) * (‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2) := by rw [hnorm]
      _ = F x + inner ℝ x (y - x) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
          dsimp [F]
          ring
  let A : CyclicBlockDescentAssumptions (fun _ : Fin 2 ↦ ℝ) := {
    K := Set.univ
    hK_closed := isClosed_univ
    hK_conv := convex_univ
    hK_nonempty := Set.univ_nonempty
    hK_dom := Set.subset_univ _
    F := F
    grad := id
    exactBlocks := Set.univ
    L := 1
    m := 1
    σ := 1
    hL := zero_le_one
    hm := zero_lt_one
    hσ := zero_lt_one
    bddBelow := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hF_nonneg x⟩
    grad_lip := fun x _ y _ ↦ by simp
    subgrad_ineq := fun x _ y _ ↦ by
      rw [hF_id x y]
      simp only [id_eq]
      linarith [sq_nonneg ‖y - x‖]
    pl_ineq := fun x _ ↦ by
      rw [hsInf]
      simp [F]
    block_strong_convex := fun _ _ x _ y _ _ ↦ by
      rw [hF_id x y]
      simp only [id_eq]
      linarith
  }
  let step : ℕ → Fin 3 → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun n j ↦
    if n = 0 then
      if j = 0 then x₀
      else if j = 1 then WithLp.toLp 2 ![0, -5]
      else 0
    else 0
  let iter : CyclicBlockDescentIterates A := {
    step := step
    τ := 1
    hτ := zero_lt_one
    gradBlocks := ∅
    h_part := Set.univ_union ∅
    h_disj := disjoint_bot_right
    step_zero := fun n ↦ by
      by_cases hn : n = 0
      · subst hn
        simp [step, Fin.last]
      · simp [step, hn]
    mem_K := fun _ _ ↦ Set.mem_univ _
    step_diff_block := fun n k j hjk ↦ by
      by_cases hn : n = 0
      · subst hn
        fin_cases k <;> fin_cases j <;> simp at hjk <;> simp [step, x₀]
      · simp [step, hn]
    grad_step_eq := fun _ _ hk ↦ False.elim (Set.notMem_empty _ hk)
    exact_step_eq := fun n k _ ↦ by
      by_cases hn : n = 0
      · subst hn
        fin_cases k <;> simp [step, A]
      · simp [step, hn, A]
    seg_lip := fun _ _ hk ↦ False.elim (Set.notMem_empty _ hk)
  }
  have hFK : A.F '' A.K = F '' Set.univ := rfl
  refine ⟨A, iter, rfl, rfl, ?_, ?_⟩
  · have hx₀_norm : ‖x₀‖ ^ 2 = 34 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [x₀]
      norm_num
    have hstep0 : iter.step 0 0 = x₀ := by simp [iter, step]
    rw [hstep0, hFK, hsInf]
    simp [A, F, hx₀_norm]
    norm_num
  · have hstep1 : iter.step 1 0 = 0 := by simp [iter, step]
    rw [hstep1, hFK, hsInf]
    simp [A, F]

end Witnesses

end Optimization
